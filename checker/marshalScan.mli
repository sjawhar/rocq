(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The checker's scan of one marshalled value of a [.vo] segment, before
    anything is built from it (BET-2469).

    One pass over the stream, in the stream's own order, which is a pre-order
    walk of the value: each object index is white before its allocation, grey
    until its last field and that field's whole subtree are read, black
    after. A shared item whose target is grey is a cycle; one whose target is
    white is an invalid reference; one whose target is black is sharing. The
    state is one byte per object index and an explicit stack of
    (object index, fields left): no OCaml recursion over the stream. Every
    allocation the scan makes is sized by a count that has already passed its
    bound (the bytes left).

    Two grammars: [Analyze], the codes [Analyze.Make.parse] decodes (the
    validated route), and [Marshal], what OCaml 4.14's [intern_rec] decodes
    safely on 64 bits (the unvalidated route, [Marshal.from_bytes] /
    [Marshal.from_channel]). Both refuse the items no library holds (block
    tags above [Obj.last_non_constant_constructor_tag] but a forward block of
    size 1 whose field is a double or such a forward block, code and infix
    pointers, every custom block, float arrays of length 0). Only the
    [Marshal] grammar reads the header's data length and word size, and
    requires the header's data length, object count and 64-bit word size to
    equal what the items need (the [Dep] rule). *)

type grammar =
| Analyze  (** the validated route: what [Analyze] decodes *)
| Marshal  (** the [Dep] route: what OCaml's [intern_rec] decodes safely *)

(** The load route of the library whose segment is scanned. *)
type route =
| Rec            (** a library checked from the command line ([Rec] or [Root] intern mode) *)
| Dep_validated  (** a dependency in the [validated] set: read with [Analyze] *)
| Dep            (** a dependency read without validation ([-norec] dependency, [-admit]) *)
| Challenge      (** a challenge file of [-compare], or one of its dependencies *)

(** Where the scan runs. *)
type site =
| Decode       (** the scan that precedes a decode ([CheckLibrary.marshal_in_at], [read_opaque_table]) *)
| Intern_scan  (** the scan of a [Hashed] opaque table in [CheckLibrary.intern_opaques], which decodes nothing *)

type at =
| At_intern  (** in [CheckLibrary.intern_from_file] or [intern_opaques] *)
| At_read    (** in [CheckLibrary.read_opaque_table] *)

type context = {
  file : string;      (** the path the loader opened *)
  library : string;   (** the library being interned ([Names.DirPath.to_string] of the name it was looked up by) *)
  segment : string;   (** the [ObjFile] segment name: [summary], [library] or [opaques] *)
  mode : string;      (** the intern mode's name, [Rec], [Root] or [Dep], for the debug line *)
  route : route;
  site : site;
  at : at;
  by_worker : bool;   (** the scan runs in a worker process of [CheckWorkers] *)
  cycles : bool;      (** refuse a cycle: [true] for the checker, [false] only for [votour] *)
}

(** {6 Refusals} *)

type refusal = {
  r_file : string;
  r_library : string;
  r_segment : string;
  r_reason : string;
}

exception Load_refused of refusal
(** Every new refusal of the scan (tables T1, T2 rows 4-9, decision D6 of the
    plan). Its registered [CErrors] handler prints [refusal_text] as one
    [Pp.str], with no break hint, so [CErrors.exit_code] is 1. *)

val refusal_text : refusal -> string
(** [Corrupted file "<file>": library <library>, segment <segment>: <reason>. Try to rebuild it.] *)

val is_load_refusal : exn -> bool
(** The one predicate the catch sites of [Check_closure.constant_node] and
    [Coqchk_main.print_statement_report] call to let a loader refusal through. *)

val refuse : context -> string -> 'a
(** [refuse ctx reason] raises [Load_refused] for [ctx]'s file, library and segment. *)

(** {6 Counts} *)

type counts = {
  bytes : int;    (** stream bytes the scan read: the header and the items *)
  objects : int;  (** objects allocated (blocks of size > 0, strings, doubles, float arrays) *)
  edges : int;    (** tree edges plus shared items *)
  lookups : int;  (** colour lookups: one per shared item *)
  words : int;    (** heap words the items need, as [intern_rec] allocates them on 64 bits *)
}

(** {6 Scans} *)

val scan_string : context -> grammar -> string -> pos:int -> counts * int
(** [scan_string ctx g s ~pos] scans the one value at [pos] of [s], header
    first; the bytes of [s] after [pos] are the bytes left in the file.
    Returns the counts and the number of bytes the value takes from [pos]
    (header plus data). [Marshal]: every row of table T2 in order (rows 1-3
    raise stock's [System.error_corrupted] texts, rows 4-9 [Load_refused]),
    then T1 and D6 on each item. [Analyze]: rows 1-3 and 6 raise a
    non-critical exception that [CheckLibrary.marshal_in_at] maps to
    [Corrupted file "<f>"] as stock does; row 5 and row 7 (objects counted
    against the header's [objects]), T1's [Analyze] column and D6 raise
    [Load_refused]. *)

val scan_channel :
  context -> grammar -> in_channel -> pos:int64 -> size:int64 -> counts * int * Digest.t
(** The [Hashed] scan (decision D7): reads the value at [pos] of a file of
    [size] bytes sequentially through a fixed 65,536-byte buffer, builds
    nothing, and returns the counts, the length of the authoritative range
    and the binding digest of exactly the range's bytes, all from that one
    pass. The range is, for [Analyze], the value and the 16 bytes after it
    (read, not compared); for [Marshal], the header and its data length's
    bytes. Refuses as [scan_string] does. *)

val binding_digest : Bytes.t -> pos:int -> len:int -> Digest.t
(** The MD5 of the concatenation of the MD5s of the consecutive 65,536-byte
    chunks of [len] bytes from [pos], the last chunk shorter (none when
    [len = 0]). [scan_channel] computes the same digest of its range. *)

val read_snapshot : context -> in_channel -> pos:int64 -> size:int64 -> Bytes.t
(** The [Dep] path (decision D4): reads the marshal header at [pos] of a
    file of [size] bytes, applies T2 rows 1-5 to it, then reads the header
    and its data length's bytes once into one fresh [Bytes.t]. *)

val scan_snapshot : context -> Bytes.t -> counts
(** [scan_string] with [Marshal] on a snapshot that [read_snapshot] made (or
    a range [read_opaque_table] read): refuses unless the value takes exactly
    the whole snapshot. After it returns, [Marshal.from_bytes snapshot 0]
    reads exactly the bytes the scan admitted. *)

(** {6 The item-level interface}

    What [Analyze.Make.parse] calls, item by item, so that it builds its
    indexed graph from this decoder and this colour state in its one pass
    (decision D3): [start] reads and checks the header and allocates the
    state, [objects] sizes the graph, each [next] returns the next item of
    the walk, already checked by table T1, decision D6 and the colour rule,
    and [finish] checks the end of the value. The items come in the stream's
    pre-order: the item after a [Block] of size [n] is its field 0, and its
    [n] fields, each with its whole subtree, come before the next field of
    the enclosing block. Every refusal is raised by [start], [next] or
    [finish], before the caller allocates anything a refused count sizes.
    The scans above are this interface with nothing built. *)

module type Input =
sig
  type t
  val input_byte : t -> int
  (** The next byte, [0 .. 255]; [End_of_file] at the end of the input. *)
end

(** One item of the stream. An object index is the number of objects
    allocated before it: the index a shared item names. *)
type item =
| Int of int                     (** a small int or [CODE_INT*]: its value *)
| Shared of int                  (** a shared item: the index of the object it names, black (or grey, a cycle, when [ctx.cycles] is false) *)
| Atom of int                    (** a block of size 0, which has no index: its tag *)
| Block of int * int * int       (** a new block: its index, tag and size (> 0) *)
| String of int * string         (** a new string: its index, and its bytes when the scan keeps them, else [""] *)
| Double of int * float          (** a new double: its index, and its value when the scan keeps it, else [0.] *)
| Float_array of int * int       (** a new float array: its index and length; [Marshal] grammar only *)
| Code_pointer of int            (** only when decision D6(2) is turned off: the code pointer's offset *)
| Infix                          (** only when decision D6(2) is turned off: the next item fills the same field *)
| Custom of int * string * int64 (** only when decision D6(3) is turned off: a [_j] custom block, its index and value *)

module Make (I : Input) :
sig
  type t

  val start : context -> grammar -> keep:bool -> I.t -> remaining:int -> t
  (** [start ctx g ~keep i ~remaining] reads the header from [i], whose
      stream holds [remaining] bytes from the header's first byte (the bytes
      left in the file), applies table T2 rows 1-5 to it as [scan_string]
      does, and allocates the colour state, one byte per declared object.
      [keep]: [String] and [Double] items carry their bytes and value. On the
      [Analyze] grammar, the stock framing failures (rows 1-3 and 6) are
      [Failure]s, and an [End_of_file] of [i] itself passes through. *)

  val objects : t -> int
  (** The header's object count, bounded by row 5: what the caller's graph
      may be sized by. *)

  val finished : t -> bool
  (** The value's last item has been read. *)

  val next : t -> item
  (** The next item, after the checks of table T1, decision D6 and the
      colour rule of decision D2, with table T2 row 6 at each read and rows 7
      and 8 at each allocation. A [Block]'s size and a [String]'s length are
      at most the bytes left before the limit (the end of the data on
      [Marshal], of the stream on [Analyze]), less one for each field still
      owed. [Invalid_argument] once [finished]. *)

  val finish : t -> counts
  (** T2 rows 7-9 at the end of the value ([Analyze]: row 7), and the
      counts. [Invalid_argument] before [finished]. *)

  val run : context -> grammar -> I.t -> remaining:int -> counts
  (** [start], every [next], then [finish], keeping nothing. *)
end

(** {6 Instrumentation} *)

val debugging : unit -> bool
(** [-d checker-scan] is on. *)

val trace : string -> unit
(** Under [-d checker-scan] only: writes the line, as is, on standard error,
    through [Format.err_formatter]'s output functions, and flushes. The lines
    of decision D10 ([intern], [scan], [opaques ...], [challenge load ...])
    are all written through it. The line is given without its newline, which
    [trace] writes after it. *)

val print_scan : context -> grammar -> counts -> unit
(** Under [-d checker-scan] only: the [scan] line of decision D10 for an
    admitted segment. *)
