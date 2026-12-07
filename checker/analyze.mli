(** Representation of data allocated on the OCaml heap. *)
type data =
| Int of int
| Ptr of int
| Atm of int (* tag *)
| Fun of int (* address *)

type obj =
| Struct of int * data array (* tag × data *)
| Int64 of Int64.t (* Primitive integer *)
| Float64 of float (* Primitive float *)
| String of string

module LargeArray :
sig
  type 'a t
  val empty : 'a t
  val length : 'a t -> int
  val make : int -> 'a -> 'a t
  val get : 'a t -> int -> 'a
  val set : 'a t -> int -> 'a -> unit
end
(** A data structure similar to arrays but allowing to overcome the 2^22 length
    limitation on 32-bit architecture. *)

val parse_channel : in_channel -> (data * obj LargeArray.t)
(** [parse_channel ch] reads the marshalled value at the position of [ch]
    and returns the entry point and the reification of the memory, leaving
    [ch] at the byte after the value. It is [parse_channel_with_counts]
    with the context of a library checked from the command line, whose file
    is ["<channel>"] and whose library and segment are ["<unknown>"]. So it
    refuses a value that holds a cycle, an item the [Analyze] grammar does
    not read, and a header whose counts the bytes left in the file cannot
    hold, each before anything is allocated from it, with
    [MarshalScan.Load_refused] naming those placeholders; stock framing
    failures raise [Failure] or [End_of_file]. *)

val parse_string : string -> (data * obj LargeArray.t)
(** [parse_channel] on the value at the start of a string, the string
    bounding it: [parse_string_with_counts] with the context of
    [parse_channel], whose file is ["<string>"]. *)

val parse_channel_with_counts :
  MarshalScan.context -> in_channel -> (data * obj LargeArray.t) * MarshalScan.counts
(** [parse_channel_with_counts ctx ch] reads the marshalled value at the
    position of [ch] with [MarshalScan]'s [Analyze] grammar and the context
    [ctx], the bytes left in the file after that position bounding it, and
    returns the entry point and the reification of the memory, and the
    scan's counts, leaving [ch] at the byte after the value. A refused
    stream raises [MarshalScan.Load_refused], or, for stock framing failures
    ([MarshalScan.scan_string]), [Failure] or [End_of_file], each before
    anything is allocated from the count or the item it refuses. *)

val parse_bytes_with_counts :
  MarshalScan.context -> Bytes.t -> len:int -> (data * obj LargeArray.t) * MarshalScan.counts
(** [parse_channel_with_counts] on the value at the start of the first
    [len] bytes of a buffer, those bytes bounding it. *)

val parse_string_with_counts :
  MarshalScan.context -> string -> (data * obj LargeArray.t) * MarshalScan.counts
(** [parse_bytes_with_counts] on a whole string. *)

(** {6 Functorized version} *)

module type Input = MarshalScan.Input
(** Type of inputs *)

module type S =
sig
  type input
  val parse : MarshalScan.context -> remaining:int -> input -> (data * obj LargeArray.t) * MarshalScan.counts
  (** [parse ctx ~remaining i] returns the entry point and the reification
      of the memory out of a marshalled structure, read from [i] by
      [MarshalScan.Make]'s item decoder with the [Analyze] grammar, which
      checks every item before this builds anything from it, and the scan's
      counts; [remaining] is the number of bytes [i] holds from the value's
      first. *)
end

module Make (M : Input) : S with type input = M.t
(** Functorized version of the previous code. *)

val instantiate : data * obj LargeArray.t -> Obj.t
(** Create the OCaml object out of the reified representation. A forward
    block of size 1 is created only once its field is, so that no
    collection can meet it before its field is set. *)
