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

val parse_channel :
  MarshalScan.context -> in_channel -> (data * obj LargeArray.t) * MarshalScan.counts
(** [parse_channel ctx ch] reads the marshalled value at the position of
    [ch] with [MarshalScan]'s [Analyze] grammar and the context [ctx], the
    bytes left in the file after that position bounding it, and returns the
    entry point and the reification of the memory, and the scan's counts,
    leaving [ch] at the byte after the value. A refused stream raises
    [MarshalScan.Load_refused], or, for the framing failures the checker
    reported before ([MarshalScan.scan_string]), [Failure] or
    [End_of_file], each before anything is allocated from the count or the
    item it refuses. *)

val parse_bytes :
  MarshalScan.context -> Bytes.t -> len:int -> (data * obj LargeArray.t) * MarshalScan.counts
(** [parse_channel] on the value at the start of the first [len] bytes of
    a buffer, those bytes bounding it. *)

val parse_string : MarshalScan.context -> string -> (data * obj LargeArray.t) * MarshalScan.counts
(** [parse_bytes] on a whole string. *)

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
