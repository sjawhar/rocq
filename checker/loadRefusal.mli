(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The checker's refusal of an object read from a [.vo] file: the run ends
    with exit code 1 and one line naming the file, the library and the
    segment. *)

type refusal = {
  r_file : string;
  (** the file the checker read the library from, else the file the load
      path gives it, else [no file of library <l> is loaded] *)
  r_library : string;  (** the library's name, through [text] *)
  r_segment : string;  (** the segment, or ["table of segments"] *)
  r_reason : string;  (** why, each piece read from the file through [text] *)
}

exception Load_refused of refusal
(** A registered user error (exit code 1), printed as [refusal_text]. *)

val refusal_text : refusal -> string
(** [Corrupted file "<file>": library <library>, segment <segment>: <reason>.
    Try to rebuild it.], on one line. *)

val is_load_refusal : exn -> bool

val text : string -> string
(** [System.bounded_text ~escape:true CheckNames.text_bound]: the form of a
    piece of a [.vo] file in a refusal, so that the refusal holds only
    printable ASCII apart from the file's path. *)

val refuse : file:string -> library:Names.DirPath.t -> segment:string -> string -> 'a
(** [refuse ~file ~library ~segment reason] raises [Load_refused], the library
    through [text]. The reason is used as given: its caller passes each piece
    it takes from the file through [text] once. *)
