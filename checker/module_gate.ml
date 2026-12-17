(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** {6 The same-module rule}

    No module twice on one path: a reading of the statement report's
    closure reads no module path that holds one module twice among its
    prefixes, and does not ask for the fields of a module while it is
    computing them. [Module_reading] compares the walk nodes of a path and
    of its prefixes ([admission]); [Earlier] compares the stored modules
    that the readings of the prefixes in one run reached
    ([Earlier.fields_of_mp]); and [Module_reading.fields_of_mp] meets the
    fields of a module asked for again while they are computed. A library
    that coqc compiled holds no such path; a crafted one whose links lead a
    module back into itself does, and there the reading answers as where the
    implementation cannot be read. Each refusal is recorded ([refuse]):
    [rocqchk -compare] fails a theorem whose closure met one. No run-wide
    cache keeps an answer computed while a taint counted
    ([Closure_types.shared]'s [taints]; [keep_unless_tainted]). *)

open Names
open Closure_types

let taint st = st.shared.taints <- st.shared.taints + 1

let stack_dependent st =
  st.shared.stack_events <- st.shared.stack_events + 1;
  taint st

(* [compute ()], kept by [keep] unless a taint counted while it ran
   ([Closure_types.shared]'s [taints]), since an answer computed around one
   can rest on it. *)
let keep_unless_tainted ?(tainted = fun _ -> ()) st compute keep =
  let taints = st.shared.taints in
  let x = compute () in
  if Int.equal taints st.shared.taints then keep x else tainted x;
  x

let refuse st r =
  let s = st.shared in
  (match r with Same_module _ -> taint st | Fields_again _ -> stack_dependent st);
  if Option.is_empty s.refused then s.refused <- Some r;
  match r with
  | Same_module { path; prefix } ->
    Mod_impl.debug_line "same module" path (fun () -> ModPath.to_string prefix)
  | Fields_again p -> Mod_impl.debug_line "fields again" p (fun () -> "they are being computed")

let clear_refusal st = st.shared.refused <- None

let replay_refusal st refusal =
  if Option.is_empty st.shared.refused then st.shared.refused <- refusal

(* The earlier record is kept when [compute] raises too, so that a
   diagnostic caller can later restore its own record without changing the
   refusal stored in an entry. *)
let capture_refusal st compute =
  let shared = st.shared in
  let previous = shared.refused in
  shared.refused <- None;
  Fun.protect
    ~finally:(fun () ->
        match previous with Some _ -> shared.refused <- previous | None -> ())
    (fun () -> let value = compute () in value, shared.refused)

let restoring_refusal st compute =
  let shared = st.shared in
  let first = shared.refused in
  Fun.protect ~finally:(fun () -> shared.refused <- first) compute

(* Whether the reading reads the module path [p], kept for the state:
   [Refused] where [p] or a prefix of it has the walk node
   ([Mod_impl.node]) of an earlier prefix, two nodes being the same where
   the stored module and each stored module of their frames are physically
   equal. A node is the walk's own reading of the path, which no answer of
   this reading, no strengthening and no view enters, so the answer is a
   function of the environment and the path, and it is computed from the
   root down before any reading work at [p]. A library that coqc compiled
   holds no path with one node twice: each module the walk descends to was
   completed before the one it descends from, or is read inside one more
   application; a crafted library whose links lead a module back into
   itself, as [B.K := B] makes [B.K.K] the module [B.K] again, does. *)
let rec admission st p =
  match ModPath.Map.find_opt p st.admissions with
  | Some found -> found
  | None ->
    let above = match p with
      | MPdot (enclosing, _) -> admission st enclosing
      | MPfile _ | MPbound _ -> Admitted []
    in
    let found = match above with
      | Refused _ as refused -> refused
      | Admitted nodes ->
        match Mod_impl.node st.env p with
        | Some (mb, frame) ->
          let same (_, mb', frame') = mb == mb' && List.equal (==) frame frame' in
          (match List.find_opt same nodes with
           | Some (prefix, _, _) -> Refused { path = p; prefix }
           | None -> Admitted ((p, mb, frame) :: nodes))
        | None -> Admitted nodes
    in
    st.admissions <- ModPath.Map.add p found st.admissions;
    found

let refused st p = match admission st p with
  | Admitted _ -> false
  | Refused { path; prefix } -> refuse st (Same_module { path; prefix }); true
