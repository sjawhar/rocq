(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

open Util
open Names
open Declarations

let typing_flags obj (tf : typing_flags) acc =
  let add ok kind acc = if ok then acc else (kind, obj) :: acc in
  acc
  |> add tf.check_universes "type-in-type"
  |> add tf.check_guarded "unsafe-fixpoint"
  |> add tf.check_eliminations "unchecked-eliminations"

(* The same test as vernac/assumptions.ml's [uses_uip]. *)
let uses_uip mib =
  Array.exists (fun mip ->
      Option.is_empty mip.mind_squashed
      && (match mip.mind_relevance with Sorts.Irrelevant -> true | _ -> false)
      && Int.equal (Array.length mip.mind_nf_lc) 1
      && Int.equal (List.length (fst mip.mind_nf_lc.(0))) (List.length mib.mind_params_ctxt))
    mib.mind_packets

let of_constant kn cb = typing_flags (GlobRef.ConstRef kn) cb.const_typing_flags []

let of_mind mind mib =
  let name = GlobRef.IndRef (mind, 0) in
  let tf = mib.mind_typing_flags in
  let flags = typing_flags name tf [] in
  let add cond kind flags = if cond then (kind, name) :: flags else flags in
  flags
  |> add (not tf.check_positive) "assumed-positive"
  |> add (uses_uip mib) "uip"
  |> add (not tf.indices_matter
          && Array.exists (fun mip -> mip.mind_relies_on_indices_not_mattering) mib.mind_packets)
    "indices-not-mattering"
