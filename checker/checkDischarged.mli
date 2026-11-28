(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

val check : Environ.env -> Names.Constant.t -> Mod_subst.substitution list
  -> Cooking.cooking_info list -> Constr.constr -> Constr.types
  -> stock:(Environ.env -> Constr.constr -> Constr.types -> unit) -> unit
(** [check env kn sub ci body ty ~stock]: [env] is the environment of the
    opaque constant [kn] (after [push_subgraph]), [body] its cooked body
    (after [subst_mps_list sub]), [ty] its statement ([const_type]), [sub]
    and [ci] its module substitutions and cooking information
    ([Opaqueproof.repr]). [stock env body ty] is the stock check. Accepts
    when [stock] accepts the body and the statement with some section
    variables named and some applications of section constants bound once
    each, by constants, in the environment (checkDischarged.ml says which,
    and why the verdict stays [stock]'s). Otherwise runs [stock env body ty]
    once, whose verdict and error stand; without [share_reduction], with
    the VM, native conversion, an unfolding heuristic or rewrite rules on,
    for a body with no block, with [sub] not empty, for an [env] with named
    variables, or without 16 bytes of /dev/urandom for the module path of
    those constants, runs only that.

    Before the rewritten check runs, the leaf gate falls back unless, among
    the leaves of the cooked body (its block included) and of the
    statement, no two constants have one user name and two canonical names
    (nor two inductives or constructors one user mutual inductive and two
    canonical ones), no constant names the module path of the keys'
    constants, and no two NaN floats differ in their bits. With no pair of
    leaves that [HConstr.eq_leaf] identifies but [Constr.equal] does not,
    [stock]'s single [HConstr.of_constr] of the cooked body and the typing
    of the pieces see the same terms (checkDischarged.ml says why).

    An interrupt, a timeout, memory exhausted or an anomaly ends it, as
    [CErrors.noncritical] has it; Stack_overflow runs [stock]. With the
    debug flag "discharged" on, prints which check decided the body. *)
