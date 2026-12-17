(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** The path at which a field's declaration is declared, read through the
    links of [Module_reading]. *)

val resolve_path :
  Closure_types.state -> block:bool -> Names.ModPath.t -> Names.Id.t -> Names.ModPath.t
(** [resolve_path st ~block mp lab]: [mp] with each alias and identity
    application on its path replaced by the module it names, repeatedly, to
    the end of a chain, for the field [lab] below [mp] (an
    inductive block where [block] holds). The path is read from its root
    down, each module's own type before its implementation: a module whose
    own type gives the field a body of its own, or holds its inductive block,
    ends the reading, so [B.loop] with [B : S := A], where [S] defines
    [loop], is [S]'s own declaration, and so is [B.N.loop] where [S] defines
    [N.loop], though [B.N] reads as [A.N]. A link is followed where the
    kernel links the module to its target, or the module's own type leaves
    the field out, declares it without a body, or gives it an alias whose
    body and kernel-name delta both link to the target's field. A
    user-written same-label Const body alone gives no such link. A submodule
    that a module's type makes the alias of another module ([with Module N
    := Y]) is read as that module, whether the module links to a target, is
    a structure or is an application. An unsealed structure, whose type is
    its implementation, is read through to the module below it. The result
    is the path at which the field's declaration is declared. A seal that
    leaves the field without a body is seen through as the kernel's own
    strengthening aliases are. A link from a module already followed, which
    only a crafted library holds, ends the reading, and the result is then
    [mp] itself. A module below a path the reading refuses for holding one
    module twice among its prefixes ([Module_gate.refuse]) is read as the
    environment declares it, as one below an implementation that cannot be
    read. The
    result is a dedup key, never a name the report prints.
    [Check_closure.named_once] keys each name by it. *)
