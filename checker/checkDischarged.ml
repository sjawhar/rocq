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
open Constr
open Declarations
open Environ
open CheckDischargedKeys

module RelDecl = Context.Rel.Declaration
module NamedDecl = Context.Named.Declaration

(** {6 Checking an opaque body discharged from sections}

    Discharging a section turns each use of a section definition [c] into
    [c x1 .. xn], the discharged [c] applied to the section variables, which
    are Rels of the block of binders that cooking puts in front of the body.
    The lazy machine (kernel/cClosure.ml) keeps the reduced value of a
    constant in a table for each side of a conversion, but [c xs]
    beta-reduces that value into a new closure at each occurrence, so the
    reduction of one occurrence is never shared with another. Inside the
    section, where coqc checks the body at Qed, the section variables are
    variables of the environment ([Var]), and [c] is a constant with no
    argument whose section hypotheses are those variables, reduced once. A
    chain of section definitions that each read the previous one twice
    makes the check of the discharged body exponential.

    So the body is checked here in that section form ([prepare]): each
    variable of the named block ([split]) becomes a variable of the
    environment, and each such [c xs] a fresh constant [c'] with no
    argument, whose section hypotheses are the variables of [xs] and whose
    value is [c]'s body at [xs]; each [c xs rest] of the body and of the
    statement becomes [c' rest]. The lazy machine keeps the value of [c']
    as it keeps any constant's, so [c'] is reduced once per conversion, as
    [c] is inside the section.

    The named block is the assumptions of the block before the first one
    whose type mentions a local definition of the block, a section [Let]
    ([split]). The local definitions, and the assumptions from that one on,
    stay binders of the rewritten body, in their order, so the stock check
    types them as it types the cooked body. The statement substitutes the
    [Let]s ([Cooking.abstract_as_type]) and the body keeps them as let-ins,
    whose typing substitutes their values in the type of what follows
    ([Typeops.execute] of LetIn), so the stock check compares a [Let]'s
    value with itself, or its Rel with itself, where it compares the
    statement with the type of the body, and the rewritten check does the
    same. A [Let] as a variable of the environment would meet its value
    there; so would an assumption named with the values substituted in its
    type, where the body uses it at a type that holds the [Let]'s Rel; and
    conversion reduces the value, by match and fixpoint reduction too,
    before it unfolds the variable or the Rel ([Conversion.eqappr]), which
    can take far longer than the whole stock check.

    Such a [c xs], a key, is a section constant applied first to as many
    variables of the named block as the cookings of this body apply it to
    ([CheckDischargedKeys.head]), and it is bound only if [c] occurs
    in no term that the check reads and that is not rewritten
    ([CheckDischargedKeys.find_keys]). Where conversion meets one constant
    on both sides, as in [c xs] against [c ts], it compares [xs] with [ts]
    first and stops there when they are convertible ([Conversion]:
    [conv_table_key], then [convert_stacks]). Against [c'] it unfolds one
    of the two instead, and then possibly a constant in its value, whose
    reduction the stock check never does and which can take far longer than
    the whole stock check. Cooking applies [c] to the same variables at
    each of its occurrences, so in the rewritten terms [c'] only meets
    [c']. Nothing here checks that: a body that applies [c] to other
    variables elsewhere gets one constant for each, which can make the
    check slower but changes no verdict
    ([CheckDischargedKeys.key_values]). A global constant can occur in
    other forms, as in [g n] against [g (0 + n)], so it is never a key; and
    the terms that are not rewritten, such as the named block or the type
    of a section lemma, hold [c xs] as it is.

    The binding pays where the value of a key holds keys: the stock check
    puts each of them in a new closure wherever it unfolds the key, so a
    chain of K section definitions, each holding the one before it twice,
    is reduced about 2^K times, and once each with the binding. Where no
    value holds keys twice, nothing doubles: the binding shares only the
    reduction of a key's value between the places where one conversion
    unfolds it, which need not repay the key search and the rewriting. So
    the keys are bound only when they form a chain, the value of one of
    them holding keys at least twice, counted as
    [CheckDischargedKeys.chain_gate] counts them (the chain gate, decided
    before any key's value is unfolded); else the stock check runs.

    This check types the pieces apart, where the stock check types the
    whole cooked body with one [HConstr.of_constr] (kernel/typeops.ml:
    856-858). That [of_constr] can change a leaf: [HConstr.nonrel_leaf]
    (kernel/hConstr.ml:337-342, called at :346-347) gives a [Const], [Ind]
    or [Construct] leaf the earlier entry of its hash that [eq_leaf]
    (:330-335) identifies with it, by the user name and the universe
    instance, so a later leaf of the same user name and another canonical
    name is typed as the earlier one. This check types the named block
    ([Typeops.infer_type] in [prepare]), each key [c xs] ([find_keys]) and
    the rewritten body, each with an [of_constr] of its own, and compares
    the domains of the named block with the statement, and binds the
    keys, with the terms as they are. A .vo file can make these differ
    from what the stock check types: a variable of the named block whose
    domain holds a constant with the user name of a constant in the domain
    of an earlier variable, and another canonical name. So the leaf gate
    ([leaf_gate]), once [find_keys] has passed the chain gate (a body with
    no chain pays nothing for it), falls back unless, among the leaves of
    the cooked body (the named block included), of the statement, and of
    the declarations of the inductives that their matches read, no two
    constants have one user name and two canonical names, no two
    inductives or constructors have one user mutual inductive and two
    canonical ones, and no constant names the module path of the keys'
    constants (so no leaf has the user or the canonical name of a [c']).

    The claim: with no pair of leaves among the cooked body, the
    statement, the named block, the declarations of the inductives that
    their matches read (their parameters, arity contexts and constructor
    contexts, and the inductive of each match) and every fresh [c'] that
    [HConstr.eq_leaf] identifies but [Constr.equal] does not, the stock
    check's single [of_constr] and the typing of the pieces see the same
    terms. Why:
    - Where [of_constr] enters a term that is not a subterm of the body:
      only at a [Case], where [of_constr_aux] builds the contexts of the
      return clause and of the branches from the inductive's declaration
      in the environment ([lookup_mind_specif], [expand_arity], with
      [mkIndU] of the case info's inductive, and [expand_branch_contexts],
      kernel/hConstr.ml:415-419, pushed with [of_constr] at :424 and
      465-470). The gate reads those declarations. [Fix] and [CoFix] push
      their own types ([push_rec], :217-223, 439-450), [Proj] only
      hashconses its name (:451-454), primitive values are leaves
      (:455-463), instances are hashconsed exactly (:405, 409, 413, 429,
      459), [push_assum], [push_letin] and [push_unknown_rel] (:201-245,
      482) only number binders by entries already made, and typing builds
      the inductive of a match from its case info outside the table
      ([HConstr.of_kind_nohashcons], kernel/typeops.ml:699-701).
    - [of_constr] (kernel/hConstr.ml:344-366) changes a term only where it
      replaces a node by an earlier entry of its table. A leaf goes by
      [nonrel_leaf] above. [eq_leaf] identifies two [Var]s by [Id.equal],
      which leaves nothing to change, and two [Const]s (or [Ind]s, or
      [Construct]s) when their user names are equal and their instances
      are [UVars.Instance.equal] (kernel/uVars.ml:181-183), which compares
      levels by their hash and their data (kernel/univ.ml:137-138), so the
      instance never changes. [Constr.equal] compares the canonical names
      and the instances (kernel/constr.ml:928-933, 978), so a pair that
      [eq_leaf] identifies and [Constr.equal] does not is one of the same
      user name and another canonical name. The gate refuses every such
      pair whatever their instances, and more: two names of the same
      structure whose stored hashes differ, which [of_constr] never
      compares, as it looks a leaf up by the hash of its user name
      (:264-266, 341). Without such a pair the earlier entry has the same
      user name, the same canonical name (their stored hashes included) and
      the same instance: it is the same leaf.
    - Any other node goes by [raw_equal] (:94-96, called at :358): the
      same binder uid for a [Rel], and [Constr.hasheq_kind]
      (kernel/constr.ml:1064-1104) on its kind, whose subterms are earlier
      entries compared physically and whose other data [of_constr_aux]
      (kernel/hConstr.ml:368-463) first hashconses in global tables whose
      equality is exact: names compare their user and their canonical
      parts (kernel/names.ml:442-443, 579-584, 717-739, 850-851, 921-922),
      a case info its inductive, parameters, constructor arities and style
      (kernel/constr.ml:1154-1159: every field that typing reads), a binder
      annotation its name and relevance (:1166-1174), an instance its
      levels (kernel/uVars.ml:116-118); sorts and identifiers are
      hashconsed as they are, and the relevance of a [Proj] or of a
      [Case]'s return clause is compared physically, unshared, which only
      shares less. An integer is compared physically (it is unboxed), a
      string by [Pstring.equal], and a float by [Float64.equal], which
      identifies every NaN (kernel/float64_common.ml:125-127); so does
      everything else in the kernel (git grep -n over kernel/ for
      Float64.sign, bits_of_float, Float64.to_float and Float64.to_string
      finds only the three printers, kernel/constr.ml:1449, genlambda.ml:159
      and vmvalues.ml:158, which print every NaN as "nan",
      float64_common.ml:26-27, 36): [Float64.to_float] maps every NaN to
      [nan] (float64_common.ml:46, float64.mli:39-41), [classify] has one
      NaN class (float64_common.ml:90), and [total_compare] treats NaNs as
      equal (:136-140). So a NaN shared with another changes no step. A
      [Rel] keeps its index; its uid names its binder by the binder's type,
      or value and type ([push_assum], [push_letin],
      kernel/hConstr.ml:206-245), and changes no term. So such a node is
      replaced by one built from the same entries with the same data: the
      same term.
    - [Typeops.execute] keeps the type of each node of more than one
      occurrence in a table (kernel/typeops.ml:602-610) made for each call
      (:829) and keyed by those entries ([HConstr.Tbl.find_opt] with
      [equal], kernel/hConstr.ml:84-86, 137-143): it gives an entry the
      type that typing it computes, that of the same term in the same
      binders. No two calls share it, so neither do the stock check and
      this one, nor the pieces.
    So each [of_constr], the stock check's of the cooked body and this
    check's of the named block, of each [c xs] and of the rewritten body
    (whose other leaves are the variables of the named block, compared by
    [Id.equal], and the [c'], whose names no other leaf has), types its
    term as it is; [prepare] says why the pieces, typed as they are, are
    accepted only where the cooked body, typed as it is, is.

    The keys' constants live in a module path that holds 16 bytes of
    /dev/urandom, read once per process ([key_path]); without them, every
    body takes the stock check. A .vo file can name any module path, and
    conversion compares two constants by their canonical names, also where
    it unfolds a global constant, whose body this check does not read. With
    the random module path, a .vo file names a [c'] only by guessing 128
    bits: for q distinct guessed paths in one input, the chance that one is
    the path is at most min(1, q / 2^128), the bytes being uniform and
    independent of the input; the gate still refuses a leaf that names it.
    When no input names the path, no output, error or verdict depends on
    these bytes: no message holds the name of a key's constant (an error of
    the rewritten check falls back), and the debug output names the
    constant checked.

    The steps, in order:
    - [check]: the early exits listed there;
    - [peel]: the block, the first binders of the body;
    - [split]: the named block, and the body under it;
    - [CheckDischargedKeys.has_key]: for a body with no key that can be
      bound, the stock check runs;
    - [Typeops.infer_type] types the named block in one pass, then
      [statement_in_block] compares each domain of the statement with its
      variable and gives the statement under the named block;
    - [CheckDischargedKeys.find_keys]: if they form a chain, the keys to
      bind, each with its value and type, within a budget of work;
    - [leaf_gate]: the leaves of the cooked body, of the statement and of
      the inductive declarations that their matches read, within a budget
      of its own;
    - [prepare]: the named block and the keys' constants, in the
      environment, and [subst] rewrites the body and the statement with
      them;
    - [check]: [stock], the stock check that [Mod_checking] passes in, runs
      on the rewritten body and statement, in the environment that holds the
      named block and the constants.

    When that does not accept, [stock] runs on the cooked body instead, and
    its verdict and error stand: a shape that this check does not expect, a
    refusal of the rewritten body, and the exceptions that [falls_back]
    selects all fall back. So this check refuses nothing itself, and the
    verdicts are the stock check's as long as the stock check accepts the
    cooked body whenever it accepts the rewritten one ([prepare] says why
    it does). The comment of each function says why it keeps that. *)

(* The exceptions that run the stock check: every one but an interrupt, a
   timeout and memory exhausted, which end rocqchk as they end the stock
   check. This check does the kernel's work in another order than the
   stock check, on pieces of the body: on a .vo file that the stock check
   refuses, it can meet an anomaly or a failed assertion (a constant
   missing from the environment, an instance of the wrong length) before
   the stock check would meet its own error, and running the stock check
   then gives that error. Falling back never accepts more: the stock check
   decides. *)
let falls_back = function
  | Sys.Break | Out_of_memory | Control.Timeout -> false
  | _ -> not (Memprof_coq.is_interrupted ())

(* With the debug flag "discharged" on (rocqchk -d discharged), [check]
   prints, for each opaque body, which check decided it: "the rewritten
   check accepted <constant>", or "the stock check ran for <constant>",
   followed by " (the leaf gate)" when the leaf gate found a clash
   ([Leaf_clash]); a budget that it runs out of falls back as any other. *)
let debug = CDebug.create ~name:"discharged" ()

(* [peel n body]: the block, the first [n] binders of the body, as cooking
   puts it there ([Cooking.abstract_as_body]: [it_mkLambda_or_LetIn]); [n]
   is the number of section names that the cookings abstract. Its
   declarations, the outermost first, and the body under it. A body with
   fewer binders is not of that shape. [Term.decompose_lambda_n_decls]
   would skip a [Cast] between the binders, which the stock check types;
   this check falls back on such a body. *)
let peel n body =
  let rec peel i acc c =
    if Int.equal i n then Array.of_list (List.rev acc), c
    else match kind c with
      | Lambda (na, t, c) -> peel (i + 1) (RelDecl.LocalAssum (na, t) :: acc) c
      | LetIn (na, v, t, c) -> peel (i + 1) (RelDecl.LocalDef (na, v, t) :: acc) c
      | _ -> raise Fallback
  in
  peel 0 [] body

(* The named block and the body under it. *)
type split = {
  ctx : rel_context; (* the named block, innermost first *)
  rest : constr; (* the body under it *)
}

(* [split decls body rest]: for the block [decls] of [body], with [rest]
   under it (from [peel]), the named block: its assumptions before the
   first one whose type mentions a local definition of the block (the
   header says why), at least one. The body under it is the other binders
   of the block, in their order, around [rest]. When the named block is
   the first binders of the block, that is [body] under them; else its
   terms are re-indexed, in one pass over [rest]: the named block first,
   the other binders after it, which none of the named types mentions. A
   term at position [p] of the block (under its binders before [p])
   mentions the binder at position [i] as Rel [p - i] at depth 0; under
   [named] variables of the named block, then [kept] other binders, that
   is Rel [kept + named - j] for the [j]th variable and Rel [kept - j] for
   the [j]th other binder, from 0. *)
let split decls body rest =
  let n = Array.length decls in
  let is_let i = i >= 0 && RelDecl.is_local_def decls.(i) in
  let mentions_let i t =
    let exception Found in
    let memo = Memo.create ~size:16 () in
    let rec walk k c = match kind c with
      | Rel r -> if r > k && is_let (i - (r - k)) then raise Found
      | _ when is_leaf c -> ()
      | _ -> memoized memo k c (fun () -> Constr.iter_with_binders succ walk k c)
    in
    match walk 0 t with
    | () -> false
    | exception Found -> true
  in
  let rec cut i =
    if Int.equal i n then n
    else match decls.(i) with
      | RelDecl.LocalAssum (_, t) when mentions_let i t -> i
      | RelDecl.LocalAssum _ | RelDecl.LocalDef _ -> cut (i + 1)
  in
  let cut = cut 0 in
  let is_named i = i < cut && RelDecl.is_local_assum decls.(i) in
  let named, kept = List.partition is_named (List.init n Fun.id) in
  let named = Array.of_list named and kept = Array.of_list kept in
  let m = Array.length named in
  let () = if Int.equal m 0 then raise Fallback in
  if Int.equal named.(m - 1) (m - 1) then
    let rec under i c =
      if Int.equal i m then c
      else match kind c with
        | Lambda (_, _, c) | LetIn (_, _, _, c) -> under (i + 1) c
        | _ -> raise Fallback
    in
    let ctx = Array.rev_to_list (Array.sub decls 0 m) in
    { ctx; rest = under 0 body }
  else
    let index = Array.make n 0 in
    let () = Array.iteri (fun j i -> index.(i) <- j) named in
    let () = Array.iteri (fun j i -> index.(i) <- j) kept in
    let visit c = if not (canonical c) then raise Fallback in
    let reindex ~p ~named:nn ~kept:nk t =
      subst_rels ~visit (fun k r ->
          let i = p - r in
          let () = if i < 0 then raise Fallback in
          let s = if is_named i then nk + nn - index.(i) else nk - index.(i) in
          let () = if s <= 0 then raise Fallback in
          mkRel (k + s)) t
    in
    let ctx = Array.rev_to_list (Array.mapi (fun j i ->
        RelDecl.map_constr (reindex ~p:i ~named:j ~kept:0) decls.(i)) named) in
    let kept_ctx = Array.rev_to_list (Array.mapi (fun j i ->
        RelDecl.map_constr (reindex ~p:i ~named:m ~kept:j) decls.(i)) kept) in
    let rest = reindex ~p:n ~named:m ~kept:(Array.length kept) rest in
    { ctx; rest = Term.it_mkLambda_or_LetIn rest kept_ctx }

(* [statement_in_block env ctx ty]: the environment [env] with the named
   block [ctx] pushed, and [ty] under that block.

   The statement abstracts the section variables but substitutes the
   section [Let]s ([Cooking.abstract_as_type]: [it_mkProd_wo_LetIn]), so
   each assumption of the block takes one product of [ty], in order, and
   the named block takes its first ones. [ty] is closed
   ([check_constant_declaration] typed it in an empty context), so what is
   left is under the named block.

   The stock check compares the type of the whole body with [ty] by
   [conv_leq], which compares the domains of two products with CONV
   ([Conversion.ccnv]), in the binders before them, where the type of the
   body has the [Let]s substituted ([Typeops.execute] of LetIn). Each
   domain of the named block is compared here with CONV with the type of
   its variable, which mentions no [Let] ([split]), in the variables
   before it; the stock check compares the others itself, with the
   statement under the named block. [prepare] typed the named block
   before, and the domains are compared in order, so each is well typed in
   the variables before it. *)
let statement_in_block env ctx ty =
  let rec walk env ty = function
    | [] -> env, ty
    | d :: ctx ->
      match kind ty with
      | Prod (_, dom, ty) ->
        let () = match Conversion.conv env (RelDecl.get_type d) dom with
          | Result.Ok () -> ()
          | Result.Error () -> raise Fallback
        in
        walk (push_rel d env) ty ctx
      | _ -> raise Fallback
  in
  walk env ty (List.rev ctx)

(* [subst ids n key ~spend ~size t]: [t], a term under the first [n]
   variables of the named block, in the named form ([prepare]): the Rel of
   the variable at position [i] (from 0, the outermost), Rel [k + n - i] at
   binder depth [k] in [t], becomes [Var ids.(i)], and a Rel free beyond
   those variables skips them; and a node [c] at depth [k] for which
   [key k c] is [Some (c', p)], an occurrence [c xs rest] of a key with [p]
   arguments, becomes [c' rest]. The other nodes are rebuilt by
   [map_with_binders], which goes under the binders of case branches,
   return clauses and fixpoint bodies. [spend ()] runs at each node that it
   computes. The memo starts with [size] slots: [prepare] gives few to the
   named block and to the value and type of a key, which are mostly small,
   and many to the body and the statement. *)
let subst ids n key ~spend ~size =
  let memo = Memo.create ~size mkProp in
  let rec go k c = match kind c with
    | Rel r ->
      if r <= k then c
      else if r <= k + n then mkVar ids.(k + n - r)
      else mkRel (r - n)
    | _ when is_leaf c -> c
    | _ ->
      memoized memo k c (fun () ->
          spend ();
          match key k c with
          | Some (cst, p) ->
            let args = snd (destApp c) in
            let rest = Array.init (Array.length args - p) (fun i -> go k args.(p + i)) in
            mkApp (mkConstU (cst, UVars.Instance.empty), rest)
          | None -> map_with_binders succ go k c)
  in
  go 0

(* The variable at position [i] (from 0, the outermost) of the named block. *)
let block_id i = Id.of_string ("rocqchk_block_" ^ string_of_int i)

(* [key_path]: the module path of the keys' constants,
   rocqchk_discharged_keys_ followed by 16 bytes of /dev/urandom in hex,
   read once per process (the header says why); [None] when the read
   fails or is short, and then [check] runs the stock check on every body.
   [names_key_path path c]: whether the user or the canonical name of [c]
   is in [path]. [key_constant path j]: the constant of the [j]th key. *)
let key_path = lazy (
  let bytes = 16 in
  match open_in_bin "/dev/urandom" with
  | exception Sys_error _ -> None
  | ic ->
    let read = try Some (really_input_string ic bytes) with End_of_file | Sys_error _ -> None in
    let () = close_in_noerr ic in
    Option.map (fun s ->
        (* [s] is 16 bytes, the size of a digest: [Digest.to_hex] writes
           them in hex, it hashes nothing *)
        let hex = Digest.to_hex s in
        ModPath.MPfile (DirPath.make [Id.of_string ("rocqchk_discharged_keys_" ^ hex)]))
      read)

let names_key_path path c =
  ModPath.equal (KerName.modpath (Constant.user c)) path
  || ModPath.equal (KerName.modpath (Constant.canonical c)) path

let key_constant path j =
  Constant.make2 path (Id.of_string ("key_" ^ string_of_int j))

(* The leaf gate (the header says why it is there, and why what it reads
   is enough): [leaf_gate env ~budget ~in_key_path terms] raises
   [Leaf_clash] when, among the leaves of [terms] and of the declarations
   of the inductives that their matches read in [env] (the parameters, the
   arity contexts and the constructor contexts, which [HConstr.of_constr]
   enters at a match through [Inductive.expand_arity] and
   [expand_branch_contexts]), the inductive of each match counting as a
   leaf:
   - two constants have user names of one structure (the label and the
     module path, as [KerName.compare] compares them) but not the same
     user name and the same canonical name ([same_name]: the same
     structure and the same stored hash);
   - two inductives or constructors do so for their mutual inductives;
   - a constant names the module path of the keys' constants
     ([in_key_path]);
   [NameTbl] hashes a name by its structure and not by its stored hash
   ([KerName.hash]), so that two names whose stored hashes differ meet in
   one bucket, where [same_name] tells them apart. The gate enters each
   node, leaves included, once ([memoized], at depth 0: what it notes
   depends on no Rel), reads each mutual inductive once, as
   [Inductive.lookup_mind_specif] finds it (falling back on one that the
   environment does not hold), and spends one node of [budget] for each
   node it enters; past it, it falls back. It reads more of a declaration
   than [HConstr.of_constr] enters, which reads only the parameters and
   the matched packet's arity and constructor contexts
   (kernel/environ.ml:410-437): every packet of the mutual block, and each
   constructor's conclusion besides its context. Reading more can only
   make it fall back more often. A float leaf is entered and spent as a
   [Const], [Ind] or [Construct] is (an integer or a string is neither),
   and notes nothing: [of_constr] shares two NaNs, which the kernel cannot
   tell apart (the header). *)
module NameTbl = Hashtbl.Make (struct
    type t = KerName.t
    let equal a b = Int.equal (KerName.compare a b) 0
    let hash kn =
      Hashset.Combine.combine (ModPath.hash (KerName.modpath kn)) (Id.hash (KerName.label kn))
  end)

module MindTbl = Hashtbl.Make (MutInd.UserOrd)

let same_name a b = Int.equal (KerName.compare a b) 0 && Int.equal (KerName.hash a) (KerName.hash b)

let leaf_gate env ~budget ~in_key_path terms =
  let left = ref budget in
  let spend () = if !left <= 0 then raise Fallback else decr left in
  let constants = NameTbl.create 64 and minds = NameTbl.create 16 in
  let note names user canonical = match NameTbl.find_opt names user with
    | Some (u, c) -> if not (same_name u user && same_name c canonical) then raise Leaf_clash
    | None -> NameTbl.add names user (user, canonical)
  in
  let note_mind mind = note minds (MutInd.user mind) (MutInd.canonical mind) in
  let read = MindTbl.create 16 in
  let pending = ref [] in
  let meet_match (mind, _) =
    note_mind mind;
    if not (MindTbl.mem read mind) then begin
      MindTbl.add read mind ();
      pending := mind :: !pending
    end
  in
  let leaf c = match kind c with
    | Const (cst, _) ->
      if in_key_path cst then raise Leaf_clash;
      note constants (Constant.user cst) (Constant.canonical cst)
    | Ind ((mind, _), _) | Construct (((mind, _), _), _) -> note_mind mind
    | _ -> ()
  in
  let memo = Memo.create () in
  let rec walk c = match kind c with
    | Rel _ | Var _ | Meta _ | Sort _ | Int _ | String _ -> ()
    | Const _ | Ind _ | Construct _ | Float _ -> memoized memo 0 c (fun () -> spend (); leaf c)
    | _ ->
      memoized memo 0 c (fun () ->
          spend ();
          let () = match kind c with
            | Case (ci, _, _, _, _, _, _) -> meet_match ci.ci_ind
            | _ -> ()
          in
          Constr.iter walk c)
  in
  let walk_decl d = RelDecl.iter_constr walk d in
  let rec drain () = match !pending with
    | [] -> ()
    | mind :: rest ->
      pending := rest;
      let () = if not (mem_mind mind env) then raise Fallback in
      let mib = lookup_mind mind env in
      List.iter walk_decl mib.mind_params_ctxt;
      Array.iter (fun mip ->
          List.iter walk_decl mip.mind_arity_ctxt;
          Array.iter (fun (ctx, t) -> List.iter walk_decl ctx; walk t) mip.mind_nf_lc)
        mib.mind_packets;
      drain ()
  in
  List.iter walk terms;
  drain ()

(* [prepare env path ci n body ty]: the environment in which [check] runs
   the stock check, and the body and the statement under the named block,
   rewritten; [path] is the module path of the keys' constants
   ([key_path]).

   The named block's variable at position [i] (from 0, the outermost)
   becomes the assumption [block_id i] of the environment, with its
   relevance and its type in the named form ([subst]). The [j]th binding
   becomes the constant [key_constant path j]: its section hypotheses are
   the variables that its key applies [c] to, in the order of the named
   block, each the very declaration pushed; its value is the key's value
   and its type the key's type, both in the named form with the keys
   before it bound; its relevance is [c]'s; it has no universe, no code,
   and the typing flags of the body. The constants are added to the
   environment unchecked: their values are never typed ([find_keys]).
   They are outside every fixpoint of the body.

   That is the form in which coqc checks the body at Qed inside the
   section, where [c]'s section hypotheses are its own variables, and the
   stock check accepts the cooked body whenever it accepts it: putting
   back the named block's Rels for its variables and [c xs] for each [c']
   maps each step of the rewritten check to a step of the stock check on
   the cooked body, each check typing its terms as they are (the leaf
   gate, the header says why). Typing [c'] reads its canonical name and
   its type ([Typeops.type_of_constant]). A key's value and type mention,
   of the named block, only the variables of the key ([unfold],
   [find_keys]), and, of the keys' constants, only those of keys before
   it, whose variables are among the key's, as inside the section a
   constant's body and type mention only its own variables and constants
   declared before it. Typing [c'] gives the type that typing [c xs] gives
   ([find_keys] typed it);
   unfolding [c'] gives the term that unfolding [c] reaches at [xs]
   ([unfold]); a variable of the named block has the type and the
   relevance of its Rel, and no value; the other binders of the block are
   binders of the rewritten body, as they were of the cooked one; and the
   guard checker unfolds [c'] as it unfolds [c], and treats a variable of
   the named block as the Rel of an assumption ([Inductive]: the [Const],
   [Var] and [Rel] cases of [check_one_fix] and [check_one_cofix], and
   [whd_all] in [subterm_specif]).

   No term that the check reads but the rewritten ones names these
   variables or constants. [find_keys] gives up on a [Var] in a term that
   it reads. A library that rocqchk checks holds no [Var] (typing one in
   an empty named context fails). The keys' constants are in a module path
   of random bytes ([key_path]), which the leaf gate and [find_keys]
   refuse in the terms that they read. This gives up when the environment
   holds the user name of a key's constant ([mem_constant]: [Cmap] is
   keyed by user names, kernel/names.ml:601 and kernel/environ.ml:323). A
   constant of the environment whose canonical name is that of a key's
   constant and whose user name is not has, as its canonical name, the
   user name of a constant of the environment ([Environ.add_constant_key],
   kernel/environ.ml:783-790), so the same test covers it. [check] gives
   up on an environment with a named variable. A library that rocqchk
   admits without checking is trusted here as everywhere.

   Each key's constant has the default level in the oracle (else this
   gives up). Conversion asks the oracle which of two heads to unfold when
   both have a value ([Conversion.eqwhnf], [Conv_oracle.oracle_compare]):
   a constant at its level, and a Rel bound to a local definition as
   [None], which [oracle_compare] treats as [Expand]. The rewritten check
   changes these heads in one way only: [c] at the default level
   ([key_values]) is [c'] at the default level, which [oracle_compare]
   orders as [c] against every head: against a Rel by the levels, and
   against a constant [g], another key's constant included, as [Same] at
   equal levels, where conversion unfolds by [l2r] ([check] runs the stock
   check with an unfolding heuristic on, which would order [c'] and [g] by
   what the environment records of [c'], not of [c]). The local
   definitions of the block are Rels of let-ins in both checks, and a
   variable of the named block has no value, as its Rel, so every other
   pair of heads is the stock check's. The verdict does not depend on the
   order anyway ([key_values]). *)
let prepare env path ci n body ty =
  let decls, rest = peel n body in
  let sp = split decls body rest in
  let m = List.length sp.ctx in
  let in_key_path = names_key_path path in
  let ks = search env ci m in
  let () = if not (has_key ks sp.rest) then raise Fallback in
  (* The named block typed in one pass, as the product of its variables
     over Prop: [Typeops.infer_type] checks the universes of all their
     types at once, and its [execute] of Prod types each type in the
     variables before it with the [execute_is_type] and [check_assum_annot]
     that the stock check's [execute] of Lambda uses; the sort of a product
     ([sort_of_product]) and the type of Prop refuse nothing. That refuses
     what [Typeops.check_context] refuses, which types each variable apart,
     and whose [HConstr.of_constr] then enters every Rel before it, the
     square of the size of the block. The rest of the check reads the
     named block as it is, not as the judgment gives it: the leaf gate
     below falls back wherever the two could differ (the header). *)
  let _ : unsafe_type_judgment = Typeops.infer_type env (Term.it_mkProd_or_LetIn mkProp sp.ctx) in
  let env_block, concl = statement_in_block env sp.ctx ty in
  let keys, bindings, spend, gate_budget = find_keys ks ~in_key_path env_block sp.ctx [sp.rest; concl] in
  (* With no key there is nothing to share, and the stock check runs. *)
  let () = if Array.is_empty bindings then raise Fallback in
  (* The leaf gate, after the chain gate of [find_keys], within a budget of
     its own, on the cooked body (the named block included) and the
     statement. *)
  let () = leaf_gate env ~budget:gate_budget ~in_key_path [body; ty] in
  let ids = Array.init m block_id in
  let bind_none _ _ = None in
  let block = List.mapi (fun i d ->
      let na = Context.make_annot ids.(i) (RelDecl.get_relevance d) in
      NamedDecl.LocalAssum (na, subst ids i bind_none ~spend:ignore ~size:16 (RelDecl.get_type d)))
      (List.rev sp.ctx)
  in
  let env_named = List.fold_left (fun env d -> push_named SecVar d env) env block in
  let constants = Array.init (Array.length bindings) (key_constant path) in
  let fresh c' =
    not (mem_constant c' env)
    && Conv_oracle.is_transparent (Conv_oracle.get_strategy (oracle env) (Conv_oracle.EvalConstRef c'))
  in
  let () = if not (Array.for_all fresh constants) then raise Fallback in
  (* [bound j]: the [key] of [subst] that binds the first [j] keys *)
  let bound j k c = match key_of ks k c with
    | Some key ->
      begin match KeyTbl.find_opt keys key with
      | Some i when i < j -> Some (constants.(i), Array.length (snd key))
      | Some _ | None -> None
      end
    | None -> None
  in
  let flags = typing_flags env in
  let env' = Array.fold_left_i (fun j env b ->
      let sub = subst ids m (bound j) ~spend ~size:16 in
      (* the declarations of the key's variables, the innermost first as in
         a named context: Rel [r] at depth 0 is the variable at position
         [m - r] *)
      let own = Array.make m false in
      let () = Array.iter (fun r -> own.(m - r) <- true) (snd b.key) in
      let hyps = List.fold_left_i (fun i hyps d -> if own.(i) then d :: hyps else hyps) 0 [] block in
      let cb = {
        const_hyps = hyps;
        const_univ_hyps = UVars.Instance.empty;
        const_body = Def (sub b.value);
        const_type = sub b.typ;
        const_relevance = b.relevance;
        const_body_code = Vmemitcodes.BCuncompiled;
        const_universes = Monomorphic;
        const_inline_code = false;
        const_typing_flags = flags;
        const_def_height = None;
      } in
      add_constant constants.(j) cb env)
      env_named bindings
  in
  let subst_root = subst ids m (bound (Array.length bindings)) ~spend:ignore ~size:1024 in
  env', subst_root sp.rest, subst_root concl

(* Which check decided a body: the rewritten one, the stock one, or the
   stock one after a clash of the leaf gate (for the debug output). *)
type outcome = Rewritten | Stock | Leaf_gate

let check env kn sub ci body ty ~stock =
  (* The early exits, for which the stock check runs on the cooked body at
     once:
     - without [share_reduction] the lazy machine keeps no value, a
       constant's no more than any other;
     - with the VM or native conversion on, typing a cast compiles terms,
       where [c'], a constant with no code, would be an atom and [c xs]
       computes ([Vmsymtable.slot_for_getglobal]); rocqchk runs without
       the VM by default, and never with native conversion;
     - with an unfolding heuristic of the typing flags on, conversion orders
       [c'] and another constant by what the environment records of [c']
       ([prepare]);
     - with rewrite rules allowed, the order of unfolding that a binding can
       change may change the verdict ([key_values], [prepare]);
     - a body with no block was not discharged;
     - a body under a module substitution, as one of a module that an
       [Include] copies, names its section constants otherwise than its
       cooking information does ([CheckLibrary.indirect_accessor]), so
       nothing would be bound;
     - an environment with a named variable is not one that the named block
       can extend ([prepare]);
     - without 16 bytes of /dev/urandom, there is no module path for the
       keys' constants ([key_path]).
     Otherwise the stock check runs on the cooked body once, unless it
     accepted the rewritten one. *)
  let flags = typing_flags env in
  let outcome =
    if not (flags.share_reduction && not flags.enable_VM && not flags.enable_native_compiler
            && not flags.unfold_dep_heuristic && not flags.unfold_height_heuristic
            && not (rewrite_rules_allowed env)
            && List.is_empty sub && List.is_empty (named_context env))
    then Stock
    else
      let n = List.fold_left (fun n info ->
          n + Id.Set.cardinal (Cooking.names_info info)) 0 ci
      in
      if Int.equal n 0 then Stock
      else match Lazy.force key_path with
      | None -> Stock
      | Some path ->
        match prepare env path ci n body ty with
        | exception Leaf_clash -> Leaf_gate
        | exception e when falls_back e -> Stock
        | (env', rest', concl') ->
          (* The very same check as the stock check of the cooked body, run
             on the rewritten body and statement under the named block
             ([prepare] says why it accepts only what the stock check
             accepts). *)
          match stock env' rest' concl' with
          | () -> Rewritten
          | exception e when falls_back e -> Stock
  in
  match outcome with
  | Rewritten ->
    debug Pp.(fun () -> str "the rewritten check accepted " ++ str (Constant.to_string kn))
  | Stock | Leaf_gate as o ->
    let why = match o with Leaf_gate -> " (the leaf gate)" | Stock | Rewritten -> "" in
    debug Pp.(fun () -> str "the stock check ran for " ++ str (Constant.to_string kn) ++ str why);
    stock env body ty
