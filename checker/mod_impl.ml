(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** What a module's implementation declares, where the environment holds an
    interface instead.

    [Module M : T := E] and [Module M : T. ... End M] put T in the
    environment, so a field T declares as a parameter has no body there even
    where E or the structure defines it. The summary's Axioms section reads
    "no body" as "assumed", and so reported a definition as an axiom
    (dispatch://BET-245): for [Module Asc : U := Plain] with
    [Definition q := Asc.p], [rocqchk -o] printed Seal2.Asc.p while
    [Print Assumptions] on a proof that uses it reads "Closed under the
    global context".

    [defines_constant] answers the one question that tells the two apart, the
    way [Print Assumptions] answers it ([lookup_constant_in_impl] in
    vernac/assumptions.ml): it resolves the constant's module path through
    the implementations the environment holds and reads whether the
    implementation gives that field a body.

    A functor application is read the same way: [Module R := F A] and
    [Module R : T := F A] are implemented by the body of F, with F's
    parameter standing for A, as [fields_of_expr] in vernac/assumptions.ml
    reads them. So a field T declares as a parameter and F defines has a
    body, and a field F leaves without one is an axiom of R, named R.x, the
    name Print Assumptions prints for it. [application_axioms] lists those
    fields. The substitution of an application, F's path to R's and each
    parameter to its argument, is applied to the module paths the walk
    follows inside F's body, and to nothing else: the terms of the body are
    never read, and no renaming changes whether a field has a body.

    [defines_constant] answers [false] wherever no implementation says,
    which keeps the name its caller would print. It reads an implementation
    and never a type: a module type can carry [Module M : T := E] of its
    own, and a module declared with [Declare Module] carries nothing else,
    while neither says what an implementation of it binds. The type of
    [Module M. ... End M], and of a functor declared without an ascription,
    is its implementation, and is read as one. [application_axioms] reads
    types as well: a declared module's, and those of an application of a
    functor that has no body. There it lists every constant those types
    declare without a body, which can be more names than Print Assumptions
    prints; its comment below says where.

    Where the walk stops before it has read an implementation that exists,
    at one of the stops below, both functions raise a user error, and
    rocqchk -o prints no summary: a summary that could leave out an axiom
    of the implementation not read is never printed.

    The statement report and rocqchk -compare (checker/module_reading.ml)
    read module implementations with the same walk, through [resolve]: what
    the expression that implements a module reaches, a module that is not a
    functor or the body of the functor an application applies, with the
    substitution of that application. [resolve] reads each path with a walk
    of its own, and a stop there is its answer, [Stop], not an error: the
    closure then names the sealed parameter, and the report goes on. *)

open Names
open Declarations
open Mod_declarations

(* The text of a copied type ([Functor_body]'s [copy]), indexed once
   ([index_copied]), so that [Module_reading.copied_field] looks each label
   up; and that text with the substitution under which an application reads
   it ([copy_verdict]). *)
type copied = { bodiless : Constr.types Id.Map.t; below : copied Id.Map.t }

type copy = { text : copied; text_subst : Mod_subst.substitution }

(* Where the walk took an entry, which says what it may stand for
   (mod_impl.mli states the rule at [Functor_body]'s [copy]):
   - [Implementation]: an implementation the walk read, a library's
     structure, a module's implementation or a functor's body read through
     an application, or the environment's entry where no seal is above it;
   - [Declared]: a declared module's own type, the only entry it has, which
     Print Assumptions reads too: the type of a module or a functor declared
     with no implementation, that functor's result type read as its
     application's implementation, and a functor parameter's type;
   - [Text]: the kernel's own text of a type where the walk read no
     implementation, the environment's entry below a seal or below a
     functor parameter: a link it holds is one the kernel made for that
     very path ([linked]);
   - [Hidden]: what the walk found for an application that is a copy and
     every entry below it, and an unchecked manifest of a declared module's
     own type read in the copy decision: the kernel typed the module against
     a text this entry is not, so no link it holds is the kernel's.
   The first two are trusted, as a link the kernel records is. A [Text]
   entry stands for no implementation: the walk reads it as its declared
   type alone ([applied]), and [implementation_read] and [implementation]
   answer none for it. A [Hidden] entry confirms no link ([copy_verdict],
   [leads]) and stands for no implementation of the modules below
   it, but the walk reads it to add what it reaches. *)
type origin = Implementation | Declared | Text | Hidden

let trusted = function
  | Implementation | Declared -> true
  | Text | Hidden -> false

(* Whether an entry of this origin decides its module where it stands: the
   text below a copy or an unchecked manifest, whose links and expressions
   confirm nothing (mod_impl.mli states the rule at [Functor_body]'s
   [copy]). *)
let stands_alone = function
  | Hidden -> true
  | Implementation | Declared | Text -> false

(* The origin of an entry of origin [origin] found below one of origin
   [above]: an untrusted origin is never cleared below, and [Hidden] is
   never made [Text] below. *)
let beneath above origin = match above, origin with
  | Hidden, _ | Text, Hidden -> Hidden
  | Text, (Implementation | Declared | Text) -> Text
  | (Implementation | Declared), _ -> origin

let rec functor_result = function
  | NoFunctor struc -> struc
  | MoreFunctor (_, _, sign) -> functor_result sign

(* What an entry is, read by its constructor: the one place of the
   statement report's readers that reads [mod_expr] (mod_impl.mli says
   which readers stay outside). A sealed structure's body ([sealed]) is
   given out only by [sealed_body], which reads it by the entry's
   origin. *)
type sealed = structure_body

type entry =
  | Expr of module_expression
  | Plain of structure_body
  | Ascribed of sealed
  | Declared_module

let read_entry mb = match mod_expr mb with
  | Algebraic fe -> Expr fe
  | FullStruct -> Plain (functor_result (mod_type mb))
  | Struct (_, body) -> Ascribed body
  | Abstract -> Declared_module

(* A [Text] entry is the sealing type's text, whose body the kernel never
   compared with the implementation; every other origin's body is read,
   a [Hidden] one only to add what it reaches. *)
let sealed_body origin body = match origin with
  | Text -> None
  | Implementation | Declared | Hidden -> Some body

(* The module path the expression of [mb] reads its module from, where it
   is no kernel link of [p]: an alias's target, as in [Module C : MT := R.K],
   or an application's last argument, as in [Module C2 := IdK R.K]. *)
let expression_source p mb =
  if Mod_subst.mp_is_alias (mod_delta mb) p then None
  else match read_entry mb with
    | Expr (MENoFunctor (MEident q)) -> Some q
    | Expr (MENoFunctor (MEapply (_, q))) -> Some q
    | Expr (MENoFunctor (MEwith _) | MEMoreFunctor _) | Ascribed _ | Plain _ | Declared_module -> None

(* The origin of an entry of the structure that the module [mb], of origin
   [origin], declares, where [mb] is no expression: a declared module's
   entries are its own type's ([Declared]); a structure's keep [origin].
   [Module_reading] gives a module's entries their origin by this rule
   too. *)
let entry_origin origin mb = match read_entry mb with
  | Declared_module -> beneath origin Declared
  | Ascribed _ | Plain _ | Expr _ -> origin

(* What the expression that implements a module reaches ([resolve];
   mod_impl.mli states each answer). Each answer carries the origin of what
   the walk reached there, and a [Module] answer whether the kernel links
   each alias and identity application the walk followed to it, so that a
   reader takes them from the answer and decides them by no rule of its
   own. *)
type resolution =
  | Module of { path : ModPath.t; origin : origin; linked : bool }
  | Functor_body of {
      structure : structure_body;
      subst : Mod_subst.substitution;
      (* where the functor this body reaches is a copy of a sealed module's
         type, that type's text with its substitution: see [copy_verdict] *)
      copy : copy option;
      origin : origin;
    }
  | No_body

(* The origin of a module below the module that [r] answers for, whose
   fields [r] gives: the origin [r] carries, and, where the walk reads no
   body, the environment's text. *)
let answer_origin = function
  | Module { origin; _ } | Functor_body { origin; _ } -> origin
  | No_body -> Text

(* Where a structure is read. It was declared at the path [raw]; [subst] maps
   the module paths it mentions to the ones they denote where it is read: for
   a functor's body read through an application, the functor's path to the
   application's and each parameter to its argument, and for a module that
   is not a functor read as the implementation of an application that
   reaches it, such as the argument of an identity functor, that module's
   path to the application's. [declared] is [subst] without the latter
   renamings: it maps [raw] to the path at which the structure is declared,
   as denoted where it is read. [sealed] is [declared] that also keeps each
   module that is not a functor and is a sealed owner ([seals]), where the
   walk reaches the structure by following that module's own expression, an
   alias or an application: for a structure read as the implementation of
   [Na : U := Ou] or of [Na : U := Id Ou], also where an application
   reaches [Na], as [Id Na] does, [Ou]'s path is mapped to [Na]'s, so the
   path it maps [raw] to passes through the sealed owner [Na] whose type
   the terms were typed against ([copy_verdict] walks that path). A functor
   is never a sealed owner and keeps no such entry: the walk decides on the
   chain of functors it follows ([applied]).
   The two stay apart because only that decision reads [sealed]: [declared]
   names the module at which an implementation declares the structure, as
   the answers of [reached] and the lists of [inside] need, and [Na.Sub]
   is declared by no implementation, [Ou.Sub] is. [owned] says that the
   structure is read as a sealed owner's implementation or below one: a
   module ascribed a type, [Na : U. ... End Na], read on its own path or
   as what an application reaches with no argument left, as [Id Na] does,
   or the structure that a sealed owner implemented by an expression
   reaches ([seal]). Where the walk follows an alias or an application out
   of a module of such a structure, [Module Sub := Ou.Sub],
   [Module Sub := Id Ou.Sub], the alias that [Include Ou] makes, or
   [Module Sub := Hid] with a sibling [Hid], also where an application
   reaches that module, as [IdS Na.Sub] does, it keeps that module on the
   path as it keeps a sealed owner ([read_module], [applied]): [Sub] is
   held only by [U], whatever the implementation gives for it.
   [depth] counts the applications it is read inside of, and [frame] holds
   the stored module of each of those applications, as its entry was read,
   the innermost first, so that it has [depth] entries; the walk never reads
   it, and only [node] gives it out. [inside] lists,
   for a structure read inside an application, the modules whose
   implementation its terms were typed inside, each with the modules below
   it, as denoted where it is
   read: the application, which stands for the functor's body or for the
   module the application reaches, the outermost module below the root
   that encloses the declaration of that functor or module
   ([outermost_enclosing]), and those of the structure that declares it,
   read where it is, since its terms were typed inside those too; outside
   every application it is empty. [params] lists, for a structure read
   inside an application, the argument bound to each non-functor parameter
   where it is read; outside every application it is empty. [origin] says
   where the walk took the structure, and so what it may stand for: it is
   passed down as [sealed] and [owned] are, and never cleared below [Text]
   ([beneath]). *)
type context = {
  raw : ModPath.t;
  subst : Mod_subst.substitution;
  declared : Mod_subst.substitution;
  sealed : Mod_subst.substitution;
  owned : bool;
  depth : int;
  frame : module_body list;
  inside : ModPath.t list;
  params : ModPath.t list;
  origin : origin;
}

let root_context origin mp =
  { raw = mp; subst = Mod_subst.empty_subst; declared = Mod_subst.empty_subst;
    sealed = Mod_subst.empty_subst; owned = false; depth = 0; frame = []; inside = [];
    params = []; origin }

(* The origin of the entry at a path's root: a functor parameter has its
   type alone; a library is an implementation. *)
let root_origin = function
  | MPbound _ -> Declared
  | MPfile _ | MPdot _ -> Implementation

(* What one module's implementation declares, read by label: the modules
   under it, which the walk goes through, and whether each constant has a
   body, which is the answer it is after. [struc] is that structure, in the
   order it declares its fields, and [ctx] where it is read. [implemented] is
   false only for [no_fields] and for [unread]'s record, which stand for a
   module whose fields the walk reads from no implementation: a functor,
   whose fields it reads through its applications, and a module no
   implementation leads to, such as a declared one. For an application of
   a functor that has no body ([applied]), [types] then holds the result
   types that the -o summary lists: that of each functor the walk followed
   to the functor applied, and that of the module applied where the walk
   finds it declared with no body, the innermost first. [struc] holds the
   result type of the module applied, as the walk, the type of a declared
   module the walk finds ([declared_at]) or else the environment declares
   it: a functor's,
   or the own type of a module that is no functor where the walk finds it
   declared with no body; it is empty where the walk does not find that
   module and neither of the others declares it as a functor. [ctx] holds the
   context in which it is read as the application's
   ([application_context]). That context is the root context of no module,
   at depth 0, where the arguments do not fit that functor, where the
   module applied is not a functor, and where none of these declares a
   functor with no body at the path applied; [implementation] reads depth
   0 as no answer. *)
type fields = {
  modules : module_body Id.Map.t;
  constants : bool Id.Map.t;
  struc : structure_body;
  ctx : context;
  implemented : bool;
  types : structure_body list;
}

let no_fields = {
  modules = Id.Map.empty;
  constants = Id.Map.empty;
  struc = [];
  ctx = root_context Text ModPath.dummy;
  implemented = false;
  types = [];
}

(* [map] with [lab] bound to [x], unless it holds [lab] already: a
   structure that repeats a label, which only a crafted library holds, is
   read at its first field of that label, as Print Assumptions reads it
   (vernac/assumptions.ml searches the structure from its start). *)
let add_first lab x map = if Id.Map.mem lab map then map else Id.Map.add lab x map

(* The fields of [struc], read where [ctx] says, which came from where
   [origin] says. *)
let fields_of_structure ~origin ctx struc =
  let add fields (lab, field) = match field with
    | SFBconst cb ->
      { fields with
        constants = add_first lab (Declareops.constant_has_body cb) fields.constants }
    | SFBmodule msb -> { fields with modules = add_first lab msb fields.modules }
    | SFBmind _ | SFBrules _ | SFBmodtype _ -> fields
  in
  List.fold_left add { no_fields with struc; ctx = { ctx with origin }; implemented = true } struc

(* The module [lab] of a structure, and the context it is read in. *)
let member fields lab =
  Option.map (fun mb -> mb, { fields.ctx with raw = MPdot (fields.ctx.raw, lab) })
    (Id.Map.find_opt lab fields.modules)

let lookup_module env mp =
  match Environ.lookup_module mp env with
  | mb -> Some mb
  | exception Not_found -> None

(* The functor at the head of an application, and its arguments in the order
   the functor's parameters take them. *)
let rec unapply args = function
  | MEident f -> Some (f, args)
  | MEapply (me, arg) -> unapply (arg :: args) me
  | MEwith _ -> None

(* [subst] with the parameter [mbid] bound to the argument [arg]. *)
let bind_param subst mbid arg =
  Mod_subst.add_mbid mbid arg (Mod_subst.empty_delta_resolver arg) subst

(* [subst] extended with each parameter of the functor type [sign] bound to
   the argument at its place, if [args] are exactly as many. *)
let rec bind subst sign args = match sign, args with
  | NoFunctor _, [] -> Some subst
  | MoreFunctor (mbid, _, sign), arg :: args -> bind (bind_param subst mbid arg) sign args
  | NoFunctor _, _ :: _ | MoreFunctor _, [] -> None

(* [subst] with the path [ctx.raw] mapped to the application [app]: the
   functor's path for its body or its declared result type, or the path of
   a module an application reaches with no argument left. *)
let application_path app ctx subst =
  Mod_subst.add_mp ctx.raw app (Mod_subst.empty_delta_resolver app) subst

(* The substitution under which [app] reads what the functor of type [sign]
   declared where [ctx] says gives: [ctx]'s with each parameter of [sign]
   bound to the argument at its place ([bind]) and the functor's path mapped
   to [app] ([application_path]). [None] where [args] do not fit [sign]. *)
let bind_application app ctx sign args =
  Option.map (application_path app ctx) (bind ctx.subst sign args)

(* For [Module G (X : S) := E], whose type is the functor type [sign] and
   whose expression is [E] under one [MEMoreFunctor] for each parameter:
   [subst] with each parameter bound to the argument at its place, [E], and
   the arguments left for it, as [fields_of_expression] in
   vernac/assumptions.ml reads it. The parameters are the type's: the
   expression names them but does not hold them. *)
let rec bind_expression subst sign fe args = match sign, fe, args with
  | _, MENoFunctor me, args -> Some (subst, me, args)
  | MoreFunctor (mbid, _, sign), MEMoreFunctor fe, arg :: args ->
    bind_expression (bind_param subst mbid arg) sign fe args
  | (NoFunctor _ | MoreFunctor _), MEMoreFunctor _, _ -> None

(* One walk of the module implementations of an environment. Each module
   path is read once in a walk: the summary asks about every constant it
   would print and about every module on the way to one, and an alias chain
   asks for the same structure again at each of its links. A path no
   implementation leads to is kept as the empty record, which answers for
   every label as a structure without that label does. [steps] counts the
   steps the walk has taken ([max_steps] below says what a step is).
   [reached] holds, for a module that an application reaches with no
   argument left, such as [Hid] in [R := Mk Z] with [Mk (X : FT) := Hid],
   the fields the walk read there as that application's implementation,
   sealed as [read_module] seals that module's expression ([applied]):
   the implementation of that module that the walk read. [read] does not
   hold them, since their context maps the structure's path to the
   application's, and a later read of the module, which takes the fields
   [read] holds for it, reads it under its own path. [copy_verdict] reads
   [reached] where [read] holds no entry ([implementation_read]).

   [reading] holds the paths whose fields are being read and are not kept
   yet. A library rocqchk checks cannot make a module its own
   implementation, since [check_mexpr] needs an alias's target in the
   environment before the alias; an admitted library is not checked, and
   [Module A := A], or [A := B] with [B := A], would otherwise send the walk
   round the cycle for ever. Such a cycle is one of the stops below.

   The walk has two users. The -o summary ([defines_constant],
   [application_axioms] and [debug_counts]) keeps one walk for the
   environment it asks about, compared by identity, as the memo of Print
   Assumptions is (sync_memo in vernac/assumptions.ml), since what a path
   resolves to depends on it. [resolve] reads each path it is asked about
   with a walk of its own, which shares with the others only the fields of
   the libraries ([library_fields]) and the kept ends of the alias chains at
   the roots of libraries ([alias_ends]). *)
type walk = {
  env : Environ.env;
  (* whether the walk reads what it does not find in an implementation from
     a declared module's type: [applied] reads a functor there or in the
     environment, and [declared_link_at] a linked alias there, for
     [read_module], [applied] and [reached]. The statement report's and
     [-compare]'s walk does; in [-o]'s summary walk [applied] answers
     [unread], and refuses as an unread application refuses, and
     [declared_link_at] finds none *)
  read_declared : bool;
  (* the caller's answer for each module path ([resolve]), where the walk
     serves the statement report: the fields it reads for an application
     take the copy decision the resolution reading makes there ([body]),
     so that an entry has one origin whichever of the walk's readings gives
     it *)
  resolved : (ModPath.t -> resolution) option;
  (* whether the walk prints no debug line: one that only asks where an
     application leads ([application_reaches]), whose answer no line
     reports *)
  quiet : bool;
  (* the r-same flag of the statement the walk serves: its followers take
     an alias only where the link test lets them ([follows], [leads]), and
     its rule-4 readings ([rule_four], [sealed_in_type]) and caches
     ([for_route]) read it; [None] for the -o summary's walk and the walks
     whose answer depends on the environment alone ([node],
     [declared_context]), which follow every alias *)
  route : bool option;
  mutable read : fields ModPath.Map.t;
  mutable reached : fields ModPath.Map.t;
  mutable steps : int;
  mutable reading : ModPath.Set.t;
  mutable links : ModPath.t list;
  (* the aliases at the root of a library that [resolve]'s walk followed
     while it was [pristine], whose chain ends where it ends ([alias_ends]) *)
}

let fresh_walk ?(read_declared = false) ?(quiet = false) ?route ?resolved env =
  { env; read_declared; resolved; quiet; route; read = ModPath.Map.empty;
    reached = ModPath.Map.empty; steps = 0; reading = ModPath.Set.empty; links = [] }

let start_reading w mp = w.reading <- ModPath.Set.add mp w.reading

let keep_fields w paths fields =
  w.read <- List.fold_left (fun read mp -> ModPath.Map.add mp fields read) w.read paths;
  w.reading <- List.fold_left (fun s mp -> ModPath.Set.remove mp s) w.reading paths;
  fields

(* The map that the cache [cell] keeps for [env], compared by identity: a
   fresh one, kept in place of the last, for another environment. *)
let kept_for cell env =
  match !cell with
  | Some (env', kept) when env' == env -> kept
  | Some _ | None ->
    let kept = ref ModPath.Map.empty in
    cell := Some (env, kept);
    kept

(* The fields of the library at [mp], a path [MPfile], kept once for the
   environment they are read in ([kept_for]): a library is a
   structure, whose fields are read with no step and no stop and depend on
   the environment alone, so a walk that takes them from here answers as one
   that reads them itself. [resolve] starts a walk for each path it is asked
   about, and the statement report asks about one path for each application
   it reads: without this, each of those walks would read the fields of its
   library again, and the report's time would grow as the applications
   times the library's fields. [None] where the environment holds no
   structure at [mp]. *)
let libraries = ref None

let library_fields env mp =
  let kept = kept_for libraries env in
  match ModPath.Map.find_opt mp !kept with
  | Some fields -> Some fields
  | None ->
    let struc = match lookup_module env mp with
      | Some mb ->
        (match mod_type mb, read_entry mb with
         | NoFunctor _, Ascribed body -> sealed_body Implementation body
         | NoFunctor _, Plain struc -> Some struc
         | (NoFunctor _ | MoreFunctor _), (Ascribed _ | Plain _ | Expr _ | Declared_module) ->
           None)
      | None -> None
    in
    Option.map (fun struc ->
        let fields = fields_of_structure ~origin:Implementation (root_context Implementation mp) struc in
        kept := ModPath.Map.add mp fields !kept;
        fields)
      struc

(* The walk of a library coqc compiled has an end: a functor body names only
   parameters, the modules it declares itself and modules declared before
   the functor. One functor body can still be read inside itself, and both
   reads must be made. With HG := H G, the body of R := H HG A holds H's
   body again, bound to G and A where the outer one is bound to HG and A, and
   an axiom of G's body is named R.M.M.g. A functor K declared in the body of
   a functor G is declared at G.K in every application of G: with S1 := G A,
   S2 := G S1 and Z := S2.K B, where K's body holds Q := Y.K X, the body
   declared at G.K is read at Z, bound to B with Y standing for S1, and again
   at Z.Q, bound to B with Y standing for A. The functors followed to the one
   whose body is read can meet one functor twice as well: with
   Apply (X : FSIG) (Y : SIG) := X Y and AF := Apply F, the walk reads
   R := Apply AF Q through Apply, AF and Apply again, bound to F and Q, and
   then reads F's body.

   An admitted library is not checked, and can make the walk go on for ever:
   a functor's body can apply that functor again, to the same arguments or to
   a module of the application, a path that grows at each level, and the
   functors followed to a body can lead to one whose path grows at each
   step. Two bounds end it, and each is a stop ([refuse]):
   - [max_depth]: an application read inside 64 applications, since an
     application read in the body of another is read one level deeper;
   - [max_steps]: the steps of one walk, 100000. Each
     functor [applied] resolves, at the head of an application and at each
     alias, partial application or functor an expression defines that it
     follows from there, costs one step, and one more for each name in its
     path after the library or functor parameter it starts from ([step_cost]):
     Lib.F costs two steps, Lib.M.F three, since the walk reads each module
     on that path to reach it. A step that would go past the bound is not
     taken.
   Each level of nesting on one path is an application a library writes or a
   partial application it declares, so an honest library reaches [max_depth]
   only with 64 of them nested on one path, and [max_steps] only when the
   applications one walk reads, those of the functor bodies they apply
   included, cost more than 100000 steps. At a bound the walk has not read
   the body that declares the application's axioms, and the application's
   type need not name them. *)
let max_depth = 64
let max_steps = 100_000

(* Every stop of the walk, where it has not read an implementation it needs,
   raises [Stop]: [at] names where the walk stopped, [why] says why, and
   [steps] is the steps it had taken. Besides the two bounds above, each
   stop is a shape that coqc does not write, which only a crafted .vo holds:
   an alias whose target the walk is already reading, or, in the type of a
   declared module, has already followed ([alias_target]); a module whose
   implementation it needs while it reads it; for [resolve], a module that
   an application reaches with no argument left while the walk reads it;
   an application whose arguments do not fit the parameters of its
   functor, or those the expression that defines its functor binds; an
   application whose functor is a 'with' constraint; and a module that is
   not a functor but is implemented by a functor or a 'with' constraint.
   The tests misc/rocqchk_walk_stop_summary.sh and
   misc/rocqchk_functor_loop_summary.sh forge one library for each but the
   third, which misc/statement_report_functor.sh forges (rows S10 and
   S11), as it does the alias of a declared module's type (row S13). *)
exception Stop of { at : Pp.t; why : Pp.t; steps : int }

let refuse w at why = raise (Stop { at; why; steps = w.steps })

(* The -o summary is never printed where its walk stopped: a summary that
   could leave out an axiom of the implementation not read ends with this
   error. *)
let refuse_summary f =
  try f ()
  with Stop { at; why; _ } ->
    CErrors.user_err
      Pp.(str "The Axioms summary could not be completed: the walk of the \
               module implementations stopped at " ++ at ++ str ", " ++ why
          ++ str ".")

(* An application, with its functor's whole path and the first 8 arguments:
   a crafted G := G A gives each step one argument more. *)
let pr_application mp f args =
  let rec first n = function
    | [] -> Pp.mt ()
    | arg :: args when n > 0 -> Pp.(str " " ++ ModPath.print arg ++ first (n - 1) args)
    | rest -> Pp.(str " ... (" ++ int (List.length rest) ++ str " more)")
  in
  Pp.(str "the application " ++ ModPath.print mp ++ str " := " ++ ModPath.print f ++ first 8 args)

let step_cost f =
  let rec labels = function
    | MPfile _ | MPbound _ -> 0
    | MPdot (mp, _) -> 1 + labels mp
  in
  1 + labels f

(* The [copied] index of the structure [struc] of a copied type's text. *)
let rec index_copied struc =
  let add c (lab, field) = match field with
    | SFBconst cb when not (Declareops.constant_has_body cb) ->
      { c with bodiless = Id.Map.add lab cb.const_type c.bodiless }
    | SFBmodule mb ->
      (match mod_type mb with
       | NoFunctor text -> { c with below = Id.Map.add lab (index_copied text) c.below }
       | MoreFunctor _ -> c)
    | SFBconst _ | SFBmind _ | SFBrules _ | SFBmodtype _ -> c
  in
  List.fold_left add { bodiless = Id.Map.empty; below = Id.Map.empty } struc

(* What a walk reads an application for: the -o summary for the fields of
   the module the application implements, [resolve] for what the
   application reaches, with its caller's answer for each module path,
   which [copy_verdict] asks of the applications on the path of a functor
   the walk reaches and of the targets of the aliases and identity
   applications there. *)
type _ reading =
  | Fields : fields reading
  | Resolution : (ModPath.t -> resolution) -> resolution reading

(* With [-d statement-report-walk], the resolution walk prints a line for
   each module path it resolves and, below, one for each application whose
   functor body it reads ([body]): whether that functor, or the first
   functor on the chain the walk followed to it that is a copy, is a copy of
   a sealed module's type, and why. Each line is printed whole, with its tag
   once, as [Module_reading.resolution] prints its own: the flag alone is
   used. *)
let walk_debug_flag, _ = CDebug.create_full ~name:"statement-report-walk" ()

(* With the flag, the line "[statement-report-walk] <kind> <path>: <why ()>",
   printed whole; [why] is called only with the flag. *)
let debug_line kind mp why =
  if CDebug.get_flag walk_debug_flag then
    Feedback.msg_debug
      (Pp.str ("[statement-report-walk] " ^ kind ^ " " ^ ModPath.to_string mp ^ ": " ^ why ()))

(* The readers whose origins the self-check compares, two of a module's
   body and two of a module's entry: a reader of one compares with the
   other reader of the same. *)
type reader = Resolution_reading | Fields_reading | Lookup_reading | Walk_reading

let reader_name = function
  | Resolution_reading -> "the resolution reading"
  | Fields_reading -> "the fields reading"
  | Lookup_reading -> "the statement report's lookup"
  | Walk_reading -> "the walk's lookup"

let origin_name = function
  | Implementation -> "implementation"
  | Declared -> "declared"
  | Text -> "text"
  | Hidden -> "hidden"

exception Self_check of string

module Checked = Map.Make (struct
    type t = bool option * bool * ModPath.t
    let compare (r, b, p) (r', b', p') =
      let c = Option.compare Bool.compare r r' in
      if c <> 0 then c
      else let c = Bool.compare b b' in if c <> 0 then c else ModPath.compare p p'
  end)

(* What the self-check has seen, created only where the test sets
   COQ_TEST_SUITE_STATEMENT_REPORT_SELFCHECK=1, as the other
   COQ_TEST_SUITE_STATEMENT_REPORT_* seams are: for each module, per route
   and for its body or its entry, the origin each reader gave first, and the
   modules whose origin two readers gave. *)
let self_checked =
  match Sys.getenv_opt "COQ_TEST_SUITE_STATEMENT_REPORT_SELFCHECK" with
  | Some "1" -> Some (ref Checked.empty, ref ModPath.Set.empty)
  | None | Some _ -> None

(* The origin [origin] that [reader] gives the module at [mp], read on
   [route]: compared with the other reader's for the same module, route and
   part, raising [Self_check] where they differ. Nothing is compared with
   [-d statement-report-walk], whose follow-ups read modules on another
   route ([Module_reading]'s [resolve_outermost]). *)
let check_origin ~route mp reader origin =
  match self_checked with
  | None -> ()
  | Some _ when CDebug.get_flag walk_debug_flag -> ()
  | Some (given, compared) ->
    let body = match reader with
      | Resolution_reading | Fields_reading -> true
      | Lookup_reading | Walk_reading -> false
    in
    let key = route, body, mp in
    let seen = Option.default [] (Checked.find_opt key !given) in
    List.iter (fun (r, o) ->
        if r != reader then
          if o == origin then compared := ModPath.Set.add mp !compared
          else
            raise (Self_check (Printf.sprintf "%s is %s to %s and %s to %s"
                                 (ModPath.to_string mp) (origin_name o) (reader_name r)
                                 (origin_name origin) (reader_name reader))))
      seen;
    if not (List.exists (fun (r, _) -> r == reader) seen) then
      given := Checked.add key ((reader, origin) :: seen) !given

let self_check_count () =
  Option.map (fun (_, compared) -> ModPath.Set.cardinal !compared) self_checked

(* Where [copy_verdict] reads the entry of a module on the path of the
   functor the walk resolves, which it walks once, from the path's root
   down (mod_impl.mli states the rule at [Functor_body]'s [copy]):
   - [Env]: the environment's entry, where no seal is above the module;
   - [Body m]: the entry in the implementation of [m] that the walk read:
     the body of the functor that [m], an application that is not
     ascribed, applies, or the implementation of a module whose type hides
     the module below it;
   - [Type (m, what)]: the entry that a type's text declares, below [m],
     which [what] says is held only by a type. *)
type scope = Env | Body of ModPath.t | Type of ModPath.t * (unit -> string)

(* What the entry of a module makes of a functor declared directly in it:
   [Owner], a sealed owner read in the environment or in an implementation,
   a module ascribed a type ([Struct]), an ascribed application, or an
   alias or identity application of one or a sealed owner itself ([seals]),
   so that such a functor is not a copy, though the owner's type is the
   text the modules below it are read in; [Typed], an entry held only by a
   type, a declared module, an application of a copy or of a functor whose
   body the walk does not read, a link to one of these, or any module read
   in a type's text, so that such a functor is a copy; [Open], a module
   with no type of its own (a structure, an application that is not
   ascribed, an alias that the kernel links to its target, or a link to
   one of these), below which the functor is read where the module's own
   entry is, or in the body the walk read. *)
type holder = Open | Owner | Typed

(* A module on that path: its [entry], the [scope] the walk read it in, the
   context [ctx] of the structure that declares it, whose [raw] is the path
   the entry is declared at and whose [origin] is that of what the walk
   found for the module, its [holder], the scope [below] it, in which the
   modules it declares are read, the implementation of it that the walk
   read ([impl], where one is known and its origin is trusted) and, for the
   reason, what it is ([what]). An application of a copy has the origin
   [Text], and so has every module below it ([entry_below] in
   [copy_verdict]): what the walk found for that application confirms no
   link and stands for no implementation there. One record has another
   [scope]: an alias or identity
   application whose target is a sealed owner that the walk read in the
   environment or in an implementation, which takes that target's [scope]
   ([link] in [copy_verdict]), so that a functor declared directly in the
   target is decided as it is at the target itself; its [impl] is still the
   implementation read at the link's own path and scope. An entry is the
   one the environment, a type's text, [w.read] or [w.reached] holds, not
   substituted: the walk reads its constructor, its ascription, its labels
   and, in its type, which constants have a body; a path it names, the
   target of a link, the walk maps through [ctx]. *)
type on_path = {
  path : ModPath.t;
  entry : module_body;
  scope : scope;
  ctx : context;
  holder : holder;
  below : scope;
  impl : fields option Lazy.t;
  what : unit -> string;
}

(* The module [lab] that the type of [mb] declares, if it does. *)
let declared_in_type mb lab =
  match mod_type mb with
  | NoFunctor struc ->
    List.find_map (fun (l, field) -> match field with
        | SFBmodule mb when Id.equal l lab -> Some mb
        | SFBmodule _ | SFBconst _ | SFBmind _ | SFBrules _ | SFBmodtype _ -> None)
      struc
  | MoreFunctor _ -> None

(* The implementation of the module at [mp] that the walk read, whose entry
   [mb] is declared where [ctx] says and what the walk found for it came
   from where [origin] says: the fields the walk kept for [mp]; or else,
   where the entry comes from the environment or an implementation ([own])
   and is a structure, that structure; or else the fields an application
   read at [mp], reaching that module with no argument left ([reached]).
   [None] where the walk read none of these, and where [origin] or the
   origin of those fields is untrusted: they stand for no implementation. *)
let implementation_read w ~origin mp own ctx mb =
  let kept = function
    | Some fields when fields.implemented && trusted fields.ctx.origin -> Some fields
    | Some _ | None -> None
  in
  if not (trusted origin) then None
  else
    match kept (ModPath.Map.find_opt mp w.read) with
    | Some _ as found -> found
    | None ->
      let structure = match own, mod_type mb, read_entry mb with
        | true, NoFunctor _, Ascribed body -> sealed_body origin body
        | true, NoFunctor _, Plain struc -> Some struc
        | _, (NoFunctor _ | MoreFunctor _), (Ascribed _ | Plain _ | Expr _ | Declared_module) ->
          None
      in
      match structure with
      | Some struc -> Some (fields_of_structure ~origin ctx struc)
      | None -> kept (ModPath.Map.find_opt mp w.reached)

(* Whether the kernel links the module [mb], declared at [raw], to what its
   expression reaches. A module that is not a functor is linked when its
   resolver makes [raw] another name for its target, as the kernel itself
   tests before it strengthens one ([Mod_subst.mp_is_alias] in
   kernel/modops.ml): an alias with no type, and the alias that
   strengthening makes of a module a type declares ([strengthen_module_body]
   in kernel/mod_declarations.ml), such as [Oi.Sub] for [Oi := Id O] where
   the parameter's type declares [Sub : US], which keeps that declaration's
   type. A module ascribed a type gets the resolver of that type alone
   ([finalize_module_alg] in kernel/mod_typing.ml), with no link. The kernel
   derives no such equivalence for a functor (kernel/modops.ml says why),
   but it records the expression of one implemented by an alias as its
   implementation, with a type or without one ([finalize_module_alg] sets it
   with [set_implementation]), and Print Assumptions follows it: a functor
   is linked where an alias names it, [Module G := Fs] or
   [Module G : FUN := Fs], in an implementation or in a type's text
   ([functor_link]). *)
let functor_link mb = match mod_type mb, read_entry mb with
  | MoreFunctor _, Expr (MENoFunctor (MEident target)) -> Some target
  | (NoFunctor _ | MoreFunctor _), (Expr _ | Ascribed _ | Plain _ | Declared_module) -> None

let linked raw mb = match mod_type mb with
  | NoFunctor _ -> Mod_subst.mp_is_alias (mod_delta mb) raw
  | MoreFunctor _ -> Option.has_some (functor_link mb)

(* Whether the entry [mb] of the module at [p] is an alias that is not a
   functor and that the kernel links to its target ([linked]), such as
   [Sub := Q2.Sub0] in a declared module's type ([declared_link_at]). *)
let kernel_alias p mb = match mod_type mb, read_entry mb with
  | NoFunctor _, Expr (MENoFunctor (MEident _)) -> linked p mb
  | (NoFunctor _ | MoreFunctor _), (Expr _ | Ascribed _ | Plain _ | Declared_module) -> false

let linked_alias ctx mb = kernel_alias ctx.raw mb

(* The manifest that the entry [mb] of the module at [p], of origin
   [origin], is, where it is one of a declared module's own type that the
   kernel does not check against an implementation of that type: a typed
   module manifest [K : KT := Y] ([`Alias Y]), which gets [KT]'s resolver
   alone, an application, typed or not, whose type no module path
   strengthens ([`Application]), a functor alias, typed or not,
   [Gf : FUN := A] or [Gf := A] ([`Functor A]), whose application
   kernel/subtyping.ml types against [FUN] alone, and a structure ascribed
   a type with a body of its own, [Module E : ET. ... End E.] ([`Sealed]),
   whose body kernel/subtyping.ml never compares with an implementation's
   (coqc accepts another body there). The first two are tested unlinked at
   the path the type declares them at; an untyped alias and an untyped
   identity application are linked there, and the kernel checks each field.
   A sealing type's text and an implementation are not a declared module's
   own type, so their manifests are never this (mod_impl.mli states the
   rule). *)
let unchecked_manifest origin p mb = match origin, mod_type mb, read_entry mb with
  | Declared, NoFunctor _, Expr (MENoFunctor (MEident target))
    when Option.has_some (mod_type_alg mb) && not (linked p mb) ->
    Some (`Alias target)
  | Declared, NoFunctor _, Expr (MENoFunctor (MEapply _ as me)) when not (linked p mb) ->
    Some (`Application me)
  | Declared, MoreFunctor _, Expr (MENoFunctor (MEident target)) -> Some (`Functor target)
  | Declared, NoFunctor _, Ascribed _ -> Some `Sealed
  | (Implementation | Declared | Text | Hidden), (NoFunctor _ | MoreFunctor _),
    (Expr _ | Ascribed _ | Plain _ | Declared_module) -> None

let manifest_target origin p mb = match unchecked_manifest origin p mb with
  | Some (`Alias target) -> Some target
  | Some (`Application _ | `Functor _ | `Sealed) | None -> None

(* The body of a structure ascribed a type with a body of its own that a
   declared module's own type writes and the kernel does not compare with
   an implementation's ([unchecked_manifest]'s [`Sealed]): its type's
   fields are the parameters rule 4 names, and its body is what it reaches. *)
let manifest_sealed_body origin p mb = match unchecked_manifest origin p mb, read_entry mb with
  | Some `Sealed, Ascribed body -> sealed_body origin body
  | Some (`Alias _ | `Application _ | `Functor _ | `Sealed), _ | None, _ -> None

(* Whether a reading whose statement's r-same flag is [route] reads the
   structure that the entry [mb] at [p] ascribes a type with a body of its
   own in that type: where [route] holds and it is one that a declared
   module's own type writes and the kernel does not check
   ([manifest_sealed_body]), rule 4 names its type's parameters. *)
let sealed_in_type ~route origin p mb =
  route && Option.has_some (manifest_sealed_body origin p mb)

let read_sealed ~route origin p mb sealed =
  if sealed_in_type ~route origin p mb then None else sealed_body origin sealed

let manifest_application origin p mb = match unchecked_manifest origin p mb with
  | Some (`Application me) -> Some me
  | Some (`Alias _ | `Functor _ | `Sealed) | None -> None

(* The link test (mod_impl.mli states it): whether the alias that the
   entry [mb] of the module at [p], of origin [origin], writes leads to its
   target, for a reading whose statement's r-same flag is [route]. An entry
   of trusted origin is the module's own and leads there, unless it is a
   manifest of a declared module's own type that the kernel does not check
   ([manifest_target]), which binds no implementation and leads only where
   r-same keeps the base's reading ([route] false); an alias of the
   kernel's own text of a type leads there only where the kernel links it
   ([linked]); one found below a copy leads nowhere, since the resolver it
   carries is the copied functor's, not the application's. *)
let leads ~route origin p mb = match origin with
  | Hidden -> false
  | Text -> linked p mb
  | Implementation | Declared ->
    linked p mb || not route || Option.is_empty (manifest_target origin p mb)

(* Whether the walk [w] follows the alias that [mb], read at [at] and
   declared where [ctx] says, writes: where it serves a statement, only
   where the link test lets it ([leads]), except below a copy, whose hidden
   body the walk reads to add what it reaches (the readers that decide a
   module do not follow it: [stands_alone]). The link of the kernel's own
   text is tested at [at], the path the environment strengthened that text
   at; a manifest of a declared module's own type at the path the type
   declares it at, as [unchecked_manifest] tests it. *)
let follows w ~at ctx mb = match w.route, ctx.origin with
  | None, _ | Some _, Hidden -> true
  | Some route, Text -> leads ~route Text at mb
  | Some route, ((Implementation | Declared) as origin) -> leads ~route origin ctx.raw mb

(* The origin of the environment's entry at [mp], which the environment
   takes from the type of each module above it: [Text] below a module whose
   implementation a type hides, a structure ascribed a type, or an alias or
   an application whose expression the kernel does not link (its type is
   the ascription or the functor's result type), and below a functor
   parameter, whose type is the text the argument was checked against, a
   seal from the application's side; below a module the kernel links to
   another, as below that other one, since the kernel took its entries from
   there; [Declared] below a module declared with no implementation, whose
   type is all it has, aliases that type writes included, as Print
   Assumptions follows them; else, below a library, [Implementation], also
   below an application with no type of its own of a functor that no
   result type seals ([Module F (X : T). ... End F.], an [Implementation]
   entry): the kernel types that application by the functor's body, so
   the environment holds the body there, sealed submodules' bodies
   included. A link back to a module already followed, which only a
   crafted library holds, is [Text]. *)
let environment_origin env mp =
  let rec below seen = function
    | MPfile _ -> Implementation
    | MPbound _ -> Text
    | MPdot (enclosing, _) as p ->
      match below seen enclosing with
      | (Declared | Text | Hidden) as origin -> origin
      | Implementation ->
        match lookup_module env p with
        | None -> Text
        | Some mb ->
          match read_entry mb with
          | Declared_module -> Declared
          | Plain _ -> Implementation
          | Expr _ when linked p mb ->
            let target = Mod_subst.mp_of_delta (mod_delta mb) p in
            if ModPath.Set.mem target seen then Text
            else below (ModPath.Set.add target seen) target
          | Expr (MENoFunctor (MEapply _ as me))
            when Option.is_empty (mod_type_alg mb) && typed_by_its_body seen me ->
            Implementation
          | Ascribed _ | Expr _ -> Text
  and typed_by_its_body seen me = match unapply [] me with
    | Some ((MPdot (encl, _) as f), _) ->
      (match below seen encl, lookup_module env f with
       | Implementation, Some fmb ->
         (match mod_type fmb, read_entry fmb with
          | MoreFunctor _, Plain _ -> true
          | (MoreFunctor _ | NoFunctor _), (Plain _ | Ascribed _ | Expr _ | Declared_module) -> false)
       | (Implementation | Declared | Text | Hidden), _ -> false)
    | Some ((MPfile _ | MPbound _), _) | None -> false
  in
  match mp with
  | MPfile _ | MPbound _ -> root_origin mp
  | MPdot (enclosing, _) -> below (ModPath.Set.singleton mp) enclosing

(* Whether the module [mb], declared at [raw], is a sealed owner whose own
   expression the walk follows: a module that is not a functor, ascribed a
   type and implemented by an alias or an application, [Na : U := Ou] and
   [Aid : U := Id Ou], but not one whose resolver names its target
   ([linked]), as the kernel's strengthening makes. A functor is never one,
   whatever type it is ascribed: the walk decides where it is declared, as
   for any functor, and then at the functor that its expression reaches,
   for the alias [Gf : FUN := Ou.Sub.FF] and the partial application
   [Gq : FUN := F2 Z] ([copy_verdict]). This is the one test of a sealed
   owner implemented by an expression: each place the walk follows such an
   expression applies it. *)
let seals raw mb =
  Option.has_some (mod_type_alg mb) && not (linked raw mb)
  && match mod_type mb, read_entry mb with
  | NoFunctor _, Expr _ -> true
  | MoreFunctor _, _ | NoFunctor _, (Ascribed _ | Plain _ | Declared_module) -> false

(* [Functor_body]'s [copy] for the functor the walk resolves at [fr], by the
   rule mod_impl.mli states there, and the reason, which names the scope and
   the module whose entry decided it. [impl] is the functor's entry where the
   walk read its implementation, declared where [impl_ctx] says, whose
   origin is trusted: [applied] reads an entry of a type's text as its
   declared type alone. The decision walks [fr]'s path once, from its root
   down, reading each module's entry in the scope the one above it gives; a
   functor whose entry there is a type's text is a copy, unless the module
   above it is a sealed owner whose own entry the walk read in the
   environment or in an implementation (the functor is that owner's direct
   field), or unless that text links it to the functor an alias names
   ([functor_link]), [impl] is an alias of that same functor, the two
   targets read where the walk reads them, and the text's entry has a
   trusted origin, as it has nowhere at or below an application of a copy
   ([on_path]), so that the walk decides at that
   functor, the next on its chain. A functor ascribed a type and implemented
   by an alias or an application is decided so too, where it is declared;
   where it is no copy, the walk decides again at the functor its expression
   reaches ([applied]). [fr] is the path the walk reached the
   functor's declaration at, as its [sealed] context maps it: it keeps each
   sealed owner that is not a functor whose own expression the walk followed
   on the way, an alias or an application, also where an application reaches
   that module, so that module is on the path as a sealed owner.
   [resolved] is the caller's answer for each module path: the walk asks it
   of each expression on the path that it reads in the environment or in
   an implementation, of each module on the path whose entry in a type's
   text the kernel links to another module, and the same of the path to
   the target of each alias or identity application there, each target
   walked once. A copy's text comes with the substitution under which the
   application [app] reads it, bound to its arguments [args] ([copy] below).
   The decision does not take the view of the term: a sealed owner on the
   path is a seal wherever the application was written, also inside the
   owner's implementation, as [R := Sub.FF Z] in
   [Na : U. Include Ou. ... End Na], which the kernel typed against the
   alias of [Ou.Sub]. That fails closed: such an honest answer is refused,
   a limit mod_impl.mli states. *)
let copy_verdict w resolved ~app ~args ~below_copy fr impl_ctx impl =
  let name = ModPath.to_string in
  let read_in = function
    | Env -> "the environment"
    | Body m -> "the implementation of " ^ name m ^ " that the walk read"
    | Type (m, what) -> "the type of " ^ name m ^ ", " ^ what ()
  in
  (* The module [lab] below [s]: its entry, the scope it is read in, and the
     context of the structure that declares it, which for a type's text is
     that of [s]'s own entry, declared at [s]'s declared path, where the
     kernel gave that text's links. A label the environment does not hold,
     or that a type's text does not declare, is read in the implementation
     of [s] that the walk read: a seal above hides it. In a body the walk
     did not read, the module is read in the type of [s]. The text of
     [s]'s type has [s]'s origin, which is [Text] at or below an
     application of a copy; the environment below [s] keeps that [Text];
     and [s] has no implementation read where its origin is [Text]
     ([implementation_read]), so nothing below it is trusted. *)
  let entry_below s lab =
    let p = MPdot (s.path, lab) in
    let in_impl scope =
      Option.bind (Lazy.force s.impl) (fun fields ->
          Option.map (fun (mb, ctx) -> mb, scope, ctx) (member fields lab))
    in
    let in_type scope =
      Option.map (fun mb -> mb, scope, { s.ctx with raw = MPdot (s.ctx.raw, lab) })
        (declared_in_type s.entry lab)
    in
    match s.below with
    | Env ->
      (match lookup_module w.env p with
       | Some mb -> Some (mb, Env, root_context (beneath s.ctx.origin Implementation) p)
       | None -> in_impl (Body s.path))
    | Body _ as scope ->
      (match in_impl scope with
       | Some _ as found -> found
       | None -> in_type (Type (s.path, fun () -> "whose implementation the walk did not read")))
    | Type _ as scope ->
      (match in_type scope with
       | Some _ as found -> found
       | None -> in_impl (Body s.path))
  in
  let targets = ref ModPath.Map.empty in
  let rec on_path seen p (mb, scope, ctx) =
    let own = match scope with Env | Body _ -> true | Type _ -> false in
    let at origin holder below what =
      { path = p; entry = mb; scope; ctx = { ctx with origin }; holder; below; what;
        impl = lazy (implementation_read w ~origin p own ctx mb) }
    in
    let typed origin what = at origin Typed (Type (p, what)) what in
    let owner origin what = at origin Owner (Type (p, what)) what in
    (* An alias or an identity application takes the kind of its target
       [t], and its origin where that is [Text]; an ascribed one, a sealed
       owner ([ascribed]), is an owner where that target has no type of its
       own. A link to a sealed owner is read
       where the walk read that owner's own entry ([ts.scope]), so that a
       functor declared directly in it is no copy wherever the link sits:
       through [Sub] in [U] with [Module Sub := M0] and [M0 : USUB], the
       owner's [Sub.FF] is [M0]'s own [FF]. Below an open link, the
       implementation is the one the walk read at [p], or, where it read
       none, as at a declared module's [Sub := Id Q] ([followed]), [t]'s. *)
    let link ascribed t =
      let link what () = "an alias or identity application of " ^ name t ^ ", " ^ what () in
      match target seen t with
      | Error why -> typed ctx.origin (link why)
      | Ok ts ->
        let origin = beneath ts.ctx.origin ctx.origin in
        match ts.scope, ts.holder with
        | Type _, _ -> typed origin (link (fun () -> "read in " ^ read_in ts.scope))
        | (Env | Body _), Typed -> typed origin (link ts.what)
        | (Env | Body _), Owner -> { (owner origin (link ts.what)) with scope = ts.scope }
        | (Env | Body _), Open when ascribed ->
          owner origin (fun () -> "a sealed owner (an ascribed alias or identity application of "
                                  ^ name t ^ ")")
        | (Env | Body _), Open ->
          let s = at origin Open (match ts.below with Env -> Env | Body _ | Type _ -> Body p)
              (link ts.what) in
          { s with impl = lazy (match Lazy.force s.impl with
                | Some _ as read -> read
                | None -> Lazy.force ts.impl) }
    in
    (* The module that a link the kernel made takes [mb] to, where the walk
       follows it: every link the environment holds (an alias with no type,
       or the alias that strengthening makes, such as [Bg.O] for [Bg := Big]
       with [Big.O : U := Ou Z]), and a link a type's text gives where the
       walk read its target as the implementation at [p]. The link of a
       type's text is tested at the path the text declares the module at,
       where the kernel gave it, and its target is mapped as its declaring
       structure is ([declared]). The implementation at [p] is the module
       [resolved] finds there, which reads [p] from its root whatever route
       reached the owner, an alias or an identity application of it
       included: with [O : UT with Module Sub := Ou.Sub := Ou] and
       [Oa := O], [Oa.Sub] reaches [O.Sub], whose implementation is [Ou.Sub].
       The kernel compares the owner's [Sub] with the text by module type
       alone (kernel/subtyping.ml), which ties none of its functors to [X]'s,
       whether the text writes [with Module Sub := X] or [Module Sub := X],
       and the owner may implement [Sub] otherwise. The module the walk
       follows the link to decides, and the implementation it reads through
       the link is that module's. The implementation at [p] confirms the
       link only where the entry's origin is trusted: at or below an
       application of a copy, what the walk read there is no implementation
       of [p] (mod_impl.mli states the rule at [Functor_body]'s [copy]).
       Where the walk reads no implementation at [p] and the text is a
       declared module's own type, the link decides alone: the kernel
       checks an implementation of that type against it, as for
       [Module Sub := Id Q] (an untyped alias or identity application, which
       [unchecked_manifest] leaves out). *)
    let followed = match scope with
      | Body _ -> None
      | (Env | Type _) when not (linked ctx.raw mb) -> None
      | Env | Type _ ->
        let t = Mod_subst.subst_mp ctx.declared (Mod_subst.mp_of_delta (mod_delta mb) ctx.raw) in
        match scope with
        | Env -> Some t
        | Type _ | Body _ ->
          match resolved p, ctx.origin with
          | Module { path = read; _ }, (Implementation | Declared) when ModPath.equal read t -> Some t
          | No_body, Declared -> Some t
          | Module _, _ | Functor_body _, _ | No_body, (Implementation | Text | Hidden) -> None
    in
    match scope, followed with
    | _, Some t -> link false t
    | Type _, None ->
      (* an unchecked manifest of a declared module's own type binds no
         implementation: what the walk reads through it confirms no link of
         the type's text below it, so it is read as the text below a copy is;
         a module the text declares with no implementation, such as [D] in a
         sealing type [OT] that writes [Declare Module D : UD], has its own
         type's entries ([entry_origin]: [Declared]), as below one read in
         the environment or an implementation, so that a link that type
         writes and the kernel checks, [Module Sub := Id Y], decides
         ([followed]) *)
      let origin =
        if Option.has_some (unchecked_manifest ctx.origin ctx.raw mb) then Hidden
        else entry_origin ctx.origin mb
      in
      at origin Typed scope (fun () -> "read in " ^ read_in scope)
    | (Env | Body _), None ->
      match read_entry mb with
      | Plain _ -> at ctx.origin Open scope (fun () -> "a structure with no type of its own")
      | Ascribed _ ->
        let origin =
          if Option.has_some (unchecked_manifest ctx.origin ctx.raw mb) then Hidden else ctx.origin
        in
        owner origin (fun () -> "a sealed owner (a module ascribed a type)")
      | Declared_module -> typed (entry_origin ctx.origin mb) (fun () -> "a declared module")
      | Expr _ ->
        let ascribed = seals ctx.raw mb in
        match resolved p with
        | Functor_body { copy = Some _; _ } -> typed Hidden (fun () -> "an application of a copy")
        | No_body ->
          typed (beneath ctx.origin Declared)
            (fun () -> "an application of a functor whose body the walk does not read")
        | Functor_body { copy = None; _ } ->
          if ascribed then owner ctx.origin (fun () -> "a sealed owner (an ascribed application)")
          else at ctx.origin Open (Body p) (fun () -> "an application that is not ascribed")
        | Module { path = t; _ } -> link ascribed t
  (* The module at the target [t] of a link, walked once for this verdict. A
     target the walk is already on closes a cycle, which no compiled library
     holds: the link is then held only by a type. *)
  and target seen t =
    match ModPath.Map.find_opt t !targets with
    | Some found -> found
    | None when ModPath.Set.mem t seen -> Error (fun () -> "which closes a cycle of such links")
    | None ->
      let found = match walk (ModPath.Set.add t seen) t with
        | Ok s -> Ok s
        | Error missing -> Error (fun () -> "where the walk holds no entry at " ^ name missing)
      in
      targets := ModPath.Map.add t found !targets;
      found
  (* The module at [mp], walked from its root down, or the first module on
     the way that the walk holds no entry for. *)
  and walk seen mp =
    let rec split labs = function
      | (MPfile _ | MPbound _) as root -> root, labs
      | MPdot (mp, lab) -> split (lab :: labs) mp
    in
    let rec down s = function
      | [] -> Ok s
      | lab :: labs ->
        match entry_below s lab with
        | None -> Error (MPdot (s.path, lab))
        | Some found -> down (on_path seen (MPdot (s.path, lab)) found) labs
    in
    let root, labs = split [] mp in
    match lookup_module w.env root with
    | None -> Error root
    | Some mb -> down (on_path seen root (mb, Env, root_context (root_origin root) root)) labs
  in
  let functor_ () = "the functor " ^ name fr in
  (* The copied text bound to the application's arguments, with the
     functor's path mapped to the application. Where those arguments do not
     fit the text's own parameters, which only a crafted library writes, the
     copy keeps the path mapping alone and never stops: each field it leaves
     without a body stays named, and a reference through an unbound
     parameter is read as unresolved, so the closure fails closed. *)
  let copy ctx mb why =
    let subst = match bind_application app ctx (mod_type mb) args with
      | Some subst -> subst
      | None -> application_path app ctx ctx.subst
    in
    Some { text = index_copied (functor_result (mod_type mb)); text_subst = subst },
    (fun () -> "a copy: " ^ why ())
  in
  let not_a_copy why = None, (fun () -> "not a copy: " ^ why ()) in
  (* A path the walk holds no entry on fails closed, as a link's target
     does: a copy, whose text is the result type of the functor's own
     entry. *)
  let none_at missing =
    copy impl_ctx impl (fun () -> "the walk holds no entry at " ^ name missing ^ ", on the path of "
                         ^ functor_ ())
  in
  (* With [below_copy], the path is the one the application names the
     functor by ([applied]). Its entry there has the origin [Text] where the
     walk reached it through a copy's hidden body or through an unchecked
     manifest of a declared module's own type, and only there does that path
     decide; anywhere else it says nothing the declaration's own decision has
     not said. *)
  let elsewhere () = not_a_copy (fun () -> functor_ () ^ " is below no application of a copy") in
  match fr with
  | MPfile _ | MPbound _ -> not_a_copy (fun () -> functor_ () ^ " is not a submodule")
  | MPdot (encl, lab) ->
    match walk ModPath.Set.empty encl with
    | Error _ when below_copy -> elsewhere ()
    | Error missing -> none_at missing
    | Ok e ->
      match entry_below e lab with
      | None when below_copy -> elsewhere ()
      | None -> none_at fr
      | Some (_, _, ctx) when below_copy && trusted ctx.origin -> elsewhere ()
      | Some (mb, scope, ctx) ->
        let copy = copy ctx mb in
        (* The walk follows the link a type's text gives the functor only
           where the entry it reads the functor's implementation from is an
           alias of that same functor, as an implementation that writes the
           text's alias itself does; each target is mapped as the structure
           that declares its alias is. A functor alias of a declared
           module's own type binds no implementation ([unchecked_manifest]):
           [applied]'s [functor_at] reads its applications as copies.
           The kernel ties no other implementation of
           the functor to the text's alias, so a functor the owner
           implements otherwise is read in the text, whose own result type
           is the copied one. Both entries must have a trusted origin: at
           or below an application of a copy the walk read the copied
           functor's hidden implementation, not the one the kernel typed the
           application against, and it confirms no link there. *)
        let follows_text_link =
          trusted ctx.origin && trusted impl_ctx.origin
          && match functor_link mb, functor_link impl with
          | Some target, Some target' ->
            ModPath.equal (Mod_subst.subst_mp ctx.declared target)
              (Mod_subst.subst_mp impl_ctx.declared target')
          | (Some _ | None), _ -> false
        in
        match scope, e.scope, e.holder with
        | Type _, _, _ when follows_text_link ->
          not_a_copy (fun () ->
              functor_ () ^ " is read in " ^ read_in scope ^ ", whose text links it to the \
                            functor its alias names")
        | Type _, Type _, _ ->
          copy (fun () -> functor_ () ^ ", below " ^ name encl ^ ", is read in " ^ read_in scope)
        | Type _, (Env | Body _), Owner ->
          not_a_copy (fun () ->
              functor_ () ^ " is declared directly in " ^ name encl ^ ", " ^ e.what ()
              ^ ", read in " ^ read_in e.scope)
        | Type _, (Env | Body _), (Typed | Open) ->
          copy (fun () -> functor_ () ^ " is read in " ^ read_in scope)
        | (Env | Body _), _, _ ->
          not_a_copy (fun () ->
              functor_ () ^ ", below " ^ name encl ^ ", " ^ e.what () ^ ", is read in "
              ^ read_in scope)

(* The body [struc] of the functor an application [app] reaches, read in
   [ctx] ([instantiate]). For the resolution walk the answer carries the
   copied type's text where that functor is a copy of a sealed module's type
   or a functor on the chain the walk followed to it is ([verdict], from
   [copy_verdict]); the debug line names the application, the functor that
   decided and the reason. The fields a statement report's walk reads there
   ([w.resolved]) take the same decision, made by the same code, so that an
   entry below a copy has the origin [Hidden] in both readings ([Fields]
   and [Resolution]), whichever reads it first. The Fields reading does not
   ask the caller's answer for [app] itself: the walk that resolves [app]
   can read [app]'s own fields on its way, which would ask that answer
   while it is being computed. *)
let body : type a. a reading -> walk -> app:ModPath.t ->
  verdict:((ModPath.t -> resolution) -> copy option * (unit -> string)) ->
  context -> structure_body -> a =
  fun reading w ~app ~verdict ctx struc -> match reading with
    | Fields ->
      let origin = match w.resolved with
        | None -> ctx.origin
        | Some resolved ->
          let origin = if Option.has_some (fst (verdict resolved)) then Hidden else ctx.origin in
          check_origin ~route:w.route app Fields_reading origin;
          origin
      in
      fields_of_structure ~origin ctx struc
    | Resolution resolved ->
      let copy, reason = verdict resolved in
      if not w.quiet then debug_line "application" app reason;
      let origin = match copy with Some _ -> Hidden | None -> ctx.origin in
      check_origin ~route:w.route app Resolution_reading origin;
      Functor_body { structure = struc; subst = ctx.subst; copy; origin }

(* An application of a functor that has no body ([applied]): [struc] is
   the result type of the module applied, as the comment of [fields] says,
   [ctx] the context it is read in as the application's, and [types] the
   result types that the -o summary lists: those of the functors followed
   to it, and the module applied's own where the walk finds it declared
   with no body. *)
let unread : type a. a reading -> context -> structure_body -> structure_body list -> a =
  fun reading ctx struc types -> match reading with
    | Fields -> { no_fields with struc; ctx; types }
    | Resolution _ -> No_body

(* The outermost module below the root, a library or a functor parameter,
   that is the module at [mp] or encloses it, if one does: [Ms] for [Ms],
   [Ms.F] or [Ms.N.F], none for a root. *)
let rec outermost = function
  | MPdot ((MPfile _ | MPbound _), _) as mp -> Some mp
  | MPdot (mp, _) -> outermost mp
  | MPfile _ | MPbound _ -> None

(* The outermost module below the root that encloses the module declared at
   [mp], if one does: [Ms] for a functor declared at [Ms.F] or [Ms.N.F],
   none for one declared at the top of a library. *)
let outermost_enclosing = function
  | MPdot (parent, _) -> outermost parent
  | MPfile _ | MPbound _ -> None

(* The context in which the body of the functor of type [sign] declared
   where [ctx] says is read as [app]'s, bound to [args], one level deeper
   than [site]: its substitution maps the functor's path to [app]'s and each
   of its parameters to its argument. A [sign] that is not a functor is a
   module that an application reaches with no argument left, read as
   [app]'s implementation: its path is mapped to [app]'s as well, and the
   paths at which its structures are declared are those of [ctx]. Its terms
   were typed inside [app], the module that encloses the functor's
   declaration, the modules [ctx] was typed inside ([inside]), and, for a
   module that an application reaches, that module itself as the
   environment names it, which the closure keeps for that module's own
   objects (check_closure.mli states the rule these feed). The enclosing
   module is mapped by the substitution, as the terms are: a module it
   renames, such as [Ms] to [Mi] for [Mi := Id Ms] and [R := Mi.F A], was
   renamed by an application [ctx.inside] already holds. Each argument bound
   to a non-functor parameter is kept beside those of [ctx] ([params]).
   [app_mb], the module the walk read at [app], goes in front of [site]'s
   [frame]. The functor's origin is the body's. [None] where [args] do not
   fit [sign]. *)
let application_context app app_mb site ctx sign args =
  let rec arguments sign args = match sign, args with
    | MoreFunctor (_, mtb, sign), arg :: args ->
      (match mod_type mtb with
       | NoFunctor _ -> arg :: arguments sign args
       | MoreFunctor _ -> arguments sign args)
    | (NoFunctor _ | MoreFunctor _), _ -> []
  in
  Option.map (fun subst ->
      let declared, sealed, owned = match sign with
        | NoFunctor _ -> ctx.declared, ctx.sealed, ctx.owned
        | MoreFunctor _ -> subst, subst, false
      in
      let declared_path = Mod_subst.subst_mp ctx.declared ctx.raw in
      let enclosing = Option.map (Mod_subst.subst_mp subst) (outermost_enclosing declared_path) in
      let reached = match sign with
        | NoFunctor _ -> [declared_path]
        | MoreFunctor _ -> []
      in
      let inside = app :: reached @ Option.List.cons enclosing ctx.inside in
      { raw = ctx.raw; subst; declared; sealed; owned; depth = site.depth + 1;
        frame = app_mb :: site.frame; inside; params = arguments sign args @ ctx.params;
        origin = ctx.origin })
    (bind_application app ctx sign args)

(* [application_context], where the walk stops at the depth bound above and
   where [args] do not fit [sign]. The stop names the functor by the path
   it has where it is read. *)
let instantiate w app app_mb site ctx sign args =
  let stop why = refuse w (pr_application app (Mod_subst.subst_mp ctx.subst ctx.raw) args) why in
  if site.depth >= max_depth then
    stop Pp.(str "which is read inside " ++ int max_depth
             ++ str " nested applications, the most it reads")
  else
    match application_context app app_mb site ctx sign args with
    | Some ctx -> ctx
    | None -> stop (Pp.str "whose arguments do not fit the functor's parameters")

(* The target of the alias [mp], whose expression names [target] where
   [ctx] says. A target in [followed], the paths the walk is already
   reading, or the targets [declared_below] has followed in the type of a
   declared module, closes a cycle, a stop. *)
let alias_target w followed mp ctx target =
  let target = Mod_subst.subst_mp ctx.subst target in
  if ModPath.Set.mem target followed then
    refuse w Pp.(str "the alias " ++ ModPath.print mp ++ str " := " ++ ModPath.print target)
      (Pp.str "whose target it is already reading: the aliases form a cycle")
  else target

(* Neither a functor nor a 'with' constraint is in an implementation of a
   module that is not a functor. *)
let not_a_functor w mp =
  refuse w Pp.(str "the module " ++ ModPath.print mp)
    (Pp.str "which is not a functor but is implemented by a functor or by a \
             'with' constraint")

(* The seal of an expression the walk follows out of a module, declared
   where [ctx] says as [mb] gives it. The walk seals what that expression
   reaches where [mb] is a sealed owner that is not a functor and is
   implemented by an expression, an alias or an application ([seals]),
   such as [Na : U := Ou] or [Na : U := Id Ou], whose terms were typed
   against [U], and where a sealed
   owner's implementation declares [mb] ([owned]), such as [Sub] in
   [Na : U. Include Ou. End Na] or a submodule that the type of a module
   declared there writes, so that the owner stays on the path. That is the
   one test, [seals_reached], and every place the walk follows such an
   expression applies it: the alias loop of [read_module], which keeps the
   links it seals in [pending] ([finish]), an application there, a module
   that an application reaches with no argument left ([applied]), and an
   alias or an application that a declared module's type writes
   ([declared_below], [sealed_by]). There the walk reads the structure the
   expression reaches through the module's path, [owner]: the path [raw]
   of that structure is mapped to [owner]'s in [sealed] ([seal]), and the
   structure is read as owned too. The seal cannot be kept with the module
   where the walk enters it: the structure is reached through the
   target's own context, and the target's own fields, kept for its own
   path, stay unsealed. A functor is no sealed owner ([seals]): the walk
   decides on the chain of functors it follows ([applied]). *)
let seals_reached ctx mb = seals ctx.raw mb || ctx.owned

let seal owner raw ctx =
  { ctx with sealed = Mod_subst.add_mp raw owner (Mod_subst.empty_delta_resolver owner) ctx.sealed;
             owned = true }

let seal_fields owner fields =
  if fields.implemented then { fields with ctx = seal owner fields.ctx.raw fields.ctx } else fields

(* [fields], which the walk read by following the expression of [mb],
   declared where [ctx] says, out of [owner], sealed where
   [seals_reached] holds. *)
let sealed_by owner ctx mb fields =
  if seals_reached ctx mb then seal_fields owner fields else fields

(* The one of three cells [cells] that holds what walks with the route
   [route] keep: the answers of a walk that follows an alias by the link
   test depend on the statement's flag. *)
let for_route cells route = match route with
  | None -> cells.(0)
  | Some false -> cells.(1)
  | Some true -> cells.(2)

(* Whether the application that a declared module's type writes at a path
   reaches a module ([application_reaches]), kept for the environment and
   the walk's route, so that each lookup below it reads it once. *)
let application_targets = [| ref None; ref None; ref None |]

(* The fields of the structure that [declared_below] reads at [mp], kept
   once for the environment, for whether the lookup reads applications and
   for the origin of the entry it reads them from, as [library_fields]
   keeps a library's: the entry at [mp], and so its fields, depend on the
   environment and that flag alone, and each lookup through one structure,
   one per functor applied below it, would otherwise rebuild them all. The
   origin is part of the key because a walk that serves the statement
   report takes its caller's copy decisions ([body]) where another walk
   takes none, so the two can read one entry under two origins; the fields
   kept for one of them never answer the other. *)
let declared_structures = ref None
let declared_structures_applied = ref None

let declared_fields ~applications ~origin env mp make =
  let kept =
    kept_for (if applications then declared_structures_applied else declared_structures) env
  in
  let at_mp = Option.default [] (ModPath.Map.find_opt mp !kept) in
  match List.assoc_opt origin at_mp with
  | Some fields -> fields
  | None ->
    let fields = make () in
    kept := ModPath.Map.add mp ((origin, fields) :: at_mp) !kept;
    fields

(* The copy that an application a declared module's own type writes, and
   the kernel does not check, makes of the functor it applies, at [mp]
   ([manifest_application]): the one [manifest_copy] passes the resolution
   reading, so that the fields reading of the same application takes the
   same copy decision. *)
let manifest_copy_found ctx mp mb =
  match manifest_application ctx.origin ctx.raw mb with
  | None -> None
  | Some _ ->
    Some ({ text = index_copied (functor_result (mod_type mb));
            text_subst = application_path mp ctx ctx.subst },
          fun () ->
            "a copy: the module " ^ ModPath.to_string mp ^ " is an application that the type \
                                                           of a declared module writes, which \
                                                           binds no implementation")

(* An alias is followed as a loop, over the paths read so far, and not as a
   call: a chain of them is as long as a library cares to make it, and each
   of its links is given the fields the chain ends at. A link whose target
   lies under a module that is itself read through another alias is the one
   case that keeps a frame, since that module is read first; the modules such
   a chain needs are nested as deeply as the chain is long, and both the
   import of a library and the check of one recurse once per level of
   nesting, so this walk runs out of stack no sooner than they do. Every path
   of [read] and of [pending] is in [reading]; a target that already is
   closes a cycle, a stop. [read] is never empty, and its first path is the
   module [mb] is. [ctx] is where the structure that declares [mb] is read.
   A sealed owner implemented by an alias, [Na : U := Ou] ([seals]), seals:
   its links, the paths of [read] when the loop meets it, are given its
   target's fields read through its own path ([seal_fields]), and kept
   apart from the target's, so the loop goes on with the target alone and
   [pending] holds those links, one list for each such alias in the chain,
   the innermost first. One implemented by an application,
   [Na : U := Id Ou], is given the fields it reaches read through its own
   path too. *)
let rec read_module w read pending ctx mb =
  match mod_type mb, read_entry mb with
  | MoreFunctor _, _ ->
    (* A functor: its fields are a functor body's, which no name of this
       walk reaches but through an application. *)
    finish w read pending no_fields
  | NoFunctor struc, Expr (MENoFunctor (MEident _)) when not (follows w ~at:(List.hd read) ctx mb) ->
    (* an alias the link test does not let the walk follow stands for its
       own type, read as a type's text is ([Text]): the text of a manifest
       of a declared module's own type that the kernel does not check, or a
       type's text the kernel does not link, whose links lead only where
       the kernel made them *)
    finish w read pending (fields_of_structure ~origin:Text { ctx with owned = true } struc)
  | NoFunctor _, Expr (MENoFunctor (MEident target)) ->
    (* [Module M := N] and [Module M : T := N]: N is the implementation. M
       seals where [seals_reached] holds: the alias that [Include] makes in
       a sealed owner's implementation is one of these. *)
    let target = alias_target w w.reading (List.hd read) ctx target in
    let read, pending =
      if seals_reached ctx mb then [], read :: pending else read, pending
    in
    (match ModPath.Map.find_opt target w.read with
     | Some fields -> finish w read pending fields
     | None ->
       match alias_target_at w target with
       | None -> finish w read pending no_fields
       | Some (mb, ctx) ->
         start_reading w target; read_module w (target :: read) pending ctx mb)
  | NoFunctor struc, Expr (MENoFunctor (MEapply _ as me)) when rule_four w ctx mb me (List.hd read) ->
    (* an application that a declared module's own type writes and the
       kernel does not check, which reaches a module, read where the
       statement's flag is set: rule 4 names the parameters of its type
       ([manifest_fields] adds what it reaches), so it stands for its type,
       read as a type's text is *)
    finish w read pending (fields_of_structure ~origin:Text { ctx with owned = true } struc)
  | NoFunctor _, Expr (MENoFunctor (MEapply _ as me)) ->
    (* [Module R := F A] and [Module R : T := F A]: F's body, instantiated,
       sealed as an alias seals. *)
    let app = List.hd read in
    let fields = applied Fields w app mb ctx ctx [] (manifest_copy_found ctx app mb) me [] in
    finish w read pending (sealed_by app ctx mb fields)
  | NoFunctor _, Expr (MENoFunctor (MEwith _) | MEMoreFunctor _) ->
    not_a_functor w (List.hd read)
  | NoFunctor struc, Ascribed _
    when sealed_in_type ~route:(w.route = Some true) ctx.origin ctx.raw mb ->
    (* a structure ascribed a type with a body of its own in a declared
       module's own type, which the kernel does not check, read where the
       statement's flag is set: rule 4 names the parameters of its type *)
    finish w read pending (fields_of_structure ~origin:Text { ctx with owned = true } struc)
  | NoFunctor struc, Ascribed body ->
    (* [Module M : T. ... End M]: a sealed owner, whose implementation is
       read as one ([owned]); the kernel's own text of [T], which a [Text]
       entry is, stands for no implementation and is read as itself. *)
    let struc = Option.default struc (sealed_body ctx.origin body) in
    finish w read pending (fields_of_structure ~origin:ctx.origin { ctx with owned = true } struc)
  | NoFunctor _, Plain struc ->
    (* [Module M. ... End M]: the type is the implementation. *)
    finish w read pending (fields_of_structure ~origin:ctx.origin ctx struc)
  | NoFunctor _, Declared_module ->
    (* [Declare Module M : T]: no implementation at all. *)
    finish w read pending no_fields

(* [fields] kept for [read], then for each list of [pending] read through
   its first path, the sealed owner ([seal_fields]). *)
and finish w read pending fields =
  List.fold_left (fun fields links -> keep_fields w links (seal_fields (List.hd links) fields))
    (keep_fields w read fields) pending

(* What the application [me] of the module [app] reaches: the body of the
   functor [me] applies, to [me]'s arguments and then to [args], with the
   functor's path mapped to [app]'s and each of its parameters to its
   argument ([body]). [ctx] gives the paths [me] names, [site] is where
   [app] is read, and [app_mb] is the module the walk read at [app], which
   the body's context holds in its [frame]. An alias of a functor, a
   functor that is a partial application, and a functor an expression
   defines over parameters of its own, [Module G (X : S) := E], are
   followed to the functor they name, as
   [fields_of_expr] and [fields_of_expression] in vernac/assumptions.ml
   follow them. Each functor resolved costs the steps [max_steps] says. A
   functor declared with [Declare Module] has no body to read, and neither
   has one no implementation leads to, such as a functor that a declared
   module's type declares, applied as it is or through a parameter bound
   to it ([unread]). Such an application is read as that functor's result
   type, bound to the arguments as its body would be ([no_body]): the type
   declared where the walk finds the functor; else, below a module declared
   with no implementation that the walk finds, the type that module's type
   gives the functor, in that module's context ([declared_at]), even where
   a sealing type hides the module; else the environment's entry, which
   below a seal is the sealing type's text ([Text]): it says nothing of the
   functor the implementation binds there, so the walk reads it as its
   declared type alone, never through the alias or the body that text
   writes. The walk reads a module it does not find this way, from a
   declared module's type or the environment, only in the statement report's
   and [-compare]'s walk ([read_declared]); [-o]'s summary walk answers
   [unread] there and does not read that type. A functor that such a
   declared type declares with a body or an expression, such as
   [Module G := F] in a declared module's type, is read as one the walk
   finds is ([functor_at]): its body, or the functor its expression names,
   followed in turn, as [fields_of_mb] in vernac/assumptions.ml reads it,
   with the walk's bounds and stops; a functor entry of origin [Text], at
   any step of that chain, is read as its declared type alone. Each entry
   found keeps the origin of the entry of the application where that is
   [Text] ([beneath]). [outer] holds the result type of each
   functor followed so far, the innermost first; for a functor with no
   body, the -o summary's record carries them, for the listing, with the
   functor's own result type where the walk finds the functor. The
   resolution walk makes the copy decision ([copy_verdict]) at each functor
   on that chain, from its own entry, where the walk reads its body or
   follows its expression: [found] is the first functor before [f] that is
   a copy, with its reason, and it decides for the body read, which the
   walk reached only through that copy; where none is, the functor whose
   body is read decides. So with [O : U] and [N := O.Sub], where [O]'s
   hidden [Sub] gives [Module FF := F0], [N.FF Z] reads [F0]'s body as the
   copy [O.Sub.FF]'s, and [F (X : FT) := Ni.FF X], not a copy, is followed
   to the copy [Ni.FF].
   [resolve] stops at the first module that is not a functor that the
   expression names with no argument left for it, such as the argument of
   an identity functor, and answers that module, whether an implementation
   leads to it or not; the -o summary reads on through its
   implementation. *)
and applied : type a. a reading -> walk -> ModPath.t -> module_body -> context -> context ->
  structure_body list -> (copy * (unit -> string)) option ->
  (Constr.t * UVars.AbstractContext.t option) module_alg_expr -> ModPath.t list -> a =
  fun reading w app app_mb site ctx outer found me args ->
  match unapply [] me with
  | None ->
    refuse w (Pp.seq [Pp.str "the application "; ModPath.print app])
      (Pp.str "whose functor is a 'with' constraint")
  | Some (f, args') ->
    let resolve = Mod_subst.subst_mp ctx.subst in
    let f = resolve f and args = List.map resolve args' @ args in
    let cost = step_cost f in
    if w.steps + cost > max_steps then
      refuse w (pr_application app f args)
        Pp.(str "which would take it past " ++ int max_steps
            ++ str " steps, the most it takes for one summary")
    else
    let () = w.steps <- w.steps + cost in
    (* [f], of type [sign] and declared where [ctx] says, has no body. *)
    let no_body ctx sign types =
      let ctx = match sign with
        | MoreFunctor _ ->
          Option.default no_fields.ctx (application_context app app_mb site ctx sign args)
        | NoFunctor _ -> no_fields.ctx
      in
      unread reading ctx (functor_result sign) types
    in
    (* [f], declared where [ctx] says as [mb] gives it. The copy decision
       is made at the functor's declaration and, where that finds no copy,
       at [f], the path the application names it by, where the walk
       reached the functor through a copy's hidden implementation, as
       [R.K.G] through [Module K := Q] in that body, or through an
       unchecked manifest of a declared module's own type: nothing the walk
       found there decides a module below it, so the text decides. *)
    let functor_at ctx mb =
      let sign = mod_type mb in
      let verdict resolved = match found with
        | Some (copy, why) -> Some copy, why
        | None ->
          let fr = Mod_subst.subst_mp ctx.sealed ctx.raw in
          match copy_verdict w resolved ~app ~args ~below_copy:false fr ctx mb with
          | (Some _, _) as decided -> decided
          | (None, _) as decided when ModPath.equal fr f -> decided
          | (None, _) as decided ->
            match copy_verdict w resolved ~app ~args ~below_copy:true f ctx mb with
            | (Some _, _) as below -> below
            | None, _ -> decided
      in
      let read_body ctx struc' =
        body reading w ~app ~verdict (instantiate w app app_mb site ctx sign args) struc'
      in
      match ctx.origin, read_entry mb with
      | Text, _ -> no_body ctx sign (functor_result sign :: outer)
      | (Implementation | Declared | Hidden), Ascribed body ->
        (* A module ascribed a type that the application reaches with no
           argument left, such as [Na] in [Id Na], is read as a sealed
           owner's implementation ([owned]), as [read_module] reads it. *)
        (match sealed_body ctx.origin body, sign with
         | None, _ -> no_body ctx sign (functor_result sign :: outer)
         | Some struc, NoFunctor _ -> read_body { ctx with owned = true } struc
         | Some struc, MoreFunctor _ -> read_body ctx struc)
      | (Implementation | Declared | Hidden), Plain struc -> read_body ctx struc
      | (Implementation | Declared | Hidden), Declared_module ->
        (* A declared module that the application reaches with no argument
           left, such as [D] in [IdU D], is read in its own type, the only
           entry it has ([entry_origin]: [Declared]), as Print Assumptions
           reads it: a checked link that type writes confirms what it
           links, and an unchecked manifest decides by its own rule. *)
        (match sign with
         | NoFunctor _ -> read_body { ctx with origin = entry_origin ctx.origin mb } (functor_result sign)
         | MoreFunctor _ -> no_body ctx sign (functor_result sign :: outer))
      | (Implementation | Declared | Hidden), Expr fe ->
        (* [bind_expression] gives [MENoFunctor me] back as [me], with
           [ctx]'s substitution and [args] unchanged. *)
        match bind_expression ctx.subst sign fe args with
        | None ->
          refuse w (pr_application app f args)
            (Pp.str "whose arguments do not fit the parameters that the \
                     expression defining its functor binds")
        | Some (subst, me, args) ->
          (* A functor alias that a declared module's own type writes binds
             no implementation of that type ([unchecked_manifest]): the
             application is a copy of the declared functor's type, and the
             walk still reads the alias's target's body beside it. *)
          let unchecked () = match unchecked_manifest ctx.origin f mb with
            | Some (`Functor _) ->
              let subst = match bind_application app ctx sign args with
                | Some subst -> subst
                | None -> application_path app ctx ctx.subst
              in
              Some ({ text = index_copied (functor_result sign); text_subst = subst },
                    fun () -> "a copy: the functor " ^ ModPath.to_string f
                              ^ " is an alias that the type of a declared module writes, \
                                 which binds no implementation")
            | Some (`Alias _ | `Application _ | `Sealed) | None -> None
          in
          let found = match reading, w.resolved with
            | Fields, None -> None
            | Resolution resolved, _ | Fields, Some resolved ->
              match verdict resolved with
              | Some copy, why -> Some (copy, why)
              | None, _ -> unchecked ()
          in
          applied reading w app app_mb site { ctx with subst } (functor_result sign :: outer)
            found me args
    in
    (* [f], a module that is not a functor and that the application reaches
       with no argument left, such as [Na] in [Id Na], [Na.Sub] in
       [IdS Na.Sub] or [Hid] in [Mk Z] with [Mk (X : FT) := Hid], declared
       where [ctx] says as [mb] gives it, and [fields] what its expression
       reaches: sealed where [seals_reached] holds, as [read_module] seals
       it, and, in the statement report's walk ([read_declared]), kept for
       [f] in [reached] for the copy decision. *)
    let reached_fields ctx mb fields =
      let fields = sealed_by f ctx mb fields in
      if w.read_declared then w.reached <- ModPath.Map.add f fields w.reached;
      fields
    in
    let from (mb, fctx) = mb, { fctx with origin = beneath ctx.origin fctx.origin } in
    (* the module [f] the application reaches, with the origin of [f]'s own
       entry, as the walk reads [f] from its root *)
    let reaches origin = Module { path = f; origin; linked = linked app app_mb } in
    match module_at w f with
    | None ->
      (match reading, args with
       | Resolution _, [] -> reaches (environment_origin w.env f)
       | _, _ when not w.read_declared ->
         (* the statement report's and [-compare]'s walk reads a module the
            walk does not find from a declared module's type or the
            environment ([read_declared]); [-o]'s summary walk does not, and
            answers [unread] *)
         unread reading no_fields.ctx [] outer
       | Fields, [] ->
         (* a linked alias that a declared module's type holds, such as
            [R.D.Sub] in [Id R.D.Sub] ([declared_link_at]), whose lookup
            reads the applications that declared types write, since this
            application has charged its step above; [Resolution _] answered
            [Module f] above, and [reached] then reads [f] through
            [alias_target_at]. An unchecked manifest of a declared module's
            own type found there binds no implementation: what this reading
            finds below it is read through its target, so that a functor's
            body there adds its reach, while the copy decision reads the
            manifest as a type's text. Whether the entry is one is decided
            by its own origin, before the origin of the route the walk took
            to it, such as a copy's hidden body ([Id D2.K] there), is laid
            over it. One lookup serves both, so that no application on
            [f]'s path is read and charged twice. *)
         (match declared_lookup w f with
          | Some ((mb, own) as found)
            when linked_alias own mb || Option.has_some (manifest_target own.origin own.raw mb) ->
            let mb, ctx = from found in
            reached_fields ctx mb (functor_at ctx mb)
          | Some _ | None -> unread reading no_fields.ctx [] outer)
       | _, _ ->
         (* the type of a functor the walk does not find is read, not listed *)
         let declared = match declared_at ~for_functor:true w f with
           | Some _ as found -> found
           | None ->
             Option.map (fun mb -> mb, root_context (environment_origin w.env f) f)
               (lookup_module w.env f)
         in
         match Option.map from declared with
         | Some (mb, ctx) ->
           (match mod_type mb, read_entry mb with
            | (MoreFunctor _ as sign), Declared_module -> no_body ctx sign outer
            | MoreFunctor _, (Ascribed _ | Plain _ | Expr _) -> functor_at ctx mb
            | NoFunctor _, _ -> unread reading no_fields.ctx [] outer)
         | None -> unread reading no_fields.ctx [] outer)
    | Some ((_, fctx) as found) ->
      let mb, ctx = from found in
      match reading, mod_type mb, args with
      | Resolution _, NoFunctor _, [] -> reaches fctx.origin
      | Fields, NoFunctor _, [] -> reached_fields ctx mb (functor_at ctx mb)
      | _, MoreFunctor _, _ when (match ctx.origin with Text -> true
                                                     | Implementation | Declared | Hidden -> false) ->
        (* A functor the walk reads in a type's text, as below a manifest of
           a declared module's own type that the link test does not let it
           follow ([read_module]), is looked up through what that text's
           alias or application leads to, as a functor the walk does not
           find is ([declared_at]'s [for_functor]): the copy decision reads
           the text there, so the application is a copy, and the body found
           adds its reach. Where that lookup finds no functor with a body,
           the text's functor is read, which has none. *)
        (match Option.map from (declared_at ~for_functor:true w f) with
         | Some (dmb, dctx) when (match mod_type dmb, read_entry dmb with
             | MoreFunctor _, (Ascribed _ | Plain _ | Expr _) -> true
             | MoreFunctor _, Declared_module | NoFunctor _, _ -> false) -> functor_at dctx dmb
         | Some _ | None -> functor_at ctx mb)
      | _, _, _ -> functor_at ctx mb

(* A path's own root is the only module read from the environment. Under it,
   each module is the one its enclosing implementation declares, and a label
   that implementation does not declare is read no further: what the
   environment holds under such a name came from a type, which says nothing
   about what an implementation binds. The module comes with the context of
   the structure that declares it. *)
and module_at w mp =
  match mp with
  | MPfile _ | MPbound _ ->
    Option.map (fun mb -> mb, root_context (root_origin mp) mp) (lookup_module w.env mp)
  | MPdot (enclosing, lab) ->
    let found = member (fields_in_implementation w enclosing) lab in
    Option.iter (fun (_, ctx) -> check_origin ~route:w.route mp Walk_reading ctx.origin) found;
    found

(* The module at [mp] where [module_at] finds none, below a module declared
   with no implementation that the walk finds: the module that declared
   module's type declares at [mp], in the context of that declared module,
   which the walk reads from the implementation that declares it, such as a
   sealed module or a functor's body, with the origin [Declared]. Below it,
   a module that type defines
   as an unsealed structure, [Module E. ... End E.], is read as that type
   is, and a sealed one, [Module E : ET. ... End E.], as its owner's
   implementation, as [read_module] reads it; one that type
   defines as an alias, [Module E := X], is read where the alias leads,
   and an alias whose target the reading already followed closes a cycle,
   a stop; and one
   that type defines as an application, [Module E := Mk X], is read as the
   walk reads an application ([applied]), with its bounds and stops: it is
   followed where the application's functor has a body or an expression.
   Where it applies a functor declared with no body (directly or through an
   expression), [applied Fields] returns [unread], whose [modules] map is
   empty; the module below it is then the one that functor's result type
   declares, read as the application's with the origin [Declared], as
   [fields_of_mb] in vernac/assumptions.ml reads it, and not the one a
   sealing type's text gives in the environment. Each module found keeps
   the origin of the one above it where that is [Text] ([beneath]): the
   result type of a functor that the walk found only in the environment
   below a seal, and what an alias or an application such a text writes
   leads to. An alias or an
   application that type writes seals as it does in an implementation, where
   [seals_reached] holds ([sealed_by]): where the type ascribes it a type,
   [Module E : U := X], and where a sealed owner's implementation declares
   the declared module ([owned]), as [Declare Module D : DT] in
   [Nd : UD. ... End Nd.] with [DT] writing [Module Sub := Ou.Sub]. The
   module below it is then read through [E]'s path. *)
and declared_at ~for_functor w mp =
  declared_below ~applications:true ~for_functor w ModPath.Set.empty mp

and declared_below ~applications ~for_functor w followed mp =
  match mp with
  | MPfile _ | MPbound _ -> None
  | MPdot (enclosing, lab) ->
    (* A lookup for a functor does not stop at a module that the walk read
       in a type's text, as below an unchecked manifest of a declared
       module's own type: it reads on through what that manifest leads to,
       where this lookup finds a module there, as below a copy ([Hidden]):
       the copy decision reads that manifest as a type's text, so the
       application of a functor found there is a copy, whose hidden body
       the walk reads only to add what it reaches ([follows]). *)
    let at followed mp = match module_at w mp with
      | Some (_, c) as found when for_functor && (match c.origin with
          | Text -> true | Implementation | Declared | Hidden -> false) ->
        (match declared_below ~applications ~for_functor w followed mp with
         | Some (m, c) -> Some (m, { c with origin = Hidden })
         | None -> found)
      | Some _ as found -> found
      | None -> declared_below ~applications ~for_functor w followed mp
    in
    Option.bind (at followed enclosing) (fun (mb, ctx) -> match mod_type mb, read_entry mb with
        | NoFunctor struc, Declared_module ->
          member (declared_fields ~applications ~origin:ctx.origin w.env enclosing (fun () ->
              fields_of_structure ~origin:(entry_origin ctx.origin mb) ctx struc)) lab
        | NoFunctor _, Plain struc ->
          member (declared_fields ~applications ~origin:ctx.origin w.env enclosing (fun () ->
              fields_of_structure ~origin:ctx.origin ctx struc)) lab
        (* A manifest that the declared type writes and the kernel does not
           check ([manifest_target]) binds no implementation: a module below
           it is the parameter the type declares, so the entry of a module
           there is not taken from the target, at any depth; [Check_closure]
           adds the target's reach beside the parameter where the base's
           closure of the statement reads a functor application (r-same,
           check_closure.mli). A lookup for a functor
           ([for_functor], [applied]'s) reads on through the target's
           modules, sealed ones included, so that the functor's body, at any
           depth, adds its reach, while the copy decision ([copy_verdict])
           reads the manifest as a type's text, whose links confirm
           nothing. *)
        | NoFunctor _, Expr (MENoFunctor (MEident target)) ->
          let unchecked = Option.has_some (manifest_target ctx.origin ctx.raw mb) in
          (* a lookup for a functor goes on where the walk would not follow,
             in the copy that the copy decision makes there, as above *)
          let ctx =
            if for_functor && (unchecked || not (follows w ~at:enclosing ctx mb))
            then { ctx with origin = Hidden } else ctx
          in
          let target = alias_target w followed enclosing ctx target in
          let found = at (ModPath.Set.add target followed) (MPdot (target, lab)) in
          (* [found] is the member [lab] of the structure the alias reaches:
             that structure is sealed where [seals_reached] holds *)
          (match found with
           | Some _ when (not for_functor && unchecked) || not (follows w ~at:enclosing ctx mb) -> None
           | Some _ | None ->
             Option.map (fun (m, c) ->
                 let c = { c with origin = beneath ctx.origin c.origin } in
                 match c.raw with
                 | MPdot (raw, _) when seals_reached ctx mb -> m, seal enclosing raw c
                 | MPdot _ | MPfile _ | MPbound _ -> m, c)
               found)
        (* An application that the declared type writes and the kernel does
           not check ([manifest_application]) decides no module below it for
           a lookup that is not for a functor where it reaches a module, as
           an identity application does ([application_reaches]): the module
           below is the parameter, as below a manifest above, and the
           application is not read. Where it reaches a functor's body, that
           body is read for the modules below, and the application is a
           copy ([manifest_copy]), whose parameters
           [Module_reading.copied_field] names beside what the body reaches. *)
        | NoFunctor _, Expr (MENoFunctor (MEapply _ as me)) when applications ->
          if not for_functor && Option.has_some (manifest_application ctx.origin ctx.raw mb)
             && reaches_module w enclosing mb ctx me
          then None
          else
            let fields = sealed_by enclosing ctx mb
                (applied Fields w enclosing mb ctx ctx [] (manifest_copy_found ctx enclosing mb) me []) in
            if fields.implemented || Int.equal fields.ctx.depth 0 then member fields lab
            else
              member
                (fields_of_structure ~origin:(beneath fields.ctx.origin Declared) fields.ctx fields.struc)
                lab
        (* a structure ascribed a type with a body of its own that the
           declared type writes and the kernel does not check, read where
           the statement's flag is set, as [read_module] reads it; a lookup
           for a functor reads on through its body, as below a copy, as
           above *)
        | NoFunctor struc, Ascribed body
          when sealed_in_type ~route:(w.route = Some true) ctx.origin ctx.raw mb ->
          if for_functor then
            let struc = Option.default struc (sealed_body Hidden body) in
            member (declared_fields ~applications ~origin:Hidden w.env enclosing (fun () ->
                fields_of_structure ~origin:Hidden { ctx with origin = Hidden; owned = true } struc)) lab
          else
            member (declared_fields ~applications ~origin:Text w.env enclosing (fun () ->
                fields_of_structure ~origin:Text { ctx with owned = true } struc)) lab
        (* a sealed structure on the path is read as a sealed owner's
           implementation, as [read_module] reads it, and the kernel's own
           text of its type ([Text]) as that text *)
        | NoFunctor struc, Ascribed body ->
          let struc = Option.default struc (sealed_body ctx.origin body) in
          member (declared_fields ~applications ~origin:ctx.origin w.env enclosing (fun () ->
              fields_of_structure ~origin:ctx.origin { ctx with owned = true } struc)) lab
        | NoFunctor _, Expr _ | MoreFunctor _, _ -> None)

(* [module_at w mp], or, where it finds none, [declared_link_at w mp]: the
   target of an alias that [read_module] follows, and so, through it, each
   strict prefix of a path that [module_at] reads, those of [resolve]'s
   entry included; and the module that [reached]'s application arm reads on
   after [applied] answers [Module f] ([read_reached]). The path [resolve]
   is given is itself read through [module_at], and where that finds none,
   through the type of a declared module ([manifest_body]): an application
   that type writes, and what lies strictly below such an application read
   as a copy. *)
and alias_target_at w mp =
  match module_at w mp with
  | Some _ as found -> found
  | None -> declared_link_at w mp

(* The declared fallback, asked where [module_at w mp] finds none, by
   [alias_target_at], by [applied] for a module it reaches with no argument
   left and by [reached]'s alias arm. In the statement report's and
   [-compare]'s walk ([w.read_declared]) it finds the linked alias
   ([linked_alias]) that a declared module's type holds at [mp], such as
   [Sub := Q2.Sub0] inside [Declare Module D : DT], through
   [declared_below]; in [-o]'s walk it finds none. A non-linked alias is a
   sealed owner of its type's text and stays unread; a functor or a
   non-alias is not found, so no copy route opens. The rule, stated here
   alone:
   - the lookup skips no application but one that a declared module's type
     writes, and that one only when the walk has taken no step when the
     lookup starts, so a module below it is not found there:
     [Module_reading] reads any step as an application read on the path;
   - once the walk has taken a step when the lookup starts, it reads
     applications in [declared_below] too (including an implementation
     application that [at] finds through [module_at]), each charged as
     [applied] charges it, so that an alias below one is found, as in
     [Sub := H A] with [H]'s body holding [In := Q];
   - an application that an implementation writes on the way to the
     alias's target, such as [Q := Id P0] below [Module E := Q] in a type,
     is read and charged as on any path ([module_at]), and so is the alias
     the lookup finds;
   - the answer is unchanged only at the path the lookup is asked about:
     [reached] keeps the target as its answer, but [read_module] and
     [applied] read the fields the alias leads to, and the paths below are
     then read in those fields, which changes their answers (the functor
     body rows F610 to F625 of misc/statement_report_functor.sh). *)
and declared_link_at w mp =
  match declared_lookup w mp with
  | Some (mb, ctx) as found when linked_alias ctx mb -> found
  | Some _ | None -> None

(* The entry that [declared_link_at] tests, found as its rule states. *)
and declared_lookup w mp =
  if not w.read_declared then None
  else
    let applications = not (Int.equal w.steps 0) in
    declared_below ~applications ~for_functor:false w ModPath.Set.empty mp

(* The path is walked from its root down, so that its own depth costs no
   stack. *)
and fields_in_implementation w mp =
  match ModPath.Map.find_opt mp w.read with
  | Some fields -> fields
  | None ->
    let rec split mp labs = match mp with
      | MPfile _ | MPbound _ -> mp, labs
      | MPdot (enclosing, lab) -> split enclosing (lab :: labs)
    in
    let root, labs = split mp [] in
    (* The fields at [mp]: those kept for it; else, unless it is being read,
       which closes a cycle, a stop, those of the module [find] gives, read
       and kept. *)
    let read_at mp find =
      match ModPath.Map.find_opt mp w.read with
      | Some fields -> fields
      | None when ModPath.Set.mem mp w.reading ->
        refuse w Pp.(str "the module " ++ ModPath.print mp)
          (Pp.str "whose implementation it needs while it reads it: the \
                   implementations form a cycle")
      | None ->
        match find () with
        | None -> keep_fields w [mp] no_fields
        | Some (mb, ctx) -> start_reading w mp; read_module w [mp] [] ctx mb
    in
    let descend (mp, fields) lab =
      let mp = MPdot (mp, lab) in
      mp, read_at mp (fun () -> member fields lab)
    in
    let root_fields = match root with
      | MPfile _ ->
        (match library_fields w.env root with
         | Some fields -> fields
         | None -> read_at root (fun () -> module_at w root))
      | MPbound _ | MPdot _ -> read_at root (fun () -> module_at w root)
    in
    snd (List.fold_left descend (root, root_fields) labs)

(* The module that the application [me] of the module [app], declared where
   [ctx] says as [mb] gives it, reaches where it reaches one and no
   functor's body: the walk's own resolution of it ([applied]), in a walk
   of its own that charges [w] no step, which finds a module inside a
   declared module's type too, as [D2.K] in [Sub : MT := Id D2.K] with
   [Declare Module D2 : UD2]. A copy decision there asks [w]'s caller where
   [w] has one, else takes every module for one whose body the walk does
   not read, which decides no module. [None] where it reaches a functor's
   body, none, or stops. *)
and application_reaches w app mb ctx me =
  let resolved = Option.default (fun _ -> No_body) w.resolved in
  let w = fresh_walk ~read_declared:w.read_declared ~quiet:true ?route:w.route ~resolved w.env in
  match applied (Resolution resolved) w app mb ctx ctx [] None me [] with
  | Module { path; _ } -> Some path
  | Functor_body _ | No_body -> None
  | exception Stop _ -> None

(* Whether the application [me] at [app] reaches a module
   ([application_reaches]), kept for the environment and the walk's route
   ([application_targets]), so that each lookup below it reads it once. *)
and reaches_module w app mb ctx me =
  let kept = kept_for (for_route application_targets w.route) w.env in
  match ModPath.Map.find_opt app !kept with
  | Some reaches -> reaches
  | None ->
    let reaches = Option.has_some (application_reaches w app mb ctx me) in
    kept := ModPath.Map.add app reaches !kept;
    reaches

(* Whether the application [me] at [app], declared where [ctx] says as [mb]
   gives it, is a manifest of a declared module's own type that the kernel
   does not check ([manifest_application]) that reaches a module, read for
   a statement whose flag is set: rule 4 reads it in its type. *)
and rule_four w ctx mb me app =
  w.route = Some true
  && Option.has_some (manifest_application ctx.origin ctx.raw mb)
  && reaches_module w app mb ctx me

(* What an unchecked manifest of a declared module's own type
   ([unchecked_manifest]) names as what its expression reaches: a typed
   module manifest's target, the module that an application reaches where
   it reaches one and no functor's body ([application_reaches], asking
   [resolved] for the copy decisions), and none for a sealed structure,
   whose own body is what it reaches and is read in place; with the type
   the manifest declares, [KT]'s own text where [KT] is a module type the
   environment holds, which no strengthening has given bodies, else the
   type of the entry. *)
let manifest_module ~route resolved env origin p mb =
  let declared () = match mod_type_alg mb with
    | Some (MENoFunctor (MEident kt)) ->
      (match Environ.lookup_modtype kt env with
       | mtb -> mod_type mtb
       | exception Not_found -> mod_type mb)
    | Some (MENoFunctor (MEapply _ | MEwith _) | MEMoreFunctor _) | None -> mod_type mb
  in
  match unchecked_manifest origin p mb with
  | Some (`Alias target) -> Some (Some target, declared ())
  | Some (`Application me) ->
    let w = fresh_walk ~read_declared:true ~route ~resolved env in
    Option.map (fun target -> Some target, declared ())
      (application_reaches w p mb (root_context origin p) me)
  | Some `Sealed -> Some (None, declared ())
  | Some (`Functor _) | None -> None

(* The end of the alias chain that [resolve]'s walk follows from an alias
   at the root of a library, such as [Module Q2 : ST := Q1] with
   [Module Q1 : ST := Q0], kept once for the environment ([kept_for]), as
   [library_fields] keeps the fields of a library: without
   this, n aliases each resolved in a walk of their own would follow the
   chain again from each one, n^2/2 links in all. An answer is kept only
   from a walk that is still [pristine] when it returns: it took no step
   and kept no fields of its own, so every module it read came from a
   library's fields ([library_fields], a function of the environment), and
   it followed only aliases at the roots of libraries. A caller is asked
   only after a step, and a stop raises out before the keep in [resolve].
   A walk that follows a linked alias that a declared module's type holds
   ([declared_link_at]) has kept
   the fields of that declared module first, so it is never pristine, and
   no such answer is kept. Nothing of the
   caller's, of the walk's reading set or of its step count then enters
   the answer, so it depends on the environment alone: every walk that
   follows the chain from one of its links, as long as that walk is
   pristine there, follows the same links to the same end. A walk that
   asked the caller or met a stop keeps nothing, so the chain resolved
   again after a stop on it meets that stop again. [resolve] keeps the
   answer for each alias its walk followed so ([links]); a pristine walk
   that reads an alias kept here answers with what is kept. No stop is
   skipped: a path of the walk's [reading] that the kept chain would meet
   again leads to that alias through aliases, so the walk that kept it
   would have met a cycle there, stopped, and kept nothing. *)
let alias_ends : (Environ.env * resolution ModPath.Map.t ref) option ref array =
  [| ref None; ref None; ref None |]

let pristine w =
  Int.equal w.steps 0
  && ModPath.Map.is_empty w.read && ModPath.Map.is_empty w.reached

let at_library_root = function
  | MPdot (MPfile _, _) -> true
  | MPdot _ | MPfile _ | MPbound _ -> false

(* The kept end of the chain of the alias [mp], where the walk can take it. *)
let kept_end w mp =
  if pristine w && at_library_root mp then
    ModPath.Map.find_opt mp !(kept_for (for_route alias_ends w.route) w.env)
  else None

(* [mp], an alias whose module the walk has just found, is a link to keep. *)
let follow_link w mp =
  if pristine w && at_library_root mp then w.links <- mp :: w.links

(* [resolve]'s reading of the module [mb] at [mp], declared where [ctx]
   says: what its own expression reaches. An alias is followed, link by
   link, to the first module that is not an alias, whose implementation is
   not read, or to the first target that no implementation leads to, such
   as a module under a declared module, which the caller reads from the
   environment; an application, by [applied], and where it reaches a module
   that is not a functor, that module's own expression is read too
   ([read_reached]). A module that is not implemented by an expression has
   nothing to resolve where the walk finds it declared at [mp] itself
   outside every application's body; inside one, which the walk read on
   its way to [mp], its answer is the module's structure as that body
   declares it, the implementation of a sealed one, in the application's
   context ([Functor_body], with no copied type: it is no application, and
   [Module_reading.copied_field] reads the copy of an application above it
   there). Where the walk finds it declared at another path, the module is
   the one declared at that path, as denoted where it is read, before the
   renaming of a module that is not a functor to an application that
   reaches it ([context]): the walk read [mp]'s enclosing module through an
   alias or an application, and found, say, the submodule of that alias's
   target, or of the module an identity functor is applied to. Where no
   implementation leads to an alias's target but a declared module's type
   holds a linked alias there ([declared_link_at]), that alias is read on
   by [read_reached], answering nothing more but stopping where it stops
   (row V12); the answer stays the target, as for [Id target]. A reading
   that reads on passes its own answer down as [keep], which every reading
   it reads on answers in place of its own, so that each read-on is a tail
   call: a chain of declared links, [D1.X := D2.X], [D2.X := D3.X] and so
   on, is read in constant stack by [reached] and [read_reached] (not end
   to end across the whole checker). *)
let rec reached ?keep ?(tie = true) resolved w mp ctx mb =
  let answer r = Option.default r keep in
  match mod_type mb, read_entry mb with
  | MoreFunctor _, _ -> answer No_body
  | NoFunctor _, Expr (MENoFunctor (MEident _)) when not (follows w ~at:mp ctx mb) ->
    (* an alias the link test does not let the walk follow decides the
       module where it stands: read there as a sealed owner's text is *)
    let at = Mod_subst.subst_mp ctx.declared ctx.raw in
    if ModPath.equal at mp then answer No_body
    else answer (Module { path = at; origin = ctx.origin; linked = tie })
  | NoFunctor _, Expr (MENoFunctor (MEident target)) ->
    (match kept_end w mp with
     | Some r -> answer r
     | None ->
       follow_link w mp;
       let tie = tie && linked mp mb in
       let target = alias_target w w.reading mp ctx target in
       (* what a link that a copy's hidden body writes leads to is read as
          found below the copy: that link confirms no module *)
       let beneath_link c = if stands_alone ctx.origin then { c with origin = Hidden } else c in
       match module_at w target with
       | None ->
         (* answering where the declared link leads would make
            [Module_reading] read the module it leads to as its reading
            holds it, under a sealed alias's name: [P.f0] for [P0.f0] below
            [P : OT0S := P0] *)
         (match declared_link_at w target with
          | Some (tmb, tctx) ->
            let tctx = beneath_link tctx in
            let r = answer (Module { path = target; origin = tctx.origin; linked = tie }) in
            read_reached ~keep:r resolved w target tctx tmb
          | None ->
            let origin = if stands_alone ctx.origin then Hidden else environment_origin w.env target in
            answer (Module { path = target; origin; linked = tie }))
       | Some (tmb, tctx) ->
         let tctx = beneath_link tctx in
         match mod_type tmb, read_entry tmb with
         | NoFunctor _, Expr (MENoFunctor (MEident _)) when follows w ~at:target tctx tmb ->
           start_reading w target; reached ?keep ~tie resolved w target tctx tmb
         | MoreFunctor _, _ -> answer No_body
         | NoFunctor _, (Expr _ | Ascribed _ | Plain _ | Declared_module) ->
           answer (Module { path = target; origin = tctx.origin; linked = tie }))
  | NoFunctor _, Expr (MENoFunctor (MEapply _ as me)) ->
    let r = match applied (Resolution resolved) w mp mb ctx ctx [] None me [] with
      | Module m -> Module { m with linked = m.linked && tie }
      | (Functor_body _ | No_body) as r -> r
    in
    (match r with
     | Module { path = f; _ } ->
       (match alias_target_at w f with
        | Some (mb, ctx) -> read_reached ~keep:(answer r) resolved w f ctx mb
        | None -> answer r)
     | Functor_body _ | No_body -> answer r)
  | NoFunctor _, Expr (MENoFunctor (MEwith _) | MEMoreFunctor _) ->
    not_a_functor w mp
  | NoFunctor _, ((Ascribed _ | Plain _ | Declared_module) as entry) ->
    let at = Mod_subst.subst_mp ctx.declared ctx.raw in
    if not (ModPath.equal at mp) then answer (Module { path = at; origin = ctx.origin; linked = tie })
    else
      let inside structure =
        answer (Functor_body { structure; subst = ctx.subst; copy = None; origin = ctx.origin })
      in
      match entry with
      | Ascribed body when ctx.depth > 0 ->
        (match sealed_body ctx.origin body with
         | Some body -> inside body
         | None -> answer No_body)
      | Plain struc when ctx.depth > 0 -> inside struc
      | Ascribed _ | Plain _ | Declared_module | Expr _ -> answer No_body

(* [f]'s own expression, an alias or an application, read in the same walk,
   which answers [keep], the answer of the reading that reads on, but stops
   where it stops: after [applied] answers [Module f], [f] being the first
   module that is not a functor that an application reaches with no
   argument left for it, and after [reached] finds no implementation at an
   alias's target [f] but a linked alias that a declared module's type
   holds there ([declared_link_at]); [mb] is the module the walk finds at
   [f]. A module that the walk is already reading, such as [R] in
   [R := Id R] or in [R := Id S] with [S := Id R], closes a cycle, a
   stop. *)
and read_reached ~keep resolved w f ctx mb =
  if ModPath.Set.mem f w.reading then
    refuse w Pp.(str "the module " ++ ModPath.print f)
      (Pp.str "which an application reaches while it reads it: the \
               implementations form a cycle")
  else
    match read_entry mb with
    | Expr (MENoFunctor (MEident _ | MEapply _)) ->
      start_reading w f; reached ~keep resolved w f ctx mb
    | Expr (MENoFunctor (MEwith _) | MEMoreFunctor _) | Ascribed _ | Plain _
    | Declared_module ->
      keep

(* The entry the walk finds at [mp] below a declared module that it
   reaches through an implementation it read ([declared_at]), with its
   context: the one the declared module's type gives, or, through an
   alias or an application that type writes and the walk reads, the one at
   the module that expression reaches. In a walk of its own, so that the
   lookup charges the caller's walk no step; a stop there is no entry. The
   answer depends on the environment alone, so it is kept once for it, as
   [library_fields] keeps a library's fields: every constant whose module
   the closure reads below a seal asks it again. *)
let declared_contexts = ref None

let declared_context env mp =
  let kept = kept_for declared_contexts env in
  match ModPath.Map.find_opt mp !kept with
  | Some found -> found
  | None ->
    let found =
      try declared_at ~for_functor:false (fresh_walk ~read_declared:true env) mp with Stop _ -> None
    in
    kept := ModPath.Map.add mp found !kept;
    found

(* The copy that the application [me] at [mp], a manifest that the type of
   a declared module writes and the kernel does not check, reads, with the
   steps it took; [No_body] where it reaches no functor's body. The module
   an identity application reaches is followed through aliases and identity
   applications to the application that implements it, which is read as
   [mp]'s own, under the same copy. Where no functor's body is reached,
   [mp] is read in the type alone, with the line and the steps of the
   applications the walk read. *)
let manifest_copy ~route resolved env mp mb ctx me =
  let w = fresh_walk ~read_declared:true ~route env in
  let found = manifest_copy_found ctx mp mb in
  let in_type () =
    debug_line "application" mp (fun () ->
        "read in its type: the module " ^ ModPath.to_string mp ^ " is an application that \
                                                                  the type of a declared \
                                                                  module writes, which \
                                                                  reaches no functor body \
                                                                  the walk reads");
    No_body, w.steps
  in
  let rec read mb ctx me =
    match applied (Resolution resolved) w mp mb ctx ctx [] found me [] with
    | Functor_body _ as r -> r, w.steps
    | Module { path = s; _ } -> follow s
    | No_body -> in_type ()
  and follow s =
    if ModPath.Set.mem s w.reading then in_type ()
    else match module_at w s with
      | Some (smb, sctx) ->
        start_reading w s;
        (match mod_type smb, read_entry smb with
         | NoFunctor _, Expr (MENoFunctor (MEapply _ as sme)) -> read smb sctx sme
         | NoFunctor _, Expr (MENoFunctor (MEident t)) when follows w ~at:s sctx smb ->
           follow (Mod_subst.subst_mp sctx.subst t)
         | (NoFunctor _ | MoreFunctor _), (Expr _ | Ascribed _ | Plain _ | Declared_module) ->
           in_type ())
      | None -> in_type ()
  in
  start_reading w mp;
  read mb ctx me

(* Whether a strict prefix of [mp] is such a copy, one whose body the walk
   reads: each prefix is tested on its own entry alone, so the test is
   linear in [mp]'s length, and each prefix's answer is kept once for the
   environment, so that the paths below one copy read its application, and
   print its line, once. Whether [manifest_copy] reaches a functor's body
   does not depend on [resolved]: it reads the application with its own
   copy ([applied]'s [found]), which no copy decision replaces. *)
let copy_prefixes = [| ref None; ref None; ref None |]

let rec below_copy ~route resolved env = function
  | MPfile _ | MPbound _ -> false
  | MPdot (p, _) ->
    let kept = kept_for (for_route copy_prefixes (Some route)) env in
    let copy = match ModPath.Map.find_opt p !kept with
      | Some copy -> copy
      | None ->
        let copy = match declared_context env p with
          | Some (mb, ctx) ->
            (match manifest_application ctx.origin ctx.raw mb with
             | Some me ->
               (match manifest_copy ~route resolved env p mb ctx me with
                | Functor_body _, _ -> true
                | (Module _ | No_body), _ -> false)
             | None -> false)
          | None -> false
        in
        kept := ModPath.Map.add p copy !kept;
        copy
    in
    copy || below_copy ~route resolved env p

(* [resolve]'s answer where no implementation leads to [mp], with the steps
   it took. A module that the type of a declared module writes as an
   application the kernel does not check ([manifest_application]) binds no
   implementation of the type, so where that application reaches a
   functor's body, the body is read as a copy whose text is the type: the
   report names each parameter the type declares, as for a type's text,
   beside what the body reaches, as Print Assumptions reads the
   application. Any other answer, a module as through an identity functor,
   leaves [mp] read in the type alone: [Module_reading] would strengthen
   that module into [mp] and so drop the parameters. Strictly below such a
   copy, the module that its body gives at [mp], of any kind and at any
   depth, is read as [reached] reads an implementation's, so that what it
   reaches adds its reach beside the copy's parameter, which
   [Module_reading.copied_field] names. Each is read in a walk of its own
   so that an answer it drops charges [mp]'s walk nothing. *)
let manifest_body ~route resolved env mp =
  match declared_context env mp with
  | None -> None
  | Some (mb, ctx) ->
    match manifest_application ctx.origin ctx.raw mb with
    | Some me -> Some (manifest_copy ~route resolved env mp mb ctx me)
    | None when trusted ctx.origin && below_copy ~route resolved env mp ->
      let w = fresh_walk ~read_declared:true ~route ~resolved env in
      start_reading w mp;
      (match reached resolved w mp ctx mb with
       | Module _ as r -> Some (r, w.steps)
       | Functor_body b -> Some (Functor_body { b with origin = Hidden }, w.steps)
       | No_body -> None)
    | None -> None

let resolve ~route resolved env mp =
  let w = fresh_walk ~read_declared:true ~route ~resolved env in
  let answer, manifest_steps =
    match module_at w mp with
    | None ->
      (match manifest_body ~route resolved env mp with
       | Some (r, steps) -> r, steps
       | None -> No_body, 0)
    | Some (mb, ctx) -> start_reading w mp; reached resolved w mp ctx mb, 0
  in
  (* a walk that followed only aliases at the roots of libraries, asked the
     caller nothing and met no stop keeps where their chain ends
     ([alias_ends]) *)
  if pristine w then begin
    let kept = kept_for (for_route alias_ends (Some route)) env in
    List.iter (fun q -> kept := ModPath.Map.add q answer !kept) w.links
  end;
  answer, w.steps + manifest_steps

type 'a implementation = {
  struc : 'a;
  inside : ModPath.t list;
  arguments : ModPath.t list;
  origin : origin;
}

let no_implementation = { struc = None; inside = []; arguments = []; origin = Text }

(* What [fields_in_implementation] reads at [mp], where it reads that
   inside an application ([depth]): the structure it reads, or, for an
   application of a functor that has no body, that functor's result type
   ([unread]), with its substitution. Beside it, at every depth, the
   modules whose implementation the terms of what it reads were typed
   inside: where it reads an implementation, the module declaring that
   structure, [raw], where the walk finds it declared through aliases, and,
   inside an application, [inside], with [raw] as denoted where it is read
   and as declared; outside every application, the outermost module below
   the root that is or encloses [raw]; none where it reads no
   implementation. Last, inside an application, each argument bound to a
   non-functor parameter that what it reads was typed against ([params]),
   as denoted where it is read. The origin of what it reads, a functor's
   result type being its declared type's ([Declared]). Nothing where what
   it reads there has the origin [Text]: a type's text stands for no
   implementation. Its walk takes the caller's copy decisions
   ([resolved]), as [resolve]'s does. *)
let implementation ~route resolved env mp =
  let fields =
    fields_in_implementation (fresh_walk ~read_declared:true ~route ~resolved env) mp
  in
  let ctx = fields.ctx in
  match ctx.origin with
  | Text -> no_implementation
  | Implementation | Declared | Hidden ->
    if ctx.depth > 0 then
      let declaring, origin =
        if fields.implemented then
          [Mod_subst.subst_mp ctx.subst ctx.raw; Mod_subst.subst_mp ctx.declared ctx.raw], ctx.origin
        else [], beneath ctx.origin Declared
      in
      { struc = Some (fields.struc, ctx.subst); inside = declaring @ ctx.inside;
        arguments = ctx.params; origin }
    else if fields.implemented then
      { no_implementation with inside = ctx.raw :: Option.List.cons (outermost ctx.raw) [];
                               origin = ctx.origin }
    else no_implementation

type declared = Structure | Sealed | Alias of ModPath.t | Expression | Absent

(* How the implementation that declares the module at [mp] declares it,
   as the walk finds it ([module_at]): an alias only where it leads, for a
   reading whose statement's r-same flag is [route] ([leads]); one that
   does not is a sealed owner of its type, as its own entry stands. *)
let declared ~route env mp =
  match module_at (fresh_walk ~read_declared:true env) mp with
  | None -> Absent
  | Some (mb, ctx) ->
    (match mod_type mb, read_entry mb with
     | NoFunctor _, (Plain _ | Declared_module) -> Structure
     | NoFunctor _, Ascribed _ -> Sealed
     | NoFunctor _, Expr (MENoFunctor (MEident target)) ->
       if leads ~route ctx.origin ctx.raw mb then Alias (Mod_subst.subst_mp ctx.subst target)
       else Sealed
     | NoFunctor _, Expr _ | MoreFunctor _, _ -> Expression)
  | exception Stop _ -> Absent

(* A module a loaded library stores, read from the environment or from a
   stored entry, never one a reading built (mod_impl.mli). *)
type stored = module_body

let stored_in_env env mp = Environ.lookup_module mp env

(* The modules of the structure [struc] by label, the first of a label where
   it repeats one, as [Field_index.index_fields] keeps it. *)
let modules_of struc =
  List.fold_left (fun modules (lab, field) -> match field with
      | SFBmodule mb -> add_first lab mb modules
      | SFBconst _ | SFBmind _ | SFBrules _ | SFBmodtype _ -> modules)
    Id.Map.empty struc

(* [Earlier]'s base reading, which takes no origin (mod_impl.mli): a sealed
   structure's body, whatever entry holds it. *)
let stored_modules mb = match read_entry mb with
  | Ascribed body -> modules_of body
  | Expr _ | Plain _ | Declared_module -> modules_of (functor_result (mod_type mb))

let stored_type_modules mb = modules_of (functor_result (mod_type mb))

(* The module the walk reads at [mp], in a walk of its own (mod_impl.mli
   states the answer): [module_at]'s, else the one the type of a declared
   module gives there ([declared_at]), each with the [frame] of the
   context it is read in; a stop of the walk finds none. *)
let node env mp =
  let w = fresh_walk ~read_declared:true env in
  let found =
    try match module_at w mp with
      | Some _ as found -> found
      | None -> declared_at ~for_functor:false w mp
    with Stop _ -> None
  in
  Option.map (fun (mb, ctx) -> mb, ctx.frame) found

(* The module that the type of a declared module gives at [mp], where the
   walk reaches that declared module through an implementation it read,
   such as [Outer.D.Sub.In] with [Outer : OuterT] whose implementation
   writes [Declare Module D : DT]: that type is the declared module's own
   type ([Declared]), while the environment holds [OuterT]'s text there.
   The alias or the application that type writes is read on as the walk
   reads it. Its entry, under the substitution of the structure that
   declares it, and its origin, in a walk of its own; [None] where the walk
   finds none there or stops. Kept substituted, once for the environment:
   the closure asks it again for each constant of the module, and
   substituting the whole module each time would make that quadratic in
   the module's fields. *)
let declared_entries = ref None

let declared_entry env mp =
  let kept = kept_for declared_entries env in
  match ModPath.Map.find_opt mp !kept with
  | Some found -> found
  | None ->
    let found = Option.map (fun (mb, ctx) ->
        Mod_declarations.subst_module Mod_declarations.subst_dom_codom ctx.subst mp mb, ctx.origin)
        (declared_context env mp)
    in
    kept := ModPath.Map.add mp found !kept;
    found

(* The module the environment holds at [mp], with its origin, for a reading
   that finds it in no fields it read: [environment_origin]'s origin and,
   where that is the kernel's own text of a seal, the module that a declared
   module's own type gives there ([declared_entry]), if [admitted ()] lets
   the reading walk to it. Raises [Not_found] where the environment holds
   none. *)
let environment_entry env mp ~admitted =
  let mb = Environ.lookup_module mp env in
  match environment_origin env mp with
  | Text when admitted () ->
    (match declared_entry env mp with
     | Some found -> found
     | None -> mb, Text)
  | origin -> mb, origin

(* The -o summary's walk, kept for the last environment it asked about. *)
let summary = ref None

let summary_walk env =
  match !summary with
  | Some w when w.env == env -> w
  | Some _ | None ->
    let w = fresh_walk env in
    summary := Some w;
    w

let defines_constant env kn =
  let w = summary_walk env in
  w.reading <- ModPath.Set.empty;
  refuse_summary (fun () ->
      let mp, lab = KerName.repr (Constant.user kn) in
      match Id.Map.find_opt lab (fields_in_implementation w mp).constants with
      | Some has_body -> has_body
      | None -> false)

(* Every constant without a body in the implementation of [mp], and in the
   modules under it, named under [mp], in the order the structures declare
   them: what the environment fold lists for a module it holds, for one
   whose implementation it does not hold. [mb] is the module the walk of
   [Mod_checking] recorded at [mp]. A module under it is read as it is
   implemented: a plain or sealed structure for what it declares, an
   application for its functor's body, a declared module for its type,
   whose parameters are what Print Assumptions names. An alias is not read:
   what it names is declared, and listed, where its target is. A functor is
   not read either: its fields are reached through its applications. The
   walk reads every module through [fields_in_implementation], so it reads a
   body exactly where [defines_constant] may drop a name for it.

   An application of a functor that has no body, declared with
   [Declare Module] or one no implementation leads to, such as a functor a
   declared module's type declares, and an application a module type
   declares, as under a [Declare Module], are listed by their types instead:
   the constants without a body in the type the application has, which is
   the functor's result type bound to its arguments, or the type an
   ascription gives it, and in the result type of each functor the walk
   followed to it. No body hides an axiom behind those types there, and
   they list every parameter they declare: more names than Print
   Assumptions prints, which fails closed. Where the walk stops before it
   reads a body that exists, the summary is refused instead
   ([refuse_summary]), since those types need not name the axioms that body
   declares. *)
let application_axioms env mp mb =
  let w = summary_walk env in
  w.reading <- ModPath.Set.empty;
  let bodyless mp acc lab cb =
    if Declareops.constant_has_body cb then acc else Constant.make2 mp lab :: acc
  in
  let rec structure acc mp (fields : fields) = List.fold_left (field mp) acc fields.struc
  and field mp acc (lab, sfb) = match sfb with
    | SFBconst cb -> bodyless mp acc lab cb
    | SFBmodule msb -> module_ acc (MPdot (mp, lab)) msb
    | SFBmind _ | SFBrules _ | SFBmodtype _ -> acc
  and module_ acc mp mb =
    match mod_type mb, read_entry mb with
    | MoreFunctor _, _ | NoFunctor _, Expr (MENoFunctor (MEident _)) -> acc
    | NoFunctor struc, Declared_module -> declared acc mp struc
    | NoFunctor struc, Expr _ ->
      let fields = fields_in_implementation w mp in
      if fields.implemented then structure acc mp fields
      else List.fold_left (fun acc struc -> declared acc mp struc) acc (struc :: fields.types)
    | NoFunctor _, (Ascribed _ | Plain _) -> structure acc mp (fields_in_implementation w mp)
  and declared acc mp struc =
    List.fold_left (fun acc (lab, sfb) -> match sfb with
        | SFBconst cb -> bodyless mp acc lab cb
        | SFBmodule msb ->
          (match mod_type msb with
           | NoFunctor struc -> declared acc (MPdot (mp, lab)) struc
           | MoreFunctor _ -> acc)
        | SFBmind _ | SFBrules _ | SFBmodtype _ -> acc)
      acc struc
  in
  refuse_summary (fun () -> List.rev (module_ [] mp mb))

(* With [-d checker-summary], how many steps ([max_steps]) the summary's walk
   took for the environment. *)
let debug = CDebug.create ~name:"checker-summary" ()

let debug_counts env =
  debug (fun () ->
      Pp.(str "steps: " ++ int (summary_walk env).steps ++ str " of at most " ++ int max_steps))
