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

(* Where a structure is read. It was declared at the path [raw]; [subst] maps
   the module paths it mentions to the ones they denote where it is read: for
   a functor's body read through an application, the functor's path to the
   application's and each parameter to its argument, and for a module that
   is not a functor read as the implementation of an application that
   reaches it, such as the argument of an identity functor, that module's
   path to the application's. [declared] is [subst] without the latter
   renamings: it maps [raw] to the path at which the structure is declared,
   as denoted where it is read. [depth] counts the applications it is read
   inside of. [inside] lists, for a structure read inside an application,
   the modules whose implementation its terms were typed inside, each with
   the modules below it, as denoted where it is read: the application,
   which stands for the functor's body or for the module the application
   reaches, the outermost module below the root that encloses the
   declaration of that functor or module ([outermost_enclosing]), and
   those of the structure that declares it, read where it is, since its
   terms were typed inside those too; outside every application it is
   empty. [params] lists, for a structure read inside an application, the
   argument bound to each non-functor parameter of each functor whose body
   or result type it is read in, as denoted where it is read; outside every
   application it is empty. *)
type context = {
  raw : ModPath.t;
  subst : Mod_subst.substitution;
  declared : Mod_subst.substitution;
  depth : int;
  inside : ModPath.t list;
  params : ModPath.t list;
}

let root_context mp =
  { raw = mp; subst = Mod_subst.empty_subst; declared = Mod_subst.empty_subst; depth = 0;
    inside = []; params = [] }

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
  ctx = root_context ModPath.dummy;
  implemented = false;
  types = [];
}

let fields_of_structure ctx struc =
  let add fields (lab, field) = match field with
    | SFBconst cb ->
      { fields with
        constants = Id.Map.add lab (Declareops.constant_has_body cb) fields.constants }
    | SFBmodule msb -> { fields with modules = Id.Map.add lab msb fields.modules }
    | SFBmind _ | SFBrules _ | SFBmodtype _ -> fields
  in
  List.fold_left add { no_fields with struc; ctx; implemented = true } struc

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

(* The body of a functor expression, below its [MEMoreFunctor] parameters. *)
let rec strip_functor = function
  | MEMoreFunctor fe -> strip_functor fe
  | MENoFunctor me -> me

(* [subst] with the parameter [mbid] bound to the argument [arg]. *)
let bind_param subst mbid arg =
  Mod_subst.add_mbid mbid arg (Mod_subst.empty_delta_resolver arg) subst

(* [subst] extended with each parameter of the functor type [sign] bound to
   the argument at its place, if [args] are exactly as many. *)
let rec bind subst sign args = match sign, args with
  | NoFunctor _, [] -> Some subst
  | MoreFunctor (mbid, _, sign), arg :: args -> bind (bind_param subst mbid arg) sign args
  | NoFunctor _, _ :: _ | MoreFunctor _, [] -> None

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

let rec functor_result = function
  | NoFunctor struc -> struc
  | MoreFunctor (_, _, sign) -> functor_result sign

(* One walk of the module implementations of an environment. Each module
   path is read once in a walk: the summary asks about every constant it
   would print and about every module on the way to one, and an alias chain
   asks for the same structure again at each of its links. A path no
   implementation leads to is kept as the empty record, which answers for
   every label as a structure without that label does. [steps] counts the
   steps the walk has taken ([max_steps] below says what a step is).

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
   the libraries ([library_fields]). *)
type walk = {
  env : Environ.env;
  (* whether [applied] reads a module the walk does not find from a declared
     module's type or the environment: the statement report's and
     [-compare]'s walk does; [-o]'s summary walk does not, so [-o] answers
     [unread] there and refuses as an unread application refuses *)
  read_declared : bool;
  mutable read : fields ModPath.Map.t;
  mutable steps : int;
  mutable reading : ModPath.Set.t;
}

let fresh_walk ?(read_declared = false) env =
  { env; read_declared; read = ModPath.Map.empty; steps = 0; reading = ModPath.Set.empty }

let start_reading w mp = w.reading <- ModPath.Set.add mp w.reading

let keep_fields w paths fields =
  w.read <- List.fold_left (fun read mp -> ModPath.Map.add mp fields read) w.read paths;
  w.reading <- List.fold_left (fun s mp -> ModPath.Set.remove mp s) w.reading paths;
  fields

(* The fields of the library at [mp], a path [MPfile], kept once for the
   environment they are read in, compared by identity: a library is a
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
  let kept = match !libraries with
    | Some (env', kept) when env' == env -> kept
    | Some _ | None ->
      let kept = ref ModPath.Map.empty in
      libraries := Some (env, kept);
      kept
  in
  match ModPath.Map.find_opt mp !kept with
  | Some fields -> Some fields
  | None ->
    let struc = match lookup_module env mp with
      | Some mb ->
        (match mod_type mb, mod_expr mb with
         | NoFunctor _, Struct (_, struc) | NoFunctor struc, FullStruct -> Some struc
         | (NoFunctor _ | MoreFunctor _), (Struct _ | FullStruct | Algebraic _ | Abstract) -> None)
      | None -> None
    in
    Option.map (fun struc ->
        let fields = fields_of_structure (root_context mp) struc in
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

type resolution =
  | Module of ModPath.t
  | Functor_body of {
      structure : structure_body;
      subst : Mod_subst.substitution;
      (* where the functor this body reaches is a copy of a sealed module's
         type, that type's text, the result type the environment holds for
         the functor: see [copy_verdict] *)
      copy : structure_body option;
    }
  | No_body

(* What a walk reads an application for: the -o summary for the fields of
   the module the application implements, [resolve] for what the
   application reaches. *)
type _ reading =
  | Fields : fields reading
  | Resolution : resolution reading

(* With [-d statement-report-walk], the resolution walk prints a line for
   each module path it resolves and, below, one for each application it
   reads: whether that application's functor is a copy of a sealed module's
   type, and why. Each line is printed whole, with its tag once, as
   [Module_reading.resolution] prints its own: the flag alone is used. *)
let walk_debug_flag, _ = CDebug.create_full ~name:"statement-report-walk" ()

(* The nearest module at or above [mp] whose entry in [env] is not a
   structure with no type of its own ([FullStruct]), with that entry: [None]
   where every entry up to the root is one, or the environment holds none. *)
let rec typed_entry env mp =
  match lookup_module env mp with
  | None -> None
  | Some mb ->
    match mod_expr mb with
    | FullStruct ->
      (match mp with
       | MPdot (enclosing, _) -> typed_entry env enclosing
       | MPfile _ | MPbound _ -> None)
    | (Struct _ | Abstract | Algebraic _) as impl -> Some (mp, impl)

(* A functor the walk resolves to, at [fr], is a copy of a sealed module's
   type when the environment holds it with no body ([MoreFunctor],
   [Abstract]) under a module that only a type declares: a submodule that a
   sealed owner's type declares, such as [O.Sub] with [O : U] sealed and [U]
   declaring [Sub] and its functor [FF]. Whether only a type declares that
   submodule is read from the environment's entries along [fr], whatever
   constructor the type's text used: the enclosing module's entry is a
   declared module's ([Abstract], [Declare Module Sub : US.] in [U]), or a
   structure with no type of its own ([FullStruct]) whose nearest enclosing
   entry that is not one is a sealed module holding an implementation
   ([Struct]), a declared module ([Abstract]) or an expression
   ([Algebraic]), whose type's text holds that structure ([Module Sub. ...
   End Sub.] in [U]). The environment holds each module below a module as
   that module's type gives it (Modops.add_module), and the kernel gives a
   module with no type of its own, and a library, the entry [FullStruct]
   (Mod_typing.finalize_module_alg, Safe_typing.export), as the entries that
   rocqchk reads along each path of a library holding each form show: so a
   chain of [FullStruct] entries up to the library holds no seal, and its
   functor is no copy. The walk reaches a body for an application of a copy
   through the owner's hidden implementation, while the kernel's term rests
   on the type's text: the closure names each field that text leaves without
   a body as an assumption wherever it reads that field in an application of
   the copy ([Module_reading.copied_field]), beside what the implementation
   reaches. The verdict of a copy is that text, the result type the
   environment holds for the functor. [fr] is the functor's resolved path,
   canonical through aliases, identity applications and an [Include] of the
   owner, whose submodules the kernel makes aliases of the owner's, so every
   such route to the functor gets the same verdict. Not a copy: a functor the
   environment holds with a body (its owner is not sealed); one declared
   directly in a sealed module whose implementation the environment holds,
   or in an expression (the enclosing entry is that module's own, as row
   F29's [Ps.F] is); one under structures with no type of their own up to
   the library; and one the environment holds nothing at, such as a functor
   that a seal hides in its owner's implementation ([Module R := Hid.FF Z]
   inside a sealed [Oh] whose type hides [Hid]). Where the environment holds
   the applied functor only by a type, with no link to an implementation, as
   an [Include] of a bare functor leaves it ([Module N. Include O.Sub. End
   N.], or an [Include] after an identity application or a typed
   parameter), the walk reads no body at all, and the field is named in
   every variant, sealed owner or not, as Print Assumptions names it: an
   answer through such a route is refused though its proof rests on no
   axiom, where the owner is not sealed and where the functor is declared
   directly in a sealed module whose implementation the environment holds.
   The verdict comes with its reason, for the debug line. *)
let copy_verdict env fr =
  let not_a_copy why = None, (fun () -> "not a copy: " ^ why ()) in
  let functor_ = ModPath.to_string fr in
  match fr with
  | MPfile _ | MPbound _ -> not_a_copy (fun () -> functor_ ^ " is not a submodule")
  | MPdot (encl, _) ->
    match lookup_module env fr with
    | None ->
      not_a_copy (fun () -> "the environment holds no module at the functor " ^ functor_)
    | Some mb ->
      match mod_type mb, mod_expr mb with
      | (MoreFunctor _ as sign), Abstract ->
        let copy owner =
          Some (functor_result sign), (fun () ->
              "a copy: the functor " ^ functor_ ^ " is held without a body, under "
              ^ ModPath.to_string encl ^ owner ())
        in
        (match typed_entry env encl with
         | Some (m, Abstract) when ModPath.equal m encl ->
           copy (fun () -> " which the environment declares only by a type")
         | Some (m, (Struct _ | Algebraic _)) when ModPath.equal m encl ->
           not_a_copy (fun () ->
               "the functor " ^ functor_ ^ " is declared directly in a sealed module whose \
                                            implementation the environment holds")
         | Some (owner, _) ->
           copy (fun () -> ", a structure that the type of " ^ ModPath.to_string owner ^ " writes")
         | None ->
           not_a_copy (fun () ->
               "the functor " ^ functor_ ^ " is declared in structures with no type of their \
                                            own, up to its library"))
      | (MoreFunctor _ | NoFunctor _), (Abstract | Struct _ | FullStruct | Algebraic _) ->
        not_a_copy (fun () ->
            "the functor " ^ functor_ ^ " has a body in the environment (its owner is not sealed)")

(* The body [struc] of the functor an application [app] reaches, read in
   [ctx] ([instantiate]), with the resolved functor at [fr]. For the
   resolution walk the answer carries the copied type's text where that
   functor is a copy of a sealed module's type ([copy_verdict]); the debug
   line names the application, the functor and the reason. *)
let body : type a. a reading -> w:walk -> app:ModPath.t -> fr:ModPath.t ->
  context -> structure_body -> a =
  fun reading ~w ~app ~fr ctx struc -> match reading with
    | Fields -> fields_of_structure ctx struc
    | Resolution ->
      let copy, reason = copy_verdict w.env fr in
      if CDebug.get_flag walk_debug_flag then
        Feedback.msg_debug
          (Pp.str ("[statement-report-walk] application " ^ ModPath.to_string app ^ ": "
                   ^ reason ()));
      Functor_body { structure = struc; subst = ctx.subst; copy }

(* An application of a functor that has no body ([applied]): [struc] is
   the result type of the module applied, as the comment of [fields] says,
   [ctx] the context it is read in as the application's, and [types] the
   result types that the -o summary lists: those of the functors followed
   to it, and the module applied's own where the walk finds it declared
   with no body. *)
let unread : type a. a reading -> context -> structure_body -> structure_body list -> a =
  fun reading ctx struc types -> match reading with
    | Fields -> { no_fields with struc; ctx; types }
    | Resolution -> No_body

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
   [None] where [args] do not fit [sign]. *)
let application_context app site ctx sign args =
  let rec arguments sign args = match sign, args with
    | MoreFunctor (_, mtb, sign), arg :: args ->
      (match mod_type mtb with
       | NoFunctor _ -> arg :: arguments sign args
       | MoreFunctor _ -> arguments sign args)
    | (NoFunctor _ | MoreFunctor _), _ -> []
  in
  Option.map (fun subst ->
      let subst = Mod_subst.add_mp ctx.raw app (Mod_subst.empty_delta_resolver app) subst in
      let declared = match sign with
        | NoFunctor _ -> ctx.declared
        | MoreFunctor _ -> subst
      in
      let declared_path = Mod_subst.subst_mp ctx.declared ctx.raw in
      let enclosing = Option.map (Mod_subst.subst_mp subst) (outermost_enclosing declared_path) in
      let reached = match sign with
        | NoFunctor _ -> [declared_path]
        | MoreFunctor _ -> []
      in
      let inside = app :: reached @ Option.List.cons enclosing ctx.inside in
      { raw = ctx.raw; subst; declared; depth = site.depth + 1; inside;
        params = arguments sign args @ ctx.params })
    (bind ctx.subst sign args)

(* [application_context], where the walk stops at the depth bound above and
   where [args] do not fit [sign]. The stop names the functor by the path
   it has where it is read. *)
let instantiate w app site ctx sign args =
  let stop why = refuse w (pr_application app (Mod_subst.subst_mp ctx.subst ctx.raw) args) why in
  if site.depth >= max_depth then
    stop Pp.(str "which is read inside " ++ int max_depth
             ++ str " nested applications, the most it reads")
  else
    match application_context app site ctx sign args with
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

(* An alias is followed as a loop, over the paths read so far, and not as a
   call: a chain of them is as long as a library cares to make it, and each
   of its links is given the fields the chain ends at. A link whose target
   lies under a module that is itself read through another alias is the one
   case that keeps a frame, since that module is read first; the modules such
   a chain needs are nested as deeply as the chain is long, and both the
   import of a library and the check of one recurse once per level of
   nesting, so this walk runs out of stack no sooner than they do. Every path
   of [read] is in [reading]; a target that already is closes a cycle, a
   stop. [read] is never empty, and its first path is the module [mb] is.
   [ctx] is where the structure that declares [mb] is read. *)
let rec read_module w read ctx mb =
  match mod_type mb, mod_expr mb with
  | MoreFunctor _, _ ->
    (* A functor: its fields are a functor body's, which no name of this
       walk reaches but through an application. *)
    keep_fields w read no_fields
  | NoFunctor _, Algebraic (MENoFunctor (MEident target)) ->
    (* [Module M := N] and [Module M : T := N]: N is the implementation. *)
    let target = alias_target w w.reading (List.hd read) ctx target in
    (match ModPath.Map.find_opt target w.read with
     | Some fields -> keep_fields w read fields
     | None ->
       match module_at w target with
       | None -> keep_fields w read no_fields
       | Some (mb, ctx) ->
         start_reading w target; read_module w (target :: read) ctx mb)
  | NoFunctor _, Algebraic (MENoFunctor (MEapply _ as me)) ->
    (* [Module R := F A] and [Module R : T := F A]: F's body, instantiated. *)
    keep_fields w read (applied Fields w (List.hd read) ctx ctx [] me [])
  | NoFunctor _, Algebraic (MENoFunctor (MEwith _) | MEMoreFunctor _) ->
    not_a_functor w (List.hd read)
  | NoFunctor _, Struct (_, struc) ->
    keep_fields w read (fields_of_structure ctx struc)
  | NoFunctor struc, FullStruct ->
    (* [Module M. ... End M]: the type is the implementation. *)
    keep_fields w read (fields_of_structure ctx struc)
  | NoFunctor _, Abstract ->
    (* [Declare Module M : T]: no implementation at all. *)
    keep_fields w read no_fields

(* What the application [me] of the module [app] reaches: the body of the
   functor [me] applies, to [me]'s arguments and then to [args], with the
   functor's path mapped to [app]'s and each of its parameters to its
   argument ([body]). [ctx] gives the paths [me] names, and [site] is where
   [app] is read. An alias of a functor, a functor that is a partial
   application, and a functor an expression defines over parameters of its
   own, [Module G (X : S) := E], are followed to the functor they name, as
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
   a sealing type hides the module; else the type the environment holds for
   it, as [fields_of_mb] in vernac/assumptions.ml reads a declared module
   from its type. The walk reads a module it does not find this way, from a
   declared module's type or the environment, only in the statement report's
   and [-compare]'s walk ([read_declared]); [-o]'s summary walk answers
   [unread] there and does not read that type. A functor that
   such a type, or the environment, declares
   with a body or an expression, such as [Module G := F] in a declared
   module's type, is read as one the walk finds is ([functor_at]): its
   body, or the functor its expression names, followed in turn, as
   [fields_of_mb] in vernac/assumptions.ml reads it, with the walk's
   bounds and stops. [outer] holds the result type of each functor followed
   so far, the innermost first; for a functor with no body, the -o
   summary's record carries them, for the listing, with the functor's own
   result type where the walk finds the functor.
   [resolve] stops at the first module that is not a functor that the
   expression names with no argument left for it, such as the argument of
   an identity functor, and answers that module, whether an implementation
   leads to it or not; the -o summary reads on through its
   implementation. *)
and applied : type a. a reading -> walk -> ModPath.t -> context -> context ->
  structure_body list -> (Constr.t * UVars.AbstractContext.t option) module_alg_expr ->
  ModPath.t list -> a =
  fun reading w app site ctx outer me args ->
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
          Option.default no_fields.ctx (application_context app site ctx sign args)
        | NoFunctor _ -> no_fields.ctx
      in
      unread reading ctx (functor_result sign) types
    in
    (* [f], of type [sign], declared where [ctx] says as [impl] gives it. *)
    let functor_at ctx sign =
      let read_body struc' =
        body reading ~w ~app ~fr:(Mod_subst.subst_mp ctx.declared ctx.raw)
          (instantiate w app site ctx sign args) struc'
      in
      function
      | Struct (_, struc) -> read_body struc
      | FullStruct -> read_body (functor_result sign)
      | Abstract -> no_body ctx sign (functor_result sign :: outer)
      | Algebraic fe ->
        (* [bind_expression] gives [MENoFunctor me] back as [me], with
           [ctx]'s substitution and [args] unchanged. *)
        match bind_expression ctx.subst sign fe args with
        | None ->
          refuse w (pr_application app f args)
            (Pp.str "whose arguments do not fit the parameters that the \
                     expression defining its functor binds")
        | Some (subst, me, args) ->
          applied reading w app site { ctx with subst } (functor_result sign :: outer) me args
    in
    match module_at w f with
    | None ->
      (match reading, args with
       | Resolution, [] -> Module f
       | _, _ when not w.read_declared ->
         (* the statement report's and [-compare]'s walk reads a module the
            walk does not find from a declared module's type or the
            environment ([read_declared]); [-o]'s summary walk does not, and
            answers [unread] *)
         unread reading no_fields.ctx [] outer
       | _, _ ->
         let declared = match declared_at w f with
           | Some _ as found -> found
           | None -> Option.map (fun mb -> mb, root_context f) (lookup_module w.env f)
         in
         (* the type of a functor the walk does not find is read, not listed *)
         match Option.map (fun (mb, ctx) -> mod_type mb, mod_expr mb, ctx) declared with
         | Some ((MoreFunctor _ as sign), Abstract, ctx) -> no_body ctx sign outer
         | Some ((MoreFunctor _ as sign), impl, ctx) -> functor_at ctx sign impl
         | Some (NoFunctor _, _, _) | None -> unread reading no_fields.ctx [] outer)
    | Some (mb, ctx) ->
      match reading, mod_type mb, args with
      | Resolution, NoFunctor _, [] -> Module f
      | _, sign, _ -> functor_at ctx sign (mod_expr mb)

(* A path's own root is the only module read from the environment. Under it,
   each module is the one its enclosing implementation declares, and a label
   that implementation does not declare is read no further: what the
   environment holds under such a name came from a type, which says nothing
   about what an implementation binds. The module comes with the context of
   the structure that declares it. *)
and module_at w mp =
  match mp with
  | MPfile _ | MPbound _ ->
    Option.map (fun mb -> mb, root_context mp) (lookup_module w.env mp)
  | MPdot (enclosing, lab) -> member (fields_in_implementation w enclosing) lab

(* The module at [mp] where [module_at] finds none, below a module declared
   with no implementation that the walk finds: the module that declared
   module's type declares at [mp], in the context of that declared module,
   which the walk reads from the implementation that declares it, such as a
   sealed module or a functor's body. Below it, a module that type defines
   as an unsealed structure, [Module E. ... End E.], is read as that type
   is, and a sealed one, [Module E : ET. ... End E.], is not; one that type
   defines as an alias, [Module E := X], is read where the alias leads,
   and an alias whose target the reading already followed closes a cycle,
   a stop; and one
   that type defines as an application, [Module E := Mk X], is read as the
   walk reads an application ([applied]), with its bounds and stops: it is
   followed where the application's functor has a body or an expression, and
   not where it applies a functor declared with no body (directly or through
   an expression) or reaches a module the walk finds in no implementation,
   such as a declared module or one below it ([applied Fields] then
   returns [unread], whose [modules] map is empty, whereas [fields_of_mb] in
   vernac/assumptions.ml also reads the declared type there). *)
and declared_at w mp = declared_below w ModPath.Set.empty mp

and declared_below w followed mp =
  match mp with
  | MPfile _ | MPbound _ -> None
  | MPdot (enclosing, lab) ->
    let at followed mp = match module_at w mp with
      | Some _ as found -> found
      | None -> declared_below w followed mp
    in
    Option.bind (at followed enclosing) (fun (mb, ctx) -> match mod_type mb, mod_expr mb with
        | NoFunctor struc, (Abstract | FullStruct) -> member (fields_of_structure ctx struc) lab
        | NoFunctor _, Algebraic (MENoFunctor (MEident target)) ->
          let target = alias_target w followed enclosing ctx target in
          at (ModPath.Set.add target followed) (MPdot (target, lab))
        | NoFunctor _, Algebraic (MENoFunctor (MEapply _ as me)) ->
          member (applied Fields w enclosing ctx ctx [] me []) lab
        | NoFunctor _, (Algebraic _ | Struct _) | MoreFunctor _, _ -> None)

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
        | Some (mb, ctx) -> start_reading w mp; read_module w [mp] ctx mb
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
   the one declared at that path, as denoted
   where it is read, before the renaming of a module that is not a functor
   to an application that reaches it ([context]): the walk read [mp]'s
   enclosing module through an alias or an application, and found, say,
   the submodule of that alias's target, or of the module an identity
   functor is applied to. *)
let rec reached w mp ctx mb =
  match mod_type mb, mod_expr mb with
  | MoreFunctor _, _ -> No_body
  | NoFunctor _, Algebraic (MENoFunctor (MEident target)) ->
    let target = alias_target w w.reading mp ctx target in
    (match module_at w target with
     | None -> Module target
     | Some (mb, ctx) ->
       match mod_type mb, mod_expr mb with
       | NoFunctor _, Algebraic (MENoFunctor (MEident _)) ->
         start_reading w target; reached w target ctx mb
       | MoreFunctor _, _ -> No_body
       | NoFunctor _, (Algebraic _ | Struct _ | FullStruct | Abstract) -> Module target)
  | NoFunctor _, Algebraic (MENoFunctor (MEapply _ as me)) ->
    let r = applied Resolution w mp ctx ctx [] me [] in
    (match r with
     | Module f -> Option.iter (fun (mb, ctx) -> read_reached w f ctx mb) (module_at w f)
     | Functor_body _ | No_body -> ());
    r
  | NoFunctor _, Algebraic (MENoFunctor (MEwith _) | MEMoreFunctor _) ->
    not_a_functor w mp
  | NoFunctor struc, (Struct _ | FullStruct | Abstract as impl) ->
    let at = Mod_subst.subst_mp ctx.declared ctx.raw in
    if not (ModPath.equal at mp) then Module at
    else
      match impl with
      | Struct (_, impl) when ctx.depth > 0 ->
        Functor_body { structure = impl; subst = ctx.subst; copy = None }
      | FullStruct when ctx.depth > 0 ->
        Functor_body { structure = struc; subst = ctx.subst; copy = None }
      | Struct _ | FullStruct | Abstract | Algebraic _ -> No_body

(* After [applied] answers [Module f], [f] being the first module that is
   not a functor that an application reaches with no argument left for it,
   and [mb] the module the walk finds at [f], [f]'s own expression, an alias
   or an application, is read in the same walk, which answers nothing more
   but stops where it stops: a module that the walk is already reading,
   such as [R] in [R := Id R] or in [R := Id S] with [S := Id R], closes a
   cycle, a stop. *)
and read_reached w f ctx mb =
  if ModPath.Set.mem f w.reading then
    refuse w Pp.(str "the module " ++ ModPath.print f)
      (Pp.str "which an application reaches while it reads it: the \
               implementations form a cycle")
  else
    match mod_expr mb with
    | Algebraic (MENoFunctor (MEident _ | MEapply _)) ->
      start_reading w f; ignore (reached w f ctx mb : resolution)
    | Algebraic (MENoFunctor (MEwith _) | MEMoreFunctor _) | Struct _ | FullStruct | Abstract -> ()

let resolve env mp =
  let w = fresh_walk ~read_declared:true env in
  let answer =
    match module_at w mp with
    | None -> No_body
    | Some (mb, ctx) -> start_reading w mp; reached w mp ctx mb
  in
  answer, w.steps

type 'a implementation = {
  struc : 'a;
  inside : ModPath.t list;
  arguments : ModPath.t list;
}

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
   as denoted where it is read. *)
let implementation env mp =
  let fields = fields_in_implementation (fresh_walk ~read_declared:true env) mp in
  let ctx = fields.ctx in
  if ctx.depth > 0 then
    let declaring =
      if fields.implemented then
        [Mod_subst.subst_mp ctx.subst ctx.raw; Mod_subst.subst_mp ctx.declared ctx.raw]
      else []
    in
    { struc = Some (fields.struc, ctx.subst); inside = declaring @ ctx.inside;
      arguments = ctx.params }
  else if fields.implemented then
    { struc = None; inside = ctx.raw :: Option.List.cons (outermost ctx.raw) [];
      arguments = [] }
  else { struc = None; inside = []; arguments = [] }

type declared = Structure | Sealed | Alias of ModPath.t | Expression | Absent

(* How the implementation that declares the module at [mp] declares it,
   as the walk finds it ([module_at]). *)
let declared env mp =
  match module_at (fresh_walk ~read_declared:true env) mp with
  | None -> Absent
  | Some (mb, ctx) ->
    (match mod_type mb, mod_expr mb with
     | NoFunctor _, (FullStruct | Abstract) -> Structure
     | NoFunctor _, Struct _ -> Sealed
     | NoFunctor _, Algebraic (MENoFunctor (MEident target)) ->
       Alias (Mod_subst.subst_mp ctx.subst target)
     | NoFunctor _, Algebraic _ | MoreFunctor _, _ -> Expression)
  | exception Stop _ -> Absent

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
    match mod_type mb, mod_expr mb with
    | MoreFunctor _, _ | NoFunctor _, Algebraic (MENoFunctor (MEident _)) -> acc
    | NoFunctor struc, Abstract -> declared acc mp struc
    | NoFunctor struc, Algebraic _ ->
      let fields = fields_in_implementation w mp in
      if fields.implemented then structure acc mp fields
      else List.fold_left (fun acc struc -> declared acc mp struc) acc (struc :: fields.types)
    | NoFunctor _, (Struct _ | FullStruct) -> structure acc mp (fields_in_implementation w mp)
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
