#!/usr/bin/env bash

# rocqchk -statement-report and rocqchk -compare read the implementation of a
# sealed functor application: for a statement whose
# closure goes through FThZ := FTh Z, they name the axioms and relaxed typing
# flags that FTh's body reaches, as coqc's Print Assumptions does, not the
# sealed parameter FThZ.q. Where the walk of the module implementations
# (checker/mod_impl.ml) cannot read an implementation, at a bound or at a
# shape only a crafted library holds, the statement names the sealed
# parameter and the report goes on.
#
# The row table below has one line per row:
#
#   row <id> <library> <statement> <decision path> <expected axioms> <expected flags>
#
# with each name as the report prints it, several names separated by commas,
# a flag written <kind>:<object>, and - for none. What a row runs:
#
#   F1 to F35, F37 to F140, F142 to F148, F148b, F149 to F762, F801 to F824,
#   U3 to U9, E1
#       rocqchk -silent -statement-report on the statement alone, at -j 1
#       and at -j 2, each run under timeout 60.
#       A row passes when, at both widths, the run exits 0 and prints
#       exactly one STATEMENT REPORT line and one END STATEMENT REPORT line,
#       the statement's line says not-requested and its counts equal its
#       axiom and flag lines, and those sets equal the table's; and the two
#       widths print the same block, byte for byte, once the lines that
#       begin "Debug: " are left out. An F row that pa_pin (below) does not
#       name also needs Print Assumptions, from the coqc that compiled its
#       fixture (each fixture with a Print Assumptions command sets Printing
#       Fully Qualified), to give the table's sets, as "Closed under the
#       global context" when they are empty. The Print Assumptions line of
#       the F rows pa_pin names and of the U rows must give the answer
#       pinned for the row: Print Assumptions' own answer, which differs
#       from the report's for each F row pa_pin names and for U4, U6, U7
#       and U8, so that a change in either reading shows; the table's sets
#       may name more than that answer, and an axiom or flag under another
#       path, but none of its labels may be missing from them, except on
#       F51, F162 and F376 (pa_bar). A row walk_pin
#       names also needs the walk line (-d statement-report-walk) of the
#       module walk_pin gives it to give the answer and the step count
#       pinned there, and a row app_pin names needs the application line
#       that app_pin gives it, printed whole, its tag once. A row rsame_pin
#       names needs, with -d statement-report-walk, exactly one r-same line
#       of its statement, "r-same <statement>: clear" or "r-same
#       <statement>: set by <module>", as rsame_pin gives it, where <module>
#       is the module that the run's first "base <module>: reads a functor
#       application" line names.
#       F37 to F49, F51 and U4 to U9 (Al.v) read a module that an alias or
#       an identity functor names, which the report reads where it is
#       declared; F39 and F40 do so inside a sealed functor's body, F41 to
#       F46 at a module of an application
#       that a sealed scope hides, F47 at a submodule of a sealed module in
#       the body of an unsealed functor, F48 and F49 inside the body of an
#       application, and F51 at a module of an application whose own type
#       defines its field; F50 (Al.v) reads a constant that the environment
#       defines in a module of an application, and F52 one it defines in
#       the application itself. F53 to F58 (Shapes.v) are the module shapes
#       of applications of
#       functors passed as arguments, partially applied or entered again
#       with their arguments in another order; for F53 Print Assumptions
#       is closed, while the report names
#       T.Shapes.S3.Za.a. F60 and F61 (Eid.v) read the submodule Sub of a
#       sealed identity application of an application, EB : HT := Id B:
#       Sub.x has a body in B's functor body, so the report names no sealed
#       parameter, as Print Assumptions does. F59 (Cap.v) reads, through a
#       sealed alias under no application, the submodule Sub of an
#       application P that F53's swap makes Za: the report names
#       T.Cap.Za.Sub.ax, while Print Assumptions is closed, as on F53. F62
#       and F63 (Deep.v) read, through a sealed
#       alias under no application, a module below an alias of an
#       application (F62: M22.X, M22 := M21) and, one module deeper than
#       F59, P.Sub.Deep (F63): the report names the axiom of the body of the
#       application the alias's path reaches, T.Deep.M21.X.ax and
#       T.Deep.Za.Sub.Deep.ax, while Print Assumptions names it under the
#       alias on F62, T.Deep.C62.ax, as on F37, and is closed on F63, as on
#       F59. F64 to F67 (Sib.v) read, as F60 and F61 do, the submodule Sub
#       of a sealed identity application of an application, where Sub.x
#       reads a sibling of Sub in the functor's body that the sealing type
#       hides: a module Hid whose h rests on an axiom (F64, a sealed Sub;
#       F66, an unsealed one) or on a fixpoint whose guard check is bypassed
#       (F65), or a constant h of the body itself (F67). The report names
#       what h reaches, as Print Assumptions does. F68 to F73 (Hide.v) read
#       the submodule Sub of a sealed identity application of a sealed
#       module, whose implementation defines Sub by an expression naming its
#       sibling M0, which the sealing type hides: an alias (F68, and F72 with
#       a fixpoint whose guard check is bypassed), an identity application
#       (F69), or an application of a sealed or an unsealed functor (F70,
#       F71); F73 is F68 with M0 reading a sibling Hid. The report names
#       what M0 reaches, as Print Assumptions does, except under the alias
#       of F68 and F72, where it names the object under the module the
#       alias names, as on F37. F74 (Hide.v) reads F64's sibling straight
#       through the application, as Bh.Sub.x. F75 to F78 (HidInd.v) read,
#       as F64 to F67 do, a sibling that is an inductive block: closed under
#       a sealed Sub (F75) and an unsealed one (F76), a constructor resting
#       on an axiom (F77), and a block whose positivity check is bypassed
#       (F78). F79 and F80 (DeclFun.v) read the application of a functor
#       declared with Declare Module inside the body of a sealed (F79) and
#       an unsealed (F80) functor: the report names the parameter and the
#       axiom its type rests on. F75 to F80 name what Print Assumptions
#       names. F81 to F85 (Below.v) are F68's shape read one submodule
#       further, below the alias's or the identity application's target:
#       an axiom (F81), a fixpoint whose guard check is bypassed (F82), an
#       identity application (F83), a sealed alias (F84), and a sibling of
#       the target's submodule (F85); the report names what the target
#       reaches, under the target where Print Assumptions names it under the
#       alias (F81, F82, F84, F85), as on F37. F86 to F88 (DeclApp.v) read a
#       field of a sealed application of a functor declared with Declare
#       Module: the report names the field, which has no body, and what its
#       type as the functor gives it rests on, as Print Assumptions does
#       (F17 is the unsealed application). F89 to F92 (DeclMod.v) read the
#       same where the walk of the implementations does not find the
#       functor: one that the type of a declared module declares, applied at
#       top level (F89, and F91 unsealed) or in the body of a sealed functor
#       through its parameter (F90); and F92 a field that the type of a
#       functor declared with Declare Module defines, which is read through
#       that definition. F93 to F96 are shapes of the generated comparison
#       (gen_shapes.py --extra), each in a library named by its id, as the
#       generator writes it: F92's defined field in F89's application
#       (X1_0000061), F90's form (X1_0000121), F89's application unsealed
#       in a sealed module (X2_0000241), and F89's form whose field's type
#       rests on the field of an application of a functor declared with
#       Declare Module (X2_0008993). F97 to F100 read a field of a sealed
#       application of a functor declared with Declare Module: two
#       arguments of which the type reads the first (F97, PArgs.v), a
#       functor declared in a functor's body whose type reads that
#       functor's parameter (F98, PLocal.v), a type that reads a field of
#       its own (F99, PSelf.v), and a functor an expression defines over the
#       declared one (F100, PWrap.v). F101 to F104 read an argument Mm
#       sealed by a type that gives x a definition, while Mm's
#       implementation of x rests on an axiom: a term of the functor's body,
#       or of the declared functor's type, reads Mm.x as its public
#       declaration gives it, as Print Assumptions does (PBody.v: F101 a
#       sealed application of a functor with a body, F104 the unsealed one;
#       PMani.v: F102 an unsealed and F103 a sealed application of a
#       declared functor). F105 (S2_0017667) and F106 (S4_23277468) are
#       shapes of the generated comparison, an application of a declared
#       functor over an identity application of the argument: the report
#       names the object the field's type rests on once. F107 to F110
#       (AlSrc.v) read PBody.v's argument through an alias or an identity
#       application whose source lies under an application: the alias
#       leads to the argument itself (F107; Print Assumptions names the
#       argument's implementation under the alias), or the source
#       is a structure of the functor's body, read through an alias (F108),
#       an identity application (F109), or an alias of a submodule of a
#       sealed application (F110). The report names the axiom of the
#       argument's implementation, T.AlSrc.Mm.ax, on each, where Print
#       Assumptions names it under the alias on F107, T.AlSrc.C5.ax, and is
#       closed on F108 to F110 (pinned). F111 and F112 (ArgInd.v) read an
#       argument's inductive, which its sealing type declares with a
#       constructor whose type rests on an axiom, from the argument's public
#       declaration, as the functor's body was typed against it, in a sealed
#       (F111) and an unsealed (F112) application. F113 and F114 (HidDecl.v)
#       read a field of a sealed application of a functor that the type of a
#       declared module declares, where a sealing type hides that declared
#       module, in a sealed module (F113) and in a sealed functor's body
#       (F114). F115 (EnclFix.v) is U7's flag in a functor declared inside the
#       sealed module that holds the fixpoint: the functor's body keeps that
#       module's implementation, which encloses its declaration, so the
#       report names the flag where Print Assumptions is closed. F116
#       (S4_17535850) and F117 (S4_29218047) are shapes of the generated
#       comparison where one declaration is reached under two names that an
#       alias or an identity application links: the report names it once,
#       under the target's name, where Print Assumptions names it under the
#       alias's, as on F37. F118 (M3_0027682), also generated, reads an
#       argument sealed with a manifest definition through an application
#       inside a sealed module: the report reads the implementation behind
#       that manifest and names its axiom under the alias's target,
#       T.M3_0027682.M3.M0.ax0, where Print Assumptions names it under the
#       alias, T.M3_0027682.M3.M1.ax0 (pinned). F119 and F120
#       (PAlFun.v) read a sealed application of a functor that the type of
#       a declared module defines as an alias of a functor with a body,
#       unsealed (F119) or sealed (F120): the walk of the implementations
#       does not find the functor, and reads the application through that
#       alias, in the body of the functor it names, as Print Assumptions
#       does. That alias, a functor alias of a declared module's own type,
#       binds no implementation of that type (the kernel does not check it),
#       so the sealed application (F120) is a copy that names Rs.p beside
#       the Rs.hax that body reaches, where Print Assumptions names Rs.hax
#       (pinned).
#       F121 to F123 (EnclIn.v) are F115's shape read one step
#       further in: a submodule of the functor's body that an identity
#       application of its sibling implements (F121), a functor declared in
#       the functor's body, applied in turn (F122), and the functor read
#       through an identity application of the sealed module (F123); a term
#       keeps the implementation view of every module it was typed inside,
#       so the report names the flag where Print Assumptions is closed.
#       F124 and F125 (DeclLev.v) are F113's shape with the functor one
#       module further down in the declared module's type, in a module that
#       type defines (F124) or defines as an alias (F125), read as Print
#       Assumptions reads it. F126 and F127 (PIn.v) read, through a sealed
#       alias of a submodule of an application, a constant of the module
#       being read that the alias's type defines, and one of a module below
#       it: inside the module being read the implementation view stays,
#       so the report names the axiom that implementation reads, where
#       Print Assumptions is closed. F128 to F134 read a field that an
#       argument's type defines through a functor application, as Print
#       Assumptions does: F128 and F129 (PAlOut.v) through an alias of a
#       submodule that the functor's body defines as an alias of its
#       parameter, directly and through one more alias, F130 (POpq.v) where
#       the argument's type gives the field an opaque proof, F131 and F132
#       (PInd.v) in the constructor of an inductive of the argument and of
#       one of the functor's body, F133 (PSelfD.v) F99's shape with the
#       functor in the type of a declared module, and F134 (PAlU.v) F128's
#       through an unsealed alias read in a sealed module. F135 (PHid2.v)
#       reads a sealed identity application of a module under no
#       application, whose submodule is an alias of a sibling that its type
#       hides: nothing changes where no application is read (the same
#       decision), so the report names the axiom that the sibling's
#       implementation reads, where Print Assumptions is closed. F136
#       (Once.v) is F116's shape with the identity application's name
#       sorting before its target's: the report names the declaration under
#       its canonical name, the target's, not the first by name. F137
#       (DeclLevApp.v) is F124's shape with the functor below a module that
#       the declared module's type defines by an application, read as the
#       walk reads an application. F138 and F142 (PFull.v) read an unsealed
#       and a sealed application of a functor that the type of a declared
#       module defines with a body, Module G (X : T0). ... End G., in that
#       body, which is G's type. F139 (EnclIn3.v) is F122's shape one
#       functor level deeper, and names the flag where Print Assumptions is
#       closed. F140 is F119's statement, read with its walk line, whose step
#       count charges the functor the declared module's type names and the
#       functor its alias names (walk_pin). F143 (PFr.v) is PFull.v's functor
#       in the type of a module declared in a functor's body, F144 (PEnv.v)
#       F119's alias in the result type of a declared functor's application,
#       which the environment holds, F145 (PDL2.v) F124's shape two levels
#       down, and F146 (PDLm.v) F125's alias naming the parameter of the
#       functor whose body declares the module. F147 (PTie4.v), F148 and
#       F148b (PTie5.v) are F117's shape through two and six sealed aliases:
#       the report names each declaration once, under its canonical name or
#       else the first of its names by user order, where Print Assumptions
#       names every name. F149 (Fal.v) and F150 (FalArg.v) are proofs of
#       False whose sealing type gives a constant an opaque body that the
#       implementation defines as a fixpoint whose guard check is bypassed,
#       and whose proof rests on that implementation by conversion: the report
#       names the flag, where this tree's Print Assumptions is closed (pinned).
#       F151 (FalInd.v) matches, from a plain sealed module, on a constructor of
#       an application whose sealing type gives it a type that names an axiom:
#       the report names the axiom, as Print Assumptions does. F141 is DeclAlias.v of
#       misc/rocqchk_application_bound_summary.sh, whose -o refuses at the
#       depth bound. F152 to F154 (AppIn.v) read, from a plain sealed module
#       whose type shows the application R := F A that the module declares,
#       a constant that R's sealing type defines from an axiom and F's body
#       without it: from the module itself (F152), from its submodule N
#       (F153), or through the alias Sub := R in the module (F154). The term
#       was typed against R's public declaration, not against F's body, so
#       the report names the axiom, as Print Assumptions does. F155 to F157
#       (AlArg.v) read, from a plain sealed module, an object of C.x, the
#       submodule of the alias C := R.Sub of a module Sub := X of the body of
#       the sealed application R := F A, whose sealing type gives Sub a type
#       that differs from the argument's implementation: a constant whose
#       public body names an axiom (F155), an opaque public lemma over a
#       fixpoint whose guard check is bypassed (F156), a constructor whose
#       public type names an axiom (F157). C's source lies under R, so C.x is
#       read through R, and the report reads C.x's public declaration, as
#       Print Assumptions does. F158 to F160 (SealIn.v) read a module K
#       sealed by KT inside a sealed functor's body, which a term of that
#       body names, through the application O1 := Outer A: the term was
#       typed against KT, not against K, so the report reads KT's g as the
#       environment holds it (F158: an axiom; F159: an opaque lemma over a
#       fixpoint whose guard check K bypasses, closed; F160: a constructor
#       type that names an axiom), as Print Assumptions does. F161 is F159
#       with K unsealed, which the term was typed against: the report names
#       the flag, where Print Assumptions is closed (pinned); F162 is F158
#       with no application: the report is
#       closed, where Print Assumptions names the axiom (pinned). F163 to
#       F165 (Opq.v) are shapes of the generated opaque set, O2_0004553,
#       O2_0001681 and O2_0001881: a term that rests by conversion on a
#       fixpoint whose guard check is bypassed, read at a sealed module, whose
#       type gives that fixpoint an opaque body, through a functor
#       application on the way (an alias of a module of its body, an alias
#       of the application, an identity application of it); the reference
#       names the fixpoint of the structure the term was typed inside, so the
#       report names the flag, where Print Assumptions is closed (pinned).
#       F166 to F171 (AlApp.v, IdIn.v, NestApp.v, SubK.v, TopZ.v,
#       OwnInd.v) read a term through each of these shapes: an
#       alias in a plain sealed module of an application it declares
#       (F166), an identity application of a module of a functor's body,
#       which a term of that body names (F167), an application in a functor's
#       body, which a term of that body names (F168), F150's layout with a
#       constant of the argument's own module (F169), a constant of the
#       library itself that matches on an application's constructor (F170),
#       and a term of a functor's body that matches on the body's own
#       constructor (F171). F168 and F170 name what Print Assumptions
#       names. F166 also names T.AlApp.ax (pinned). F167, F169 and
#       F171 read the implementation the term was typed inside, where Print
#       Assumptions names the axiom (pinned). F172 to
#       F176 read these shapes: an
#       alias, in a functor's body, of the body's own unsealed module, which
#       a term of that body names (F172, AlIn.v), and a term in a submodule
#       of a module sealed in a functor's body that names that module's own
#       constant (F173, SealSub.v): the term was typed against the
#       implementation, which defines the constant as 0, while the sealing
#       type's manifest defines it from the axiom, and the report names the
#       axiom, as Print Assumptions does (pinned); a term of a functor's
#       body, outside a module K sealed in
#       it, that names a constant of an alias in K (F174, SealAl.v), which
#       names the axiom, as Print Assumptions does; and the generated
#       opaque shapes O2_0007299 and O3_0649795 (F175, F176), where the
#       report names the flag and Print Assumptions is closed (pinned).
#       F177 to F187 read a
#       module inside the module a term was typed inside, which the term
#       reads through the module's own type or link, while the type of the
#       enclosing module gives its f an opaque lemma. They are an
#       application I := Impl A in a plain sealed module (F177, AppSeal.v),
#       in a sealed functor's body (F178, AppBody.v), in a sealed module
#       inside a functor's body (F180, AppSealW.v) and in a sealed module
#       read through R := F Ms (F183, AppSealR.v); a module K : KT sealed in
#       a sealed functor's body, KT's f transparent (F179, SealBody.v; F184,
#       SealFixBody.v); an alias K := G and an identity application
#       K := IdG G in a sealed functor's body (F181, AlBody.v; F182,
#       IdBody.v), and the alias beside the term's submodule there (F187,
#       AlSub.v); and a module K : KT and an alias K := G in a plain sealed
#       module inside an unsealed functor's body (F185, SealW.v; F186,
#       AlW.v), where no application is read. Each proves False through a
#       fixpoint whose guard check is bypassed: the report names the flag,
#       where Print Assumptions is closed (pinned). F188 to F190 (IndK.v) are
#       the same reading for an inductive block: y matches on the
#       constructor of a block K : KT (F188, in a sealed functor's body; F190,
#       in a plain sealed module, the control) or of I := Impl A (F189, in a
#       plain sealed module), whose type rests on an axiom, while the type of
#       the module that holds y gives the block without it; the report names
#       the axiom of the block y was typed against, where Print Assumptions
#       is closed (pinned). F191 is the generated opaque shape O3_0397546,
#       a term of M2's M0.Sub0 read through M3 : MT2 := Id3 M2 and an
#       alias of an application's argument, M3.Sub2.Sub1.Sub0: the term was
#       typed inside M0, which the walk declares under M3's name, so the
#       report names the flag on M0's own fixpoint, where Print Assumptions
#       is closed (pinned). F192 to F199 each read a term as the
#       declaration in scope
#       gives it: the scope set's declared-module control under a sealed
#       identity application, with the leaf fix and ax (F192, F193,
#       Q2_0001199.v, Q2_0001200.v); an identity application of the
#       body's own sealed module (F194, IdSeal.v); one module asked about
#       from a term inside a sealed module and from one outside it (F195,
#       ScopeTwo.v); a reference of a declaration in scope into a sealed
#       module outside the term's (F196, GOut.v), and into the
#       declaration's own module, read as the term's (F197, ImplSeal.v); a
#       term of a sealed module read where no application is read, through
#       F150's layout (F198, SubChain.v); and F152's shape with the
#       module's type hiding the application (F199, HidApp.v). F196 and
#       F198 name what Print Assumptions names; the others name the axiom
#       or the flag, where Print Assumptions is closed (pinned). F200 and
#       F201 are generated shapes where a term of a functor's body or result
#       type names a field of the argument of the functor's parameter, the
#       argument lying in the unsealed module that holds the application
#       (S3_0017700, a declared functor applied to an identity application
#       of a declared module, and M3_0019833, the manifest set's argument
#       read through an identity application): the term was typed against
#       the parameter's type, which gives no body to the field of F200,
#       named once, as the argument's own, and the body 0 to that of F201,
#       closed; each names what Print Assumptions names. F202 to F207 are
#       shapes where that reference reads the argument's OWN public
#       declaration, not the parameter's type: F202 (M2_0003761, an alias of
#       a plain M0) and F203 (M2_0003793, an application of a functor with a
#       plain body) are manifest-set shapes whose argument's declaration is
#       a plain body resting on an axiom, named T.M2_0003761.M0.ax0 and
#       T.M2_0003793.M1.ax0, while the parameter's type TM0 gives x0 := 0;
#       F204 (ArgSeal, a sealed argument A : ST), F205 (ArgAl, an alias of a
#       sealed B : ST), F206 (ArgDecl, a declared A : ST) and F207 (ArgHid,
#       a sealed A : ST hidden in M : MT, read down M's implementation) have
#       the argument's seal ST rest x0 on the axiom ax, convertible to the
#       parameter PT's x0 := 0, so each names T.<lib>.ax; each names what
#       Print Assumptions names. F208 (ArgSub) and F209 (M2_0000258) are
#       shapes where the argument lies hidden in a sealed module and its own
#       declaration gives x0 := 0: F208, a
#       sealed Sub : SubT hidden in M0 : TM0 inside the sealed M2, whose seal
#       gives x0 := 0 (hand-authored); F209, the manifest set's argument
#       sealed with a manifest x0 := 0, as F118's is. The
#       argument's implementation rests x0 on the axiom, which the sealing
#       type hides. The report reads that implementation with the argument's
#       own declaration, so it names T.ArgSub.M2.M0.Sub.ax0 and
#       T.M2_0000258.M2.M0.ax0, as Print Assumptions does (pinned). F210 to
#       F212 are generated-comparison shapes of defect A reached through a
#       second link, where one declaration is named under two names that the
#       kernel's canonical name does not tell are one: the report resolves
#       aliases and identity applications, of any number of links, so it
#       names it once, under the target, where Print Assumptions names it
#       under the alias, as on F37. F210 (S4_2465020) reads a field through
#       M2 := M1.Sub0, an alias of a submodule of the sealed identity
#       application M1 : MTS0 := Id1 M0; F211 (S4_15741362), through the
#       sealed M4 : MT3 := M3 and M1 := Id1 M0 inside M3; F212 (S4_15691184),
#       through the sealed M4 := M3 and the alias M1 := M0 inside M3. The
#       report names T.S4_2465020.M4.M0.Sub0.x0, T.S4_15741362.M3.M0.Sub0.x0
#       and T.S4_15691184.M3.M0.Sub0.x0 once, where Print Assumptions names
#       them under M4.M1.Sub0.x0 (pinned). F213 (ChnII) reaches the field
#       through two sealed identity applications in a chain, M1b := Id1 M1
#       and M1 := Id1 M0: the report resolves both links and names
#       T.ChnII.M4.M0.Sub0.x0 once, where Print Assumptions names it under
#       M4.M1b.Sub0.x0 (pinned). F214 to F225 read a reference that a
#       functor's body makes through its
#       parameter, whose type PT gives the field a transparent body the
#       term rests on by conversion, read at a plain structure A, whose own
#       body is that field's, which the enclosing seal declares again with
#       an opaque lemma (KT2): in a plain sealed module (F214, F215,
#       PArgFix.v, PArgAx.v), in a sealed functor's body (F216, F217, POut),
#       in a sealed module inside a functor's body (F218, F219, PInW), read
#       through R2 := G Ms (F220, F221, PRead), applied through a second
#       functor F2 (F222, F223, PChain) and one submodule down (F224, F225,
#       PDeep). F226 to F229 are the same at a declared argument (Declare
#       Module A : PT), whose own declaration read in scope is its type PT:
#       in a plain sealed module (F226, F227, PDeclFix.v, PDeclAx.v) and one
#       submodule down (F228, F229, PDeclSubFix.v, PDeclSubAx.v). The Fix
#       rows prove False through a fixpoint whose guard
#       check is bypassed and name the flag; the Ax rows through an axiom of
#       False under the field's body and name the axiom. Print Assumptions
#       is closed on each (pinned). F230 to F242 are shapes, read
#       with the stricter rule that reads an object's implementation wherever
#       a reading that enters a functor application takes a declaration in
#       its place. F230 to F237 are the
#       trials19 shapes (RdAx, RdFix, RdAsm, RdDecl, and the same four in the
#       body of a sealed functor Outer (Y : T0) : TS read through O1 := Outer
#       A0: RdOAx, RdOFix, RdOAsm, RdODecl): F (X : PT0) reads X.f, PT0 giving
#       f no body; the argument A's own declaration gives f no body, and the
#       enclosing seal TS redeclares A with the opaque lemma KT2, while A's
#       implementation of f rests on an axiom (RdAx, RdOAx), a fixpoint whose
#       guard check is bypassed (RdFix, RdOFix), an assumption Axiom f (RdAsm,
#       RdOAsm) or the field of a declared module (RdDecl, RdODecl). The
#       report reads A's implementation with the redeclaration and names the
#       axiom or the flag, where Print Assumptions is closed (pinned). F238 to
#       F242 are proofs of False Z2, Z6, Z8, Z9 and Z10: the sealing type SD
#       gives c an opaque
#       body while the implementation rests on a fixpoint whose guard check is
#       bypassed; the report reads that implementation and names the flag that
#       Print Assumptions names, with indices-not-mattering on eq that the
#       report also names and Print Assumptions does not (pinned). F246 to F259
#       are further shapes: X32 (F246, on pa) and
#       A4Q, Z2Q, Z8Q (F247 to F249, on goal) name the axiom or the guard-bypass
#       flag the implementation reaches, where a checker that does not read the
#       application over-reads the sealed parameter; X16 to X20 each give two
#       rows: on pf (F250, F252, F254, F256, F258), the report names ax and the
#       indices-not-mattering flag on eq; Print Assumptions names ax alone
#       (pinned). The goal rows (F251, F253, F255, F257, F259) name ax through
#       the implementation's d. Their -compare bad cases
#       C93 to C96 (X32, A4Q, Z2Q, Z8Q) fail with nothing permitted; the pf
#       queries have none. F269 to F375 (CopyForm.v) are the outcomes that a
#       compiled library reaches of the decision whether the functor an
#       application reaches is a copy of a sealed module's type, the rows
#       app_pin names with their application line pinned, which names where
#       the walk read the functor and the module whose entry decided it: a
#       copy where the walk reads the functor in the type of a sealed owner
#       that writes the submodule as a structure (F269), as a sealed
#       structure (F285) or nests a sealed structure in a structure (F292),
#       in the type of an ascribed application (F296, F318, and F317 through
#       an identity application of it), in the type of an ascribed alias or
#       identity application of a module that is not sealed, which the walk
#       keeps on the path by each way it follows that alias or application
#       (F321, F322 through an alias of its submodule, F323, F328 to F330
#       where an identity application reaches it, F339 and F340 through an
#       alias of that application's submodule, F338 nested in a module,
#       F332 through an alias of it, F337 through an ascribed alias of it,
#       F334 and F335 in the body of an application that is not ascribed,
#       and F336 behind a seal that hides it), where a declared submodule holds the
#       functor (F270, F271, F278 in a sealed owner inside an unsealed
#       functor's body, F298 and F299 behind one hiding seal, F304 and F305
#       two seals deep, F310 in a sealed owner inside the body of an
#       application that is not ascribed, F311 the same behind a hiding
#       seal, and F315 where that body's result type declares the owner),
#       where the owner's type defines the functor with a body that the
#       functor's own result type seals (F309) or that stays visible through
#       it (F314, whose field names nothing), in the type of a declared
#       module (F325, and F327 and F331 through an ascribed alias or
#       application that its type writes), in the type of an application of a copy (F286, F290, and
#       F300 and F301 through an identity application of the copy), in the
#       type of an application of a declared functor (F320), in the type
#       of a sealed owner whose implementation gives the submodule, through
#       an identity application of it (F326), and where a functor ascribed a
#       type is implemented by an alias of such a functor (F669, AscFun.v);
#       the walk decides at each functor on the chain it
#       follows, so a copy decides where its hidden implementation names
#       another functor (F349 an alias, F350 an expression, F351 a partial
#       application, F352 a sibling functor), a functor that is none is
#       followed to a copy (F353), and so is an alias with no type that a
#       declared module's type writes, which links its functor to the copy
#       it names (F358), but not where the owner implements a functor that
#       a type's text gives as such an alias otherwise, which the kernel
#       ties to nothing the text names (F359 in a sealed owner's type, F360
#       in a copy's result type), and the walk follows the link that the
#       kernel makes for an alias of the module that encloses a sealed owner
#       to that owner (F363 an ascribed application, F364 an ascribed alias,
#       F365 an ascribed identity application, F366 through an alias of the
#       alias, F367 through an identity application of the enclosing
#       module), and F368, F371 and F372, where a type's text links Sub to
#       Xm, as the plain alias Module Sub := Xm (F368) or with Module Sub :=
#       Xm (F371, F372), and the owner implements Sub otherwise; and not a
#       copy, where the walk reads
#       the functor in the environment (F272, F348 through an alias of it
#       with no type, F333, F341 to F347 and F663 to F668 through a functor
#       ascribed a type, which is no sealed owner: F333 an alias of Ou's FF,
#       F341 an ascribed alias of it, F342 an alias with no type of it, F343
#       a partial application of an ascribed alias, F344 an ascribed partial
#       application, F345 in a functor's body, F347 under an alias of its
#       module, and
#       F663 to F666, Przyklad.v's shape through FuncDict, and F667 and
#       F668 through Impl and Impla (AscFun.v); F355,
#       where an alias the kernel's strengthening makes
#       is linked to its target and is no owner, and F361 and F362, where a
#       type's text links Sub to Ou.Sub with Module Sub := Ou.Sub and the
#       walk follows that link, F369 with that text in a functor's body,
#       read through an application, and F373 to F375, where the owner of
#       a with Module text implemented by the link's target is reached
#       through an alias, an alias of it or an identity application of
#       it), in the implementation
#       of a hiding seal (F274) or in the body of an application that is not
#       ascribed (F280, F287, F291 with Declare Module in its result type,
#       F370, where a type's text in the functor's body links Sub to the
#       body's own Ouh.Sub and the walk follows that link,
#       F295 and F319 where the result type seals the body's plain
#       structure, F302 through an identity application, F312 where the
#       result type writes the submodule as a sealed structure, and F313
#       forty declared modules deep), or where the functor is a direct field
#       of a sealed owner that the walk reads in the environment or in an
#       implementation (F273, F288 through an alias the owner's type writes,
#       F289 under an unsealed module, F293 and F294 under an application
#       that is not ascribed, F297 through an alias of an unsealed functor,
#       F303 in an ascribed application, F316 through an identity
#       application of one, F324 in an ascribed alias of an unsealed
#       module's submodule, F354 implemented by an ascribed alias, F306 and
#       F307 two seals deep, and F308 through
#       an identity application of a sealed module). Each copy names the
#       field the type leaves without a body, beside the axiom the hidden
#       implementation reaches, but in F278, F339, F340, F363 to F368 and
#       F371, whose hidden body rests on no axiom, and F320 and F325, where
#       the walk reads the type's own body, which name the field alone, and
#       in F314, whose type leaves no field without a body and whose hidden
#       body rests on no axiom, which names nothing; each other row names
#       the axiom alone, or none where its
#       hidden body is closed (F280, F288, F355, F373 to F375, F663 to F667).
#       F357 names the field
#       A5.In.q, whose body q := 1 a seal in the type's text hides, though
#       Print Assumptions finds it closed (pinned): that answer fails
#       closed. F279, F281 to F284 and
#       F314 read a copy's field through an alias of its application
#       (F279), beside a field the type does not declare (F281) or declares
#       with a body (F282), through the reading that does not enter functor
#       applications alone (F284), and where the type gives the field a body
#       that stays visible through the functor's result type (F314), and
#       in the public view where the type gives the field a body (F283).
#       F275 to
#       F277, and F356, are the routes where the
#       environment holds the applied functor only by a type, an Include of a
#       bare functor, after an identity application or after a typed
#       parameter, each with its walk line pinned: the report names the field
#       alone, as Print Assumptions does (CopyForm.v says more). F270 also
#       pins that no walk line names its submodule T.CopyForm.Rn.Inner, which
#       no expression implements: the closure asks the walk only of a module
#       an expression implements. For U6
#       (an alias of a
#       submodule of a declared module) and U8 (an identity functor applied
#       to that submodule), Print Assumptions names the sealed parameter
#       of the alias or of the application, T.Al.C6.x and T.Al.E.x, while
#       the report names the declared module's own parameter,
#       T.Al.DM.Sub.x; for F37 (a sealed alias of
#       an application B) and F38 (a sealed identity application of B),
#       Print Assumptions names the axiom of B's functor body under the
#       alias or the application, T.Al.CB.a and T.Al.EB.a, while the report
#       names it under B, T.Al.B.a; for F44 (a sealed alias C44 of a module
#       of an application in a sealed module) and F45 (a sealed alias C of
#       such a module inside the sealed module O45), Print Assumptions
#       names the unguarded fixpoint of the application's body under the
#       alias, T.Al.C44.g and T.Al.O45.C.g, while the report names it under
#       the application, T.Al.O44.RG.A.g and T.Al.O45.RG.A.g; for F46 (an
#       alias C of such a module inside a sealed module O46 whose type hides
#       the application), Print Assumptions names that fixpoint under the
#       application, T.Al.O46.RG.A.g, while the report is closed: y was
#       typed against C's declaration in scope, its target's in the type
#       SG44 of the application RG, which gives x the body 0; for U4 (a
#       submodule of a sealed alias C of
#       A), Print Assumptions names A.Sub's axiom under C, T.Al.C.Sub.ax,
#       while the report names T.Al.A.Sub.ax, which rocqchk printed before
#       it read functor applications too. For U6 and U8 it printed the
#       report's names as well. An alias under no application whose source
#       the environment holds with a manifest definition reads that
#       definition, as the reading that does not enter functor applications does,
#       and misses an axiom or a relaxed typing flag of the application's
#       body that Print Assumptions names: for F51 the report is closed,
#       where Print Assumptions names the axiom of RG51's body. F376 (Al.v)
#       reads F51's alias C51 as the argument of an application, through
#       the functor's parameter: the report reads C51's own declaration and
#       C51's implementation, which F51 reads, and is closed too, where Print
#       Assumptions names T.Al.C51.ax (pinned). F377 to F383 (OwnSub.v) apply
#       FF of a sealed owner Na : UT whose own implementation gives Sub by an
#       Include (F377, F378 through an alias of Na1.Sub, F379 with an axiom
#       in FF's body), an alias of Ou.Sub (F380), an identity application of
#       it (F381) or a hidden sibling (F382): each is a copy and names the
#       field q beside the axiom, since UT alone holds Sub; F383, the same
#       Include in a module that is not sealed, is not a copy and names
#       nothing. Print Assumptions is closed for each but F379, where it
#       names R1a.a (pinned). F384 to F391 reach the same owners through an
#       identity application of the owner (IdU Na, F384 to F387) or of its
#       Sub (IdS Na.Sub, F388 to F391), and are copies too; F392 and F393
#       do so through the unsealed Nu and are not. Print Assumptions is closed
#       for each (pinned for F384 to F391). The walk does not take the view of
#       the term, a limit that fails closed: an application written inside a
#       sealed owner's implementation reads Sub in the owner's type, as one
#       written outside does, so each of these is a copy and names the field
#       q, where Print Assumptions is closed (pinned): F394 to F397 read Nc.c
#       := R.q with R := Sub.FF Z written inside Nc (F398, the same in the
#       unsealed Ncu, is not a copy). F399 to F422 (OwnView.v): R := Sub.FF Y
#       in the body of a functor H declared in a sealed owner Nh : UTH and
#       read through RH := Nh.H Z outside it (F399 to F402, in the four
#       forms), the same with a functor G that its result type seals (F404 to
#       F407), the application that the owner's type writes as its
#       implementation does (F409 to F412), an alias of the owner (F414 to
#       F417), Np.c, whose Sub is a structure (F419), and KK := K Sub written
#       inside the sealed Nk (F421): each is a copy; F403, F408, F413, F418
#       and F420, the same in a module that is not sealed, are not. F422, K
#       applied outside Nh1 to Nh1.Sub, is a copy and names KKo.R.q (pinned).
#       F423 to F440 (OwnViewAx.v) are those shapes with the axiom a in FF's
#       body: F423 to F439 name a and the field q, Print Assumptions a alone
#       (pinned), and F440, a copy whose field has no definition in FF,
#       names that field, the set Print Assumptions names (application line
#       pinned).
#       F441 to F484 (OwnBind.v) bind a functor parameter to a sealed owner's
#       own Sub: a functor that the owner declares, applied outside it to its
#       Sub (F441 to F444, F445 to F448 with a functor that its result type
#       does not seal, F449 to F452 with the parameter aliased in the body,
#       F453 to F456 with an alias of Sub as the argument, F457 to F460 with
#       an identity application of the parameter in the body), is a copy and
#       names the field q; Print Assumptions is closed (pinned). Under the
#       limit, so are the same functor applied inside the owner (F461 to
#       F464), a body that reaches Sub through an alias it writes itself (F466
#       to F469), and R := Sub.FF Y written inside a sealed Na that a functor
#       body declares, read through an alias of Na (F471 to F474), directly
#       (F475 to F478) or through an identity application (F480 to F483); in a
#       module that is not sealed (F465, F470, F479, F484) none is a copy.
#       F485 to F528 (OwnBindAx.v) are those shapes with the axiom a in FF's
#       body: each copy names a and q, Print Assumptions a alone (pinned).
#       F529 to F538 (OwnNest.v) reach the parameter through an alias in a
#       submodule of the body, Module S. Module Y := X. End S.: a functor that
#       the owner declares, applied outside it to its Sub, whose body applies
#       S.Y.FF (F529 to F532) or applies another functor of the owner to S.Y
#       (F534 to F537), is a copy and names the field q, Print Assumptions
#       closed (pinned); F533 and F538, in a module that is not sealed, are
#       not. F539 to F548 (OwnNestAx.v) are those shapes with the axiom a in
#       FF's body.
#       F549 to F554 and F574 to F576 (OwnDecl.v) read a functor through a module that a
#       sealed owner's implementation declares, Declare Module D : DT,
#       where DT gives Sub by an alias (F549) or an identity application
#       (F550) of the unsealed Ou.Sub, and the owner's type holds D and its
#       Sub only by types: each is a copy and names the field q, Print
#       Assumptions closed (pinned); F551, the same in a module that is not
#       sealed, is not. F552 to F554 are those shapes with the axiom a in
#       FF's body: the copies name a and q, Print Assumptions a alone
#       (pinned), and F554 names a. F574 to F576 are those shapes with an
#       unsafe-fixpoint loop in FF's body: the copies name q and the flag
#       on loop, Print Assumptions the flag alone (pinned), and F576 names
#       the flag alone.
#       F555 to F558 and F566 (NoApp.v) read no functor application. The
#       ascribed aliases B : S := A and BI : SI := AI each give two
#       declarations of the kernel. B2 := A, which the kernel links, gives
#       one declaration, and both names stay because the reading that
#       enters no functor application names both. Each row names the flag
#       of each name, as Print Assumptions does. So does F566, Hid.loop and
#       Sub.loop with Sub := Hid in the implementation of a sealed O whose
#       type hides both, as the reading that enters no functor application
#       names them.
#       F559 to F562 (MkHid.v) read the functor Mk (X : FT) := Hid of a
#       sealed owner, applied outside it, where Hid is an alias of a module
#       that is not sealed (F559, F561) or a structure (F560, F562): none is
#       a copy, and each names what FF's body reaches, as Print Assumptions
#       does (the application lines of F559 and F560 pinned).
#       F563 to F565 (TwoDecl.v) read two declarations of the kernel that
#       an alias links in a closure that reads a functor application: the
#       pair B : S := A beside the application RF := F Z (F563), an
#       ascribed alias C : SL := RG of an application RG := G Z whose own
#       type SL defines the field loop, as G's body does (F564), and the
#       pair A.loop, B.loop reached only through the body of the sealed
#       functor FAB applied as RAB (F565). Each names the flag of each
#       declaration, as Print Assumptions does.
#       F567 to F570 (TwoBody.v) read such pairs through an application of
#       a sealed functor whose type hides the modules of its body:
#       B : S := A (F567), B : S := A0 with A0 at top level (F568), and
#       C : S := RG with RG := G X (F569), where S gives loop a definition
#       of its own, each name the flag of each declaration. In F567, F569
#       and F570, neither the environment nor the reading that enters no
#       functor application holds either name. In F568 the environment
#       holds A0.loop, and that reading names it, since h2 also names
#       A0.loop outside the application. B := A, which the kernel links
#       (F570), names the flag once, where Print Assumptions names both
#       (pinned).
#       F571 to F573 (Manifest.v) give the alias field a same-label Const
#       body of its own, with a declaration-local guard-check flag: a
#       user-written Definition loop := A.loop (F571, A0.loop for F572,
#       RG.loop for F573) in the alias's signature is not a kernel
#       strengthening alias, and each names both flags.
#       F577 to F585 (NestedId.v) nest the flagged field in a submodule N
#       inside a sealed functor body: B : S := A (F577), sealed structure
#       B : S writing Module N := A.N (F578), C := B over B : S := A with
#       all three or A and C referenced (F579, F580), nested manifest
#       Definition loop := A.N.loop in SL.N (F581), and nested inductive I
#       in SI.N (F582) each keep the two declarations apart; controls where
#       SU leaves N.loop without a body (F583), B is unsealed (F584), or
#       SN writes Module N := A.N (F585) merge to one flag (Print
#       Assumptions pinned on F579 and F583 to F585). F594 nests
#       B : TA := A, where TA writes Include A and A holds an axiom x
#       declared with guard checking off, in an unsealed Module M: TA gives
#       B.x the alias that strengthening makes of A.x, so one axiom and one
#       flag, as F595 without M.
#       F586 to F593 (SigAl.v) ascribe B a type that makes a field another
#       module's than its implementation's, in a sealed functor body:
#       B : T with Module N := Y := A (F586) and B : TY := A with TY writing
#       Module N := Y (F589) keep R.B.N.loop, the kernel's R.Y.loop, apart
#       from R.A.N.loop; F587 also names Y.loop, which R.B.N.loop merges
#       with, as R1.Y.loop (Print Assumptions pinned); F588's TY writes
#       Include Y, so R2.B.x is Y's alias, not R2.A.x, and all three flags
#       stay (Print Assumptions pinned). F590 and F591 are F586 and F587
#       with B the sealed structure B : T with Module N := Y whose body
#       writes Module N := A.N, F592 and F593 with B := G X, where G's
#       result type is T with Module N := Y and its body writes
#       Module N := A.N.
#       F596 to F598 are shapes of the generated opaque set
#       (O3_0626147.v, O3_0235075.v, O3_0626247.v), x0 resting by conversion
#       on a fixpoint f0 whose guard check is bypassed, read at an alias M3
#       of a module below an alias M2, where the walk of M3 stops at a module
#       the environment declares (M2.Sub1.Sub0, M2.Sub1) and the reading
#       holds there the alias that strengthening made of M1's module. F596
#       (M2 : MT1 := M1) and F597 (M2 := M1) read no functor application:
#       the reading follows that alias to M1's module, as the reading that
#       does not enter functor applications does, and the report names the
#       base checker's flag alone, T.O3_0626147.M1.Sub1.f0 and
#       T.O3_0235075.M3.f0, not M2.Sub1.f0 and M1.Sub1.f0. F598
#       (M2 : MT1 := Id2 M1) reads an identity application, so the reading
#       strengthens the alias as it holds it and the report names
#       T.O3_0626247.M1.Sub1.f0 and T.O3_0626247.M2.Sub1.f0, the walk line of
#       M3 giving 4 steps where F596's and F597's give 0 (walk_pin). F599 (Mixed.v)
#       reads F596's statement and F598's in one closure: the rule is
#       decided for each alias, by the walks on the way to it, so the report
#       names the union of the two rows' lines. Print Assumptions is closed
#       on all four (pinned). F600 (IdAlias.v) is F596's shape with
#       M3 : MT0 := Id0 M2.Sub1.Sub0, an identity application on M3's own
#       path, and F601 (IdGate.v) row V9's with Q := Id B, an identity
#       application on the way to the alias that D's type holds: each keeps
#       the lines it had before the rule, M2.Sub1.f0 beside M1.Sub1.f0 and
#       G.f beside M.f. F602 and F603 are F596 and F598 with no walk_pin, so
#       that their report also runs without -d statement-report-walk.
#       F604 to F610 are generated --declsub shapes: D3_0013301 and
#       D3_0013302 reach In.In2.y, the first resting on P0.f0 and the second
#       closed; D3_0012824, D3_0012984, D3_0013144 and D3_0013304 reach the
#       closed In.In2.In3.y with the declared module at top level, in a
#       module, in a sealed module and in a declared module's type. A
#       prefix whose walk answers no body in zero steps without stopping is
#       plain too, so held_chain can recover the next submodule at any
#       depth. D3_0013464 (F610) puts the declared module in a functor body
#       and reaches the closed In.In2.In3.y through Mod_impl.alias_target_at.
#       F611 to F622 (D0_0001443 to D0_0001448, D1_0003843 to D1_0003848)
#       cover all twelve generated --declsub fbody kinds (fix and closed
#       leaves, depths 1 to 3, M3 seal=top and B1 seal=bottom), and F623
#       (D2_0001501) covers target=struct with-mt, where Print Assumptions
#       names the flag on Q2.f0 (pinned); each gives the base checker's
#       lines. F624 and F625 (IdFbody.v) put an identity application over
#       that declared linked alias (B1 : MT0 := Id R.D.Sub), and give the
#       base checker's lines on both leaves. F626 to F629 (DeclAppPrefix.v)
#       put an application in a declared module's type (DA.Sub : MTA :=
#       Id P.Sub0 and DB.Sub := F P.Sub0) with sealed held aliases below
#       Sub. MTA's typed manifests (InF : IT := P.Sub0.InF) and DTB's
#       application Sub := F P.Sub0 bind no implementation of DTA or DTB
#       (coqc accepts an implementation that gives Sub another argument), so
#       the report names the parameter DA.Sub.InF.y, DA.Sub.InC.y,
#       DB.Sub.InF.y or DB.Sub.InC.y beside what the manifest reaches, where
#       Print Assumptions is closed (pinned).
#       On the fix-leaf rows F604, F611, F613, F615, F617, F619, F621, F624,
#       F626 and F628 the report names the flag on P0.f0 and Print
#       Assumptions is closed (pinned). F630 to F634 are generated --declsub
#       shapes with stmt=x0 and the declared module in a functor body:
#       D0_0001441 (seal=top, P), D1_0003841 (seal=bottom, P), D2_0001441
#       (seal=top, Q2), D3_0003857 (seal=bottom, with-mt, Q3) and the
#       seal=none control D1_0002241. The walk of M3 or B1 answers the
#       declared path R.D.Sub (F630's walk line pinned, 2 steps): the
#       declared fallback reads the linked alias R.D.Sub on, whose target is
#       P.Sub0 (Q2.Sub0 in F632, Q3.Sub0 in F633), but does not answer that
#       target, so the report names the flag on P0.f0 alone, as the base
#       checker does, and never P.f0, Q2.f0 or Q3.f0;
#       Print Assumptions is closed (pinned). F635 to F638 (DeclAppPrefix.v)
#       read Z.y through XS : IT := DA.Sub.InF and XBS : IT := DB.Sub.InF
#       (F635, F636), whose Z the closure reads in their fields, and through
#       the unsealed X := DA.Sub.InF and XB := DB.Sub.InF (F637, F638, walk
#       lines of X and XB pinned at 0 steps): the declared fallback reads no
#       application that DA's and DB's types write, so those walks take no
#       step; F637 and F638 name DA.Sub.InF.Z.y and DB.Sub.InF.Z.y, the
#       parameter of an unchecked manifest. DB.Sub := F P.Sub0, an
#       application of a functor with a body that the kernel does not check,
#       is a copy of DTB's Sub whose walk reads that application, and
#       DA.Sub's walk reads its identity application Id P.Sub0, which the
#       base reads through (architect, 3d50d31a), so the Z of XS and XBS is
#       held through neither and F635 and F636 name XS.Z.y and XBS.Z.y,
#       their own parameters (F635 named DA.Sub.InF.Z.y at 3e9c209a);
#       Print Assumptions is closed (pinned).
#       F639 to F643 (DeclAppImpl.v) read Z.y through a linked alias
#       In := Q in the body of a functor H, below Sub := H A that a declared
#       module's type writes. F639 reads it through M : IT := R.D.Sub.In,
#       below the implementation application R := F A, whose body declares
#       D, and F641 through M2 : IT := R2.D2.Sub2.Da.Sub.In, below two
#       applications written in declared types: the walk has taken a step
#       before it asks the declared fallback, which then reads those
#       applications and finds In := Q (walk lines of M and M2 pinned, 4 and
#       6 steps), so each is closed, as the base checker and Print
#       Assumptions are. F640, the unsealed MU := R.D.Sub.In, is a control:
#       it is closed whether or not the fallback reads those applications.
#       F642 and F643 are the controls below no implementation application,
#       M0 : IT := D0.Sub.In and MU0 := D0.Sub.In, D0 declared at top level:
#       the walk has taken no step, so the fallback reads no application
#       and the walk takes none (walk lines of M0 and MU0 pinned at 0
#       steps); each is closed. F644 (DeclAppPrefix.v) reads y through the
#       sealed C : IZ := B.Z, with B := IdT DA.Sub.InF: the walk of C takes
#       12 steps (walk line of C pinned): the declared lookup of DA.Sub.InF
#       reads no identity application that DA's type writes, since an
#       unchecked one decides no module below it, and finds no linked
#       alias. The base's reading of C applies IdT, so the flag is set. C's
#       expression reads B.Z below the application B, whose entry confirms
#       no module, so the closure names C's own parameter C.y beside
#       DA.Sub.InF.Z.y, the one declaration DA's unchecked manifests give;
#       Print Assumptions is closed (pinned).
#       F645 and F646 (DupLabel.v) read N.loop through
#       B : S := A and B : S2 := A inside the sealed functors F1 and F2,
#       where S declares the constant N before the module N and S2 after it,
#       and each type's N.loop has a flagged body of its own: a label that
#       one structure lists twice, an object and a module, which the kernel
#       registers apart (kernel/safe_typing.ml's add_field). Field_owner
#       looks module steps up among module fields alone, so both F645 and
#       F646 name both flags (R1.A.N.loop and R1.B.N.loop; R2.A.N.loop and
#       R2.B.N.loop), as Print Assumptions does. Neither is read with
#       -compare: the comparator finds a signature's field by label alone
#       (checker/check_compare.ml, eq_structure's List.assoc_opt l b2;
#       dispatch://BET-2179),
#       so it refuses the module types S and S2 and, with them, every
#       theorem of the run; DupLabel.v stays out of the compare trees.
#       F647 to F654 (DeclImplApp.v) read an implementation application
#       Q := Id P0
#       through an alias that a declared module's type holds: E := Q in D2's
#       type, through the sealed M2 : MT0 := D2.E.Sub0 (F647, F648) and the
#       unsealed M2u := D2.E.Sub0 (F651, F652), and Sub := Q.Sub0 in D's
#       type, through the sealed M : MT0 := D.Sub (F649, F650) and the
#       unsealed Mu := D.Sub (F653, F654), each with a closed leaf and an
#       axiom leaf. The walks of M2 and M charge the 4 steps of Q := Id P0
#       (walk lines pinned, 4 steps); each report is the base checker's and
#       Print Assumptions' answer.
#       F655 to F658 (CopyType.v) read copied fields whose declared types
#       name another declaration: s9 and s9r read a copied field behind
#       W := Wrap Z, whose declared type
#       names the sibling helper or the global gax; s9d and s9dr read the
#       same fields directly through R2. Each names the copied assumption
#       and that dependency. F659 to F662 (CopyParam.v) read a declared
#       type naming the functor parameter X.p, substituted to Z.p, behind
#       W (st) and directly (sdt), with unrelated plain-field controls sp
#       and sdp. No row reaches helper, u or gax2 in CopyParam. Print
#       Assumptions is pinned for each: closed, except on sdt (F661), where
#       it names T.CopyParam.Z.p, the axiom R2.t's type names. Behind W,
#       the report names a copied field and what its declared type names
#       (F655, F656, F659); the other five rows are controls, and the
#       unrelated fields keep each set to the field read.
#       F663 to F669 (AscFun.v) apply a functor ascribed a functor type
#       and implemented by an alias: F663 to F666 read SetNat := F Nat with
#       F : SET := FuncDict, test-suite/modules/Przyklad.v's shape, at
#       SetNat.add, SetNat.find, SetNat.T and no_zero_in_empty; F667 and
#       F668 read S := Fm N with Fm : SIG := Impl, closed, and Sa := Fa N
#       with Fa : SIG := Impla, whose f rests on its axiom a. Each names what
#       the target's body reaches, as Print Assumptions does, but F663 and
#       F666 reach eq, through Nat.eq_dec's type and no_zero_in_empty's, and
#       name its indices-not-mattering flag, where Print Assumptions prints
#       none (pinned). F669 reads
#       Rgfi := Gfi N with Gfi : FUN := Oi.Sub.FF and Oi : UT sealed: the
#       alias reaches a copy, so it names Rgfi.q beside Rgfi.a, where Print
#       Assumptions names Rgfi.a (pinned). F670 and F671 (AscText.v) read
#       Og.Sub.G N and Og2.Sub.G N, where the owner's type gives G as an
#       alias of X0, with a type (Og) and without one (Og2), and the owner's
#       Sub is an application of a declared functor DF whose type declares
#       G with no body: the walk reads Og.Sub through DF's result type, not
#       the owner's type, so Og.Sub.G is a functor with no body and each
#       names its q, as Print Assumptions does (walk_pin). F672 to F674
#       (BelowCopy.v) apply a functor below such an application: Rh :=
#       Rg2.H N, where FUN, the type DF's result type gives G, declares H
#       with no link while X0's body and its own type alias H to Fh, whose c
#       is 0 (F672 with a type, F673 without one), and, one application
#       further down, Rk := Rhk.K N, where FHK declares K with no link while
#       Fhk's body and its type KT alias K to Fk (F674). Each is read in the
#       type its functor is declared with, and names its c, as Print
#       Assumptions does. F675 to F677 (SealText.v) seal a module by
#       ascribing an application of a declared functor DF whose type
#       declares G with no body, while the sealing type's text aliases G to
#       X0, whose q is opaque (F675), gives G a body whose q is opaque
#       (F676), or declares G with a type whose q is opaque (F677); F678
#       seals O2 := DH N by U, whose text aliases H to X1, whose body aliases
#       G, while DH's type declares H : FD. The walk reads G through the
#       declared functor's type (DF's; for F678, DH's H : FD), not through
#       that text, and each names the sealed parameter q, as Print
#       Assumptions does. F679 to F681
#       (CopyBelow.v) apply G below R := O.Sub.FF N, a copy whose type FT
#       and whose hidden body both write G := X0: nothing found for R
#       stands for an implementation below it, so R2 := R.G N is a copy
#       that names R2.q (F679), also through the alias Ra := R (F680) and
#       the identity application Ri := Id R (F681), where Print
#       Assumptions, which reads X0's body, is closed (pinned). F682 to
#       F685 read y below Outer : OuterT, whose implementation writes
#       Declare Module D : DT, DT writing Sub : ST := Id P: the walk reaches
#       D through that implementation, so DT is D's own type and decides,
#       not OuterT's text (SealOut.v F682; F683 one structure deeper,
#       SealOutD.v; F684 through a functor parameter typed by OuterT,
#       SealOutF.v). Sub := Id P is an unchecked manifest written as an
#       application, so it decides no module below it and the report names
#       the parameter Outer.D.Sub.In.y (Outer.Mid.D.Sub.In.y in F683), while
#       Print Assumptions, which follows Id P, is closed: the statement
#       fails closed (it passed at 5c4f9867's predecessors); F685
#       (SealOutR.v) gives OuterT's D another Sub, Id Q with y := 0, while
#       DT's Id P makes y an axiom: the report names the axiom, under two
#       names, as Print Assumptions names it under the first (pinned).
#       F686 to F689 (CopyHid.v, CopyHid0.v, the tester's P7a and P7z)
#       read below R := O.Sub.G N, a copy whose hidden body X0 writes
#       Module K := Q while its text ST declares K : QT: RK := R.K.FF N is
#       decided on the path the application names, below the copy, a copy
#       of QT's FF, so f names RK.c, beside the axiom RK.qa the hidden body
#       reaches through Q.FF (F686), where Print Assumptions names RK.qa,
#       and alone (F687), where it is closed; g names the copy's field R.d
#       (F688, F689), where Print Assumptions is closed (all pinned).
#       F690 to F706 (DeclMan.v) read a manifest that a declared
#       module's own type writes and the kernel does not check: the report
#       names the parameter the type declares beside what the manifest's
#       expression reaches, where Print Assumptions names the expression's
#       reach alone (pinned); where the base's reading tries the target's
#       application and gives up (F697, F698: Y := FY N) the report names
#       the parameter beside ax, and where it tries none (F699) the
#       report is the base's; a manifest at an ancestor of the field's
#       module (F703, F704) is read so too, and an untyped alias there,
#       which the kernel checks, is followed (F705). DeclMan.v's
#       comment says which row reads what. F346 (CopyForm.v) is the
#       functor alias form: Rdf := Df.Gf Z, DTF writing Gf : FUN :=
#       Ou.Sub.FF, is a copy of FUN that names Rdf.q beside Rdf.a, where
#       Print Assumptions names Rdf.a (pinned).
#       F707 to F713 (ManApp.v) read through an application of a functor
#       declared with no body: a functor application below an unchecked
#       typed manifest is a copy that names its own field beside the
#       reach of the body the manifest's target gives (F707); a typed
#       alias the kernel links, made by with Module, is followed, to a
#       functor (F708) and to a module (F713) below it, and through it to
#       an application that a declared module's type writes there, read as
#       a copy (F714, its application line pinned); a functor below a
#       submodule of an unchecked typed manifest is reached through the
#       target's modules and is a copy (F715, its application line pinned);
#       a typed manifest of a top-level declared type whose target is an
#       application, which the base's reading tries and gives up on, names
#       the declared parameter beside ax (F716); a functor below a sealed
#       submodule of the target is found the same way (F717, F718); an
#       alias or an application in a copied manifest application's body is
#       read beside the copy's parameter (F719, F720); and a functor alias
#       of a type's text below an unchecked manifest confirms no link, so
#       its application is a copy (F721); a module of any kind below a
#       copied manifest application's body (F722, F723) and an application
#       below its text link (F724) are read so too; a sealing type's
#       manifest and a checked with Module alias take no part (F725, F726);
#       and a typed identity manifest names its parameter beside its reach
#       (F727, F728); F729 to F731 (AxisMan.v, from the generator's
#       manifest axis) read through an identity application whose argument
#       is an unchecked manifest (F729, F730) or an application (F731), each
#       naming the copy's parameter beside the reach; F732 and F733 read a
#       typed identity application manifest Sub : MT := Id Y in a top-level
#       declared module, whose application line the walk prints, and name
#       D.Sub.c (beside ax in F732, alone in F733: the base reads through
#       Id Y, so r-same keeps nothing there); F734 reads F721's shape at a
#       declared module, whose own type makes the unchecked K a type's text,
#       so the link its G writes to A0 confirms nothing and S is a copy;
#       F735 to F739 (AxisMan.v) read an identity manifest through an alias
#       to an application (F735), a module declared in a sealed functor's
#       body (F736), a manifest whose target holds an application at a
#       sealed module, which the base's reading tries and gives up on, so
#       that the report names the parameter beside ax (F737), an untyped
#       alias of an unchecked manifest (F738), and a checked untyped
#       identity of an application, whose link decides, so a functor below
#       it is no copy (F739); and a typed identity of a module in a declared
#       functor's result type, which decides no module below it (F740);
#       the architect's R.k, whose base closure reads F A on the term's
#       path, so the report names D.Sub.c beside the manifest's reach
#       (F741); a manifest whose type defines c, which names no parameter
#       (F742); an identity through Id' X := Id X, naming the parameter
#       beside ax (F743); and two identity applications the base's reading
#       tries, a linked N := IdN N0 in the target (F744) and E := Id Y
#       behind C : CT := E (F745), so that r-same does not bind and the
#       report names the manifest's parameter beside ax; and the checked
#       identity Sub := Id Y in
#       the type of D, declared in a sealed O's type, whose link decides,
#       so a functor below it is no copy (F746); a statement that reads
#       D.Sub.c, an object of the linked identity Sub := Id Y that D's type
#       writes, which the environment holds as an application, and D.K.c
#       below the unchecked K : MT := Y2, so that r-same does not bind and
#       the report names D.K.c beside ax and ax2 (F747); Sub : MT := Id Q
#       with Q := Id Y, Id applied twice in one chain, which reaches Y, so
#       the report names D.Sub.c beside what Y.c reaches, ax2 (F748);
#       an application that a declared module's own type writes, typed or
#       not, whose type no module path strengthens, is a copy of that type
#       that names its parameter beside the reach of the functor's body
#       (F709 to F711), where Print Assumptions names the reach alone
#       (pinned); and an untyped identity application, which the kernel
#       links, is followed (F712). ManApp.v's comment gives the answers of
#       1eae4455 and of the base.
#       F749 to F752 (CopyLink.v) read below applications of O.Sub.FF, a
#       copy whose hidden body writes an alias, a seal and an application
#       of an unsealed functor: each statement names the field the copy's
#       text leaves without a body beside what the hidden body reaches,
#       where Print Assumptions names the reach alone (pinned), below
#       R := O.Sub.FF Z (F749 to F751) and below R3 := N.FF X with
#       N := O.Sub, inside the unsealed functor Wr's body (F752).
#       F753 and F754 (DeclId.v) read a typed manifest K : KT := Y of a
#       declared module's own type: through R2 := Id D the report names
#       D.K.c beside yax, where Print Assumptions names yax (F753, pinned),
#       and read directly, with no application, the report is the base's,
#       yax (F754).
#       F755 and F756 (A10.v) read D.Sub.c below Sub : MT := Id D2.K of
#       the declared D's own type, where D2 is another declared module and
#       Y.c reaches ax2: where D2's type writes the typed K : MT := Y, both
#       parameters are named beside ax2, D.Sub.c and D2.K.c (F755,
#       pinned); where it writes the alias K := Y, D.Sub.c beside ax2
#       (F756, pinned). Print Assumptions names ax2 in both.
#       F757 and F758 (PRcBr.v) read D.E.c, where the declared D's own
#       type writes the sealed structure E : ET with c := ax3: through
#       R := F A0 the report names ET's parameter D.E.c beside ax3 (F757,
#       pinned), and directly it is the base's, ax3 (F758).
#       F759 to F762 (FlagChain.v) read O.D<n>.Sub.c, where the declared
#       D<n>'s type is UD0 with Module Sub := <alias>, so the statement's
#       constant is the c at the end of the alias chain: Sub := Q0 (F759),
#       Sub := Q with Q := Q0 (F760) and Sub := Q2 with Q2 := Q1 and
#       Q1 := Q0 (F761), Q0 := Hq B an application, set the r-same flag,
#       since the base's reading reads an object of a module the
#       environment holds as an application whatever chain names it; the
#       same chain of three ending at the structure P0 (F762) leaves it
#       clear. Each names ax, as Print Assumptions does (rsame_pin).
#       F801 to F810 (GapW.v) read through a functor application an object
#       that Print Assumptions names, or, on F809 and F810, a field that rule
#       4 names where Print Assumptions is closed: a typed alias or a sealed identity
#       application of a module that an application's result type writes as
#       a structure (F801, F802) and the direct path (F803); a copy whose
#       hidden body aliases K to a module another statement reaches (F804);
#       a manifest in an unchecked manifest's own type (F805, F806); an
#       application manifest whose argument lives only in a declared type
#       (F807, F808); and a declared type's sealed structure, whose body the
#       kernel does not check, read through an application (F809, F810).
#       F811 to F822 (TextRoute.v) read the routes on which an entry could
#       come from a type's text, a declared module's own type or a module
#       below an application. GapW.v and TextRoute.v say what each names.
#       F823 and F824 (ManChain.v) read a chain of typed manifests, each
#       in a declared module's type and none checked by the kernel:
#       through R := Id D1 the report names each K.c of the chain beside
#       ax, since each is a parameter that closes nothing (F823, pinned),
#       and directly, with no application, it is the base's, ax (F824).
#       Both pin their r-same line (rsame_pin).
#       An F row and U4 to U9 also need, at each width, rocqchk -compare on
#       a theorem thm_<id> : nat proved by the statement to record exactly
#       the axioms and flags of the row's report block, with the verdict pass
#       exactly when both are empty, and a failure's reason naming the first
#       of them. F31 and F33 are read in two -compare
#       runs, the library T.Lib checked in the first and pre-checked in the
#       second; F32 loads T.Lib with -norec, which has no -compare form. E1
#       also needs the warning that names the opaque body it cannot read.
#   S1 to S14  one forged copy of misc/rocqchk-walk-stop/Stops.v (S1 to
#       S8, S12), misc/rocqchk-functor-loop/Loop.v (S9) or this test's Cyc.v
#       (S10, S11, S13) or Forged.v (S14), written by that test's forge.ml,
#       whose rocqchk -o still refuses with that shape's own stop, except
#       S13, whose cycle is an alias in a declared module's type that
#       rocqchk -o does not read, and S14, whose forged resolver makes X
#       another name for R := X.FF Z, which only the copy decision follows,
#       so that their -o prints a summary where the report's walk stops: at
#       S14, the resolution of R meets itself, answers no body there, and
#       the statement names the field R.q that ST leaves without a body. The statement
#       runs beside
#       F1's, under -d statement-report-walk: the report checks above (not
#       Print Assumptions or -compare), the walk line's stop text, and F1's
#       lines equal to those of F1 alone. S12's functor applies itself to a
#       module of its argument, so that the reading of its application, in
#       rocqchk -compare's earlier closure as in the walk, ends only at a
#       bound on the reads that take arguments.
#   L2  an honest chain of 3000 aliases Q1 := A ... Q3000 := Q2999 in 40
#       nested modules of a sealed functor's body, read through R := F Z:
#       the statement names A.loop and Q3000.loop, one declaration, so the
#       report names one flag, on T.Hid.R.A.loop, at -j 1 and -j 2, and no
#       reading refuses a path (no "same module" debug line) (hr_row).
#   L3  rocqchk -compare on T.Ord, whose sealed O : SIG implements M by an
#       alias at the end of two hidden chains (1000 links to Q1500.Sub,
#       then 1500 from Q1500 to P0) in 40 nested modules, which reaches the
#       axiom ax, and whose z reads the second chain alone; the config
#       permits the parameter O.M.c and has the theorems thmA := O.M.c and
#       thmB := O.z, in both orders, at -j 1: thmA fails naming the
#       hidden ax as not permitted, in each order, and the report on both
#       statements gives the same lines in both orders, with no refusal
#       (ord_row).
#   W1  ord_row on T.W1: L3's shape with one chain of 2500 aliases in 40
#       nested modules, M := D1...D40.Q2500.Sub: thmA fails naming
#       O.D1...D40.P0.Sub.ax as not permitted, in both orders.
#   Q2  hr_row on T.Q2: a sealed O : SIG whose F (X : S0) : OUT, which SIG
#       declares, holds A, whose loop bypasses the guard check, and the
#       aliases Q1 := A ... Q4000 := Q3999, read through R := O.F Z in 40
#       nested modules of E : OUT: h := E.y names one flag, on
#       E.D1...D40.R.A.loop.
#   Q3  hr_row on two libraries: T.Q3Z holds Q2's F, unsealed, and the
#       functor aliases F1 := F ... F65 := F64; T.Q3A reads it through
#       R := T.Q3Z.F65 T.Q3Z.Z in 40 nested modules of E : OUT: h := E.y
#       names one flag, on E.D1...D40.R.A.loop.
#   W5  hr_row on T.W5: the sealed aliases Q1 : ST := Q0 ... Q2000 : ST :=
#       Q1999, read from the first to the last: s names Q0.ax, within 60 s
#       at -j 1 and -j 2; the time of each run is printed.
#   W6  hr_row on T.W6: one public field w, 8000 hidden definitions and
#       8000 sealed aliases below a functor application. Repeated reads must
#       reuse link ends: ordinary (non-debug) reports of s name only
#       R.Box.Q0.ax and no flags within 10 s at -j 1 and -j 2.
#   W7  hr_row on T.W7: in F's body, B0 : T sealed and the aliases B1 := B0
#       ... B10 := B9, read through R : TR := F A. View_rule.typed_inside
#       asks each question once: thm is closed within 10 s at -j 1 and -j 2.
#   W8  hr_row on T.W8: Declare Module DA : T, where T writes Sub := App.Y
#       and App := F A0, and thm reads a field 28 modules below DA.Sub.
#       Fields that cannot be read are kept as such: thm is closed within
#       10 s at -j 1 and -j 2.
#   S43  a second copy of Stops.v forged as S3's (implementation-cycle),
#       run as S1 to S14 are: the statement names Up.C.p and W.C.p, where
#       W : HasC := Up, two names whose links both lead into the
#       forged cycle. The report names both, since the resolution of a name
#       that meets a link it already followed gives the name's own path
#       (Field_owner.resolve_path), not the path reached in the cycle.
#   S44 to S47, Q1  Growth.v, forged by this test's forge.ml (shape
#       growth): B.K := B and B.A := B.K.K.A, so that each read of B.K...K
#       strengthens B into a path two labels longer, admitted beside T.Ok.
#       The request files [s_flag], [s_ax], [s_flag; s_ax], [s_ax; s_flag]
#       and [s_ax; s_ax]. -o alone refuses at the alias cycle with exit 1,
#       under refusal's limit of 120 s; every other run ends within 60 s:
#       the four runs of S15 to S42 each give one block in which s_flag's
#       lines are those of the reading that does not enter functor
#       applications, the flag on B.A.loop,
#       and s_ax's name the sealed parameter B.A.ax; under
#       -d statement-report-walk, s_flag's reading refuses B.K.K, whose
#       prefix B.K holds the same module ("same module T.Growth.B.K.K:
#       T.Growth.B.K"), and s_ax's also B.K, whose prefix B does; at Q1,
#       each of the two requests prints its own refusals; -compare at -j 1
#       and -j 2 with nothing permitted fails each statement with
#       cmp_reason_of's reason (g_row).
#   S48 to S51  Typed.v, forged by this test's forge.ml (shape typed):
#       growth's links in the body of the sealed functor F, read in the
#       application R := F Z, admitted beside T.Ok. The statements read R.y
#       and R.y_ax, which F's type leaves without a body, so the report
#       asks whether the term was typed inside the module of R.B.A.loop
#       (View_rule.typed_inside), which follows R.B.A's links. The
#       request files and the runs are S44 to S47's (g_row), but -o alone
#       prints its summary with exit 0, since the summary reads none of B's
#       aliases; each statement gives the table's sets, and the runs under
#       -d statement-report-walk print "same module T.Typed.R.B.K.K:
#       T.Typed.R.B.K".
#   S52 to S55  Resolve.v, forged by this test's forge.ml (shape resolve):
#       S48 to S51's library and statements, with B.K no kernel alias of B.
#       The report names what the statements reach once by the declaration
#       each name stands for (Field_owner.resolve_path), which follows
#       R.B.A's link to R.B.K.K.A and the strengthened aliases of R.B.K...K.
#       The runs are S48 to S51's, with "same module T.Resolve.R.B.K.K:
#       T.Resolve.R.B.K".
#   S56  Outer.v, forged by this test's forge.ml (shape outer): in the body
#       of the functor F, X := B and A := F.X.R.C, where B.R := F Z and
#       C := Id A, so that in B.R the resolution of C is B.R.A, that of A
#       is B.R.X.R.C, that of B.R.X.R.C is B.R.X.R.A, and so on. The
#       statement s := Q.y, Q := G Z, reads P.d, P : PT := B.R.C, in its
#       implementation: the report resolves P, whose reading refuses
#       B.R.X.R, whose prefix B.R holds the same module, and under
#       -d statement-report-walk it resolves each module its answers lead to
#       (Module_reading.resolve_outermost). The runs are S52's; the
#       statement is closed, and -compare fails it, with and without the
#       flag, with the reason that names that refused path; -o alone
#       refuses at the step bound.
#   S57 to S61  Back.v, forged by this test's forge.ml (shape back, Outer's
#       forge): the request files [s_ax], [s_y], [s_flag], [s_ax; s_y;
#       s_flag] and [s_flag; s_y; s_ax], run as S56 is; s_ax names
#       B.R.A.ax and Placeholder.ax, s_y Placeholder.ax and Y.ax, s_flag
#       the flag on B.R.A.loop, and under -d statement-report-walk each
#       reading refuses B.R.X.R, whose prefix B.R holds the same module;
#       -o alone refuses at the step bound on B.R.X.R.C.
#   S62  SealStop.v, forged by this test's forge.ml (shape seal-stop):
#       Rs := Id Rs, so the walk of the sealed Na : U, implemented by Rs,
#       stops, while U's text writes Sub : SC := X, which ties Na's Sub to
#       X in nothing the kernel records. s62 := Na.Sub.c names the sealed
#       parameter Na.Sub.c: past the stop the walk reads no implementation
#       of Na.Sub, and the text's alias, which stands for no implementation
#       (mod_impl.mli), does not make Na.Sub.c a name of X.c (V35 checks
#       that). Run as S1 is.
#   S63  Chain.v, written by this test (R<i> := X<i>.FF Z for i = 1 to
#       10000) and forged by its forge.ml (shape chain): X<i>'s delta
#       resolver maps X<i> to R<i+1>, so resolving R1 nests 10000
#       resolutions, none a repeat. [s; c] in one request, at -j 1, under
#       the stack limit the test inherits (no ulimit here): rocqchk exits 0
#       and s and c each name nothing.
#   W2, W2b  W2.v, forged by this test's forge.ml (shape w2, growth's
#       forge), whose X : AT := B.A, G (Y : AT) := X and Z : AT :=
#       G Placeholder read B.A through an alias and through a functor's
#       expression: the request files [s_ax; s_x; s_z] and [s_z; s_x; s_ax],
#       run as S44 is: s_ax names B.A.ax, s_x X.ax and s_z Z.ax, the sealed
#       parameter each reading stops at, in both orders.
#   V3  S14's forged library: the report under -d statement-report-walk at
#       -j 1 on [s] and on [s; s2], s2 a second request for s: both give
#       S14's lines, and the second run resolves R twice as often, so that
#       no cache kept the node or the resolution that the stop of R's
#       resolution decided (probe_runs).
#   V7  C7.v, forged by this test's forge.ml (shape c7): K : BT := P made
#       K := B, its type kept, and R := B.FF Z made R := B.K.K.FF Z, so that
#       the walk asks the resolution of B.K.K, which holds K's module twice
#       and is refused. [s; t] and [t; s] at -j 1 and -j 2 give the same
#       lines, s naming R.q and t closed, and R's resolution, which that
#       refusal decided, is not kept (probe_runs).
#   V8  ChainStop.v, forged by misc/rocqchk-walk-stop/forge.ml (shape
#       alias-two-cycle): Ping := Pong and Pong := Ping, with the chain of
#       aliases W2 := W1 := Ping that leads into that cycle and the honest
#       chain H2 := H1 := Defines beside it. [s_ping; s_chain; s_honest]
#       and [s_chain; s_ping; s_honest] at -j 1 and -j 2 under
#       -d statement-report-walk give the same lines, s_ping naming Ping.p,
#       s_chain W1.p and W2.p, and s_honest closed; every walk line of
#       Ping, W1 and W2 stops at the cycle, and every walk line of H1 and H2
#       answers Defines: the chain resolved after a stop on it meets the
#       stop again in a walk of its own, and no walk answers it from a chain
#       end that a walk which stopped kept (Mod_impl.resolve keeps none).
#   V19 MemoLeCycle.v, forged with memo-le-cycle: ascribed D1.P := D2.Q
#       and D2.Q := D1.P form an untainted alias cycle, with R := Id D2.Q
#       reading D1.P.Y.v (public body naming ax, implementation tt) and
#       D1.P.b reading Z.z. Asking D1.P first poisons link_end of D2.Q if
#       a cycled answer is kept, anchoring D1.P.Y in R's typing modules.
#       Each statement must match its standalone lines in every order, at
#       both widths and in both debug modes (r-same), and give the table's
#       sets: read_at names ax alone, since the link test reads the forged,
#       unchecked D2.Q : QT := D1.P in its type QT, which defines
#       a := D1.P.Y.v, so R.a has a body and the forged cycle is never
#       entered; read_ba names nothing.
#   V20 MemoSeen.v, forged with memo-seen: the sealed B's hidden K := Seed
#       becomes K := B, keeping K's type. R's two fields read K.Y.c and
#       K.K.Y.c in the same typing context. An answer for K.Y is first
#       read with no seen module, then with K seen, or in the reverse
#       order. Each statement's complete lines must equal its standalone
#       lines in every order, at both widths and in both debug modes, and
#       give the table's sets: read_at names nothing, read_ba B.K.K.Y.c and
#       ax: the same-module rule refuses B.K.K, and the reading does not go
#       past that refusal into the declared type, so it names the kernel
#       text's parameter B.K.K.Y.c.
#   V21 MemoTaintLe.v, forged with memo-taint-le: B.K := B and
#       M : MT := B.K.K.K, read through the identity application
#       Mi := Id M in Q1 := Mi.F A and Q2 := Mi.F A. B, the structure
#       the walk reads as Mi's implementation, declares the functor F
#       whose body holds closed x := Z.z, so Mi, which encloses F's
#       declaration there, is among the modules the terms of Q1 and Q2 were
#       typed inside, and link_end on Mi follows Mi's link to M and M's
#       to B.K.K.K, whose reading refuses B.K.K. Each statement's only
#       route to that refusal is that link_end, from typing_modules.
#       rocqchk -compare on [read_at], [read_ba], [read_at; read_ba] and
#       [read_ba; read_at], nothing permitted, at j1, j2, d1 and d2: each
#       statement must keep its standalone complete record in every order,
#       the failure on B.K.K's refusal with no axiom or flag (memo_rec).
#   V22 MemoTaintTi.v, forged with c7: B.K := B and R := B.K.K.FF Z with
#       closed sort-only c : Type := Prop, read by Q.a and Q.b in Q := F E0.
#       Each statement's only route to B.K.K's refusal is typed_inside on R
#       with no seen hit. rocqchk -compare on [read_at], [read_ba],
#       [read_at; read_ba] and [read_ba; read_at], nothing permitted, at
#       j1, j2, d1 and d2: each statement must keep its standalone complete
#       record in every order, the failure on B.K.K's refusal with no axiom
#       or flag (memo_rec).
#   V23 NoneStack.v, forged with none-stack: Z := D.P, Q := Z.X and, in
#       D's type, the functor alias P := Q.K. Read while Q's fields are
#       computed, Z has none; read with nothing computed, its chain ends at
#       Closed, whose c has a body. read_ba names Z.c at the root, which
#       computes Q, and Z under it, before Z.c is read; read_at reaches Z.c
#       through R := F E0. order_rows at both widths and in both debug
#       modes: each statement is closed, alone and after the other, so no
#       run keeps or reuses Z's stack-dependent none (memo_orders_row).
#   V24 to V27  SealFb.v, forged with declared-no-g: the stored type of the
#       declared functor DF declares no G, so the walk finds O.G, where
#       O : USG := DF N, in no implementation and no declared type, and
#       reaches the environment's entry, USG's text, which aliases G to X0.
#       That text stands for no implementation, at O.G or below it
#       (mod_impl.mli), so R := O.G N names R.q (V24, f), and the
#       applications read through R's type ST name their c: Rh := R.H N
#       (V25, fh) and Rk := R.K.F N (V26, fk), though ST aliases H and K to
#       modules whose bodies give c; Rp := R.P.F N names Rp.c too (V27, fp).
#   V28 SealStopIn.v, forged with seal-stop: S62's shape, U's Sub a
#       structure in U's text that holds Inner : SC := X. s names the
#       sealed parameter Na.Sub.Inner.c, past the stop.
#   V29 to V32  SealFbO.v, forged with declared-no-g: SealFb's shape where
#       X0 and each functor reached through USG's text give their field an
#       opaque body while each statement's module is sealed by a type that
#       hides it, so that taking that text for an implementation would
#       close the statement: f names R.q (V29), fh Rh.c (V30), fk Rk.c (V31)
#       and fp Rp.c (V32).
#   V33 to V36  SealStopId.v, forged with seal-stop: S62's and V28's shapes
#       with Na : U := Id Rs, an ascribed identity application, so the
#       reading of Na's own link stops and goes down to Na.Sub, whose
#       environment entry is U's text: s names Na.Sub.c (V33), si
#       Na.Sub2.Inner.c (V34), neither closed through X.c. s2 and si2 also
#       use the axiom X.c, and the report names one name per declaration,
#       so each names both (V35, V36): the text's alias does not make
#       Na.Sub.c a name of X.c.
#       V24 to V36 run as an F row's report, at -j 1 and -j 2, with no
#       Print Assumptions or -compare, which a forged library cannot feed
#       (forged_row).
#   V37, V38  MemoCycT.v and MemoCycU.v, forged with memo-le-cycle: V19's
#       cycle D1.P := D2.Q, D2.Q := D1.P with two declared types, KT1, which
#       leaves c without a body, and KT2, which defines it (V37: P : KT1,
#       Q : KT2; V38 the other way). read_at and read_ba read the cycle
#       through Id, read_d and read_e directly. Each statement must match
#       its standalone lines in every order, at both widths and in both
#       debug modes, as on V19, and give the table's sets: the statement on
#       the side whose type is KT1 names that side's parameter, D1.P.c in
#       V37 (read_at, read_d) and D2.Q.c in V38 (read_ba, read_e), and the
#       side whose type defines c names nothing.
#   V39, V40  the same libraries: rocqchk -compare on [read_at], [read_ba],
#       [read_at; read_ba] and [read_ba; read_at], nothing permitted, at
#       j1, j2, d1 and d2: each statement must keep its standalone complete
#       record in every order, as on V21.
#   V41, V42  IdChain66.v, compiled and not forged: F817's and F818's shape
#       with 66 identity applications, on which Print Assumptions does not
#       end. Each runs as an F row's report, at -j 1 and -j 2, with no Print
#       Assumptions or -compare (forged_row): s names Ou.Sub.oa, the
#       constant Print Assumptions names on F817, and sz nothing.
#   G1 to G9  cases of BET-1404's cross generator, one library each,
#       G_<axis>_<maker>.v, its header naming the generator's settings.
#       G1 to G8 are its seeded slice (seed 1404): applications below a
#       copy, one level with each of the generator's three link forms (G1
#       to G3), two (G4) and three (G5); and a module sealed by ascribing an
#       application of a declared functor whose sealing type gives the
#       functor as an alias (G6), a body with an opaque field (G7) or a
#       declared module with one (G8). G9 reaches G6's shape through a
#       functor's parameter typed by the sealing type (maker op). Each
#       statement f is read alone at -j 1; apart from a run that does not
#       exit 0 with one report block, the row fails only where Print
#       Assumptions names a label the report lacks (bar_row), so a later
#       reading that names more on a copy route keeps it passing.
#   G10 to G53  cases of BET-1404's manifest axis (gen_copy.py CROSS_MAN,
#       slice_man.py --seed 1404), one library each,
#       G_man_<form>_<target>_<depth>.v, its header naming the case: a
#       manifest that a declared module's own type writes, read below it.
#       G10 to G17 read through an application of a functor declared with
#       no body, one or two levels below each manifest the kernel does not
#       check: a typed functor alias (G10, G16), an untyped one (G11, G17),
#       a typed module manifest (G12), a typed application (G13), a typed
#       identity application (G14) and an untyped application (G15), whose
#       target is an application (G10, G11), another manifest (G12, G17), a
#       structure (G13, G15) or a sealed submodule (G14, G16). G18 to G21
#       are the classes the axis found below Print Assumptions at the fix's
#       v26 and v28: a typed identity application of an application, read
#       through an application (G18) and through a declared module (G19),
#       and a functor applied below a typed (G20) or untyped (G21) identity
#       application of another manifest. G23 is a control, an untyped
#       module alias, which the kernel checks, of another manifest. G24 is
#       Sub : MT := Id Y read at a declared module: the base reads the
#       application Id Y and names Y's reach alone, so r-same does not keep
#       that, and the report names the parameter beside it. Each runs as G1
#       to G9 do. G22 reads N.c below a typed module manifest whose target
#       is an application, Sub : MT := Q with Q := Hq B, at a declared
#       module: the base's reading tries Q's application and gives up, so
#       r-same does not bind (architect, 0283f7da: a try counts), and the
#       report names the declared parameter beside ax, where the base named
#       the parameter alone; one level below F716's shape. G25 to G34 are
#       one case of each value
#       the axis's extension adds, each below Print Assumptions at the base
#       (slice_man.py --xforms forms-man2.txt), and run as G1 to G9 do: an
#       alias (G25) and an identity (G26) of an application as the
#       target; D declared in a sealed functor's body, R := F A (G27), in a
#       sealed module O : OT (G28, an untyped identity application read
#       through a functor) and R := IdU D (G29, a functor read below);
#       UD0 with Module Sub := T (G30, an application submodule N := Gn B
#       below another manifest); an alias (G31), a sealed (G32) and an
#       application (G33) submodule in the target; and a manifest written
#       inside a submodule M of UD (G34). G35 is the extension's class 5
#       (mu rn-seal-d1p.ax): Sub := Y.Sb, an untyped alias of a sealed
#       Y.Sb whose hidden N := Gn B the base's reading tries and gives up
#       on, so r-same does not bind (architect, 0283f7da: a try counts) and
#       the report names ax, as Print Assumptions does; the base named the
#       sealed parameter Y.Sb.N.c alone. G36 to G53 read the typed identity
#       manifest Sub : MT := Id D2.K, with D2's type writing K : MT := Y,
#       one library each, G_man_it_*.v or G_mx_it_*.v: through R := DF A
#       (G36 to G42, G44, G45), the declared D (G43), D declared in a
#       sealed O : OT (G46 to G49) and in the body of a sealed functor,
#       R := F A (G50 to G53), one or two levels below Y, whose leaf is an
#       axiom, a closed body or an opaque proof, or sits below an
#       application N := Gn B (G42, G43) or a sealed N : CT (G44, G45).
#       Each must name every label Print Assumptions names and the
#       declared parameter its row lists, the statement's own constant
#       (rule 4).
#   G54 to G68  one library each, G_cls_<shape>.v or G_cyc_<typing>.v, its
#       header naming what it reads. Together they hold a sealed structure
#       with a body in a declared module's own type, targets that only a
#       declared module's type holds, depth 3 and a manifest written in the
#       manifest's own type, a declared module in an ascribed alias or
#       application, a leaf reached through a sealed application or that
#       is itself an axiom, and links in a copy's hidden body (each seal
#       and link form) read at top level, in a functor body applied
#       elsewhere, and through a typed alias or a sealed identity
#       application of the copy. G54 to G64 run canon_row: Print
#       Assumptions and the report compared as kernel constants, the r-same
#       line of -d statement-report-walk, the parameter rule 4 or a copy's
#       text asks for, and the statement's lines beside another statement
#       in both orders. G65 to G68 run cyc_row on a cycle of typed
#       manifests, one row per typing.
#   G69 to G73  one statement each, f, of five libraries G_cls_<shape>.v,
#       each read through a declared or sealed module's text: f must name
#       what Print Assumptions names and, beside it, the parameter rule 4
#       or the copy's text gives. G69 reads S.c below O : U := Ou B, whose
#       hidden body writes K := Id D2.K with D2.K : MT := Y; G70 reads S.c
#       through R := IdU D, D's type writing Sub : MT := Y; G71 reads
#       O.D.Sub.N.c, Sub : MT a sealed structure with a body in D's type;
#       G72 reads S.M.c through Sub : MT := Id Y in D's type, three levels
#       down; each of these four reaches the axiom ax. G73 reads S.M.c
#       three levels below the sealed O : U, whose hidden body writes
#       K := Id D2.K, with Print Assumptions closed, so f names the
#       parameter alone. Each runs canon_row, with fw as f's pair.
#   V9  ColdGate.v (T.ColdGate, no functor application read): M : OT := D.N,
#       where the declared module D's type writes N := Q.Sub and Q := B
#       seals Sub's x through the external unsafe G.f while B.Sub's x uses
#       its own unsafe f. The walk of M stops at D.N, held as the alias
#       Q.Sub, which the reading follows to B.Sub only once Q's walk is known
#       to take no step; Q is resolved there on demand, so M.x alone, after
#       wrapped := M.x, before it and twice, at -j 1 and -j 2 under
#       -d statement-report-walk, gives the same lines, the base checker's:
#       unsafe-fixpoint on T.ColdGate.M.f, and wrapped the same.
#   V10 DeclSub.v (T.DeclSub, no functor application read): M3 : MT0 := D.Sub,
#       where the declared module D's type writes Sub := P.Sub0 and
#       P : OT0S := P0. The walk of M3 answers module D.Sub; D.Sub's
#       walk answers no body, and M3.In's answers module P0.Sub0.In,
#       all in 0 steps. In the statement report,
#       s := M3.x0 names the flag on T.DeclSub.P0.f0 and s2 := M3.In.y is
#       closed, as the base checker gives them: each alone and in both
#       orders, at -j 1 and -j 2, with -d statement-report-walk and without.
#   V11 ClassProbe.v (T.ClassProbe, no functor application read): fourteen
#       statements over aliases of P0.Sub0, P.Sub0, D.Sub and D2.Sub, s2 and
#       s9 on V10's site. Each alone, all in order and in reverse, at -j 1
#       and -j 2, with the flag and without, give the base checker's lines:
#       the flag on T.ClassProbe.P0.f0 and no axiom.
#   V12 Active.v, forged by this test's forge.ml (shape active): the
#       declared module D's type keeps X's and Y's unsealed (linked) types
#       and resolvers, but X := X0 and Y := Y0 become X := P.K and Y := C.K.
#       The walks of C : H := D.X and P : H := D.Y read the linked aliases
#       D.X and D.Y on in Mod_impl.reached, through the declared fallback
#       Mod_impl.declared_link_at, and stop the cycle in Mod_impl.resolve.
#       P.x and C.x alone, in both orders and repeated, at -j 1 and -j 2,
#       with the flag and without, each stop and name T.Active.P.x and
#       T.Active.C.x.
#   V13 ActiveSealed.v, forged by this test's forge.ml (shape active):
#       Active.v with X : HX := X0 and Y : HY := Y0 ascribed in DT (not
#       kernel-linked, so Mod_impl.declared_link_at leaves them to alias_end).
#       C : H := D.X and P : H := D.Y then lead into each other while their
#       fields are being computed. The link is left without a refusal, but
#       taints the computation so that no cache keeps its fallback fields.
#       P.x and C.x alone, in both orders and repeated, at -j 1 and -j 2,
#       with the flag and without, each give the same closed lines.
#   V14 IdCycle.v, forged by this test's forge.ml (shape idcycle): the
#       linked alias X := X0 in the type of the declared module D becomes
#       X := R, with R : S := Id D.X. The walk of R applies Id, reaches D.X
#       with no argument left and reads D.X's own expression after the
#       application (Mod_impl.read_reached), which leads back to R: every
#       walk line of R is that stop, in 5 steps. R.x and the closed z, alone,
#       in both orders and with R.x repeated, at -j 1 and -j 2, with the
#       flag and without: R.x names the sealed parameter T.IdCycle.R.x.
#   V15 FieldIndex.v, a small instance (n = 6) of the family that hides
#       Q1 to Qn behind Box : BT, which exports w1 to wn: v5 and v6 read
#       w5 and w6, whose dedup keys read BT's fields by label
#       (Field_owner's index). [v5; v6], [v6; v5] and [v6], at -j 1 and
#       -j 2, with the flag and without, each name T.FieldIndex.Box.Q0.ax,
#       as the base checker does.
#   V16 AltView.v: two declaration views of one path, B.N, read in turn
#       by Field_owner (S's N : SN declares loop without a body, while F's
#       body writes N : SNB := A.N with a flagged body of its own). s reads
#       both loops, t reads B.N.loop and u reads A.N.loop. Each is tested alone,
#       s and t in both orders and repeated, and u also in mixed requests.
#       At -j 1 and -j 2, with the flag and without, the reports name both flags
#       for s, B.N.loop for t and A.N.loop for u.
#   V44 DupImpl.v, forged by this test's forge.ml (shape dup-label): M's
#       implementation holds the label a twice, a := ax1 then a := ax2.
#       s := M.a reads that implementation, and the report is the base's,
#       which takes a label's first field: ax1. Run as V24 is.
#   V45 every library of the F, G and V rows, each once, with all the
#       statements its rows name in one request, at -j 1, with and without
#       COQ_TEST_SUITE_STATEMENT_REPORT_SELFCHECK=1, on the normal route (no
#       -d statement-report-walk). Under the switch the checker compares
#       the origins that two readers give one module and exits 1 on a
#       disagreement. Both runs exit 0, their report blocks are the same,
#       and the run under the switch prints once
#       "rocqchk: statement-report self-check: <n> modules compared", with
#       n = 0 for exactly the libraries of selfcheck_zero and n > 0 for
#       every other, so a checker that ignores the switch fails the row on
#       every library, and a library that leaves the list in either
#       direction fails it. The list: DupImpl, whose one statement reads
#       only the structure M, which a lookup alone reads and no walk
#       visits. A library the row finds no compiled file of fails it. The
#       line "names V45 <library>" gives n and whether the blocks are equal.
#   V46 SealCyc.v, forged by this test's forge.ml (shape self-identity):
#       R := Id R, so the fields of the sealed O : U, implemented by R,
#       cannot be read, while U's text writes Sub : US with c := tt.
#       s := O.Sub.c is read past the cycle with no implementation of
#       O.Sub, the text's body standing for none: the report names O.Sub.c.
#       Run as V24 is.
#   V43 CacheFlag.v: h and g read the unchecked typed manifest
#       K : KT := Y of P.D and P.D2, where the sealed P's implementation
#       holds Q := Id X and the aliases D := Q.D and D2 := Q.D2, so only
#       the base's reading of P.Q's fields applies a functor; k reads it at
#       X.D2, with no application. h and g alone each set their r-same
#       flag through that application, and k's is clear; g after h finds
#       P.Q's fields kept and must take the attempt kept with them. V43 is a
#       regression row: a cache that drops that attempt clears g's flag, but
#       g's report stays P.D2.K.c and ax, since the walk of P.D2 names the
#       declared parameter whatever the flag. Each is tested alone, h and g in
#       both orders, and k with g in both orders, at -j 1 and -j 2, with
#       the flag and without.
#   V47 to V59  seven libraries, G_cls_*_xa.v, where C : MT := R.K or
#       C2 := IdK R.K, read at top level, has a field whose implementation
#       ends at an axiom, R a copy: fl reads C.<path>.c and fi
#       C2.<path>.c, constants of their own, since C and C2 are sealed
#       owners. Print Assumptions names that constant, and the report must
#       name it and, beside it, what R.K reaches: R.K.<path>.c, or
#       Y.Sb.N.M.c below K := Id Y.Sb (V58, V59). One row for each of fl
#       and fi: G_cls_hb_so_in_str_d1m_xa (V47, V48),
#       G_cls_hb_so_ta_str_d2m_xa (V49, V50), G_cls_hb_sd_ua_decl_d0_xa
#       (V52, V53), G_cls_hb_sd_ia_appl_d0_xa (V54, V55),
#       G_cls_hb_sd_ga_appl_d0_xa (V56, V57) and G_cls_hb_sn_ia_seal_d2m_xa
#       (V58, V59); G_cls_hb_sp_ua_appl_d2m_xa has V51 for fl alone, beside
#       G63, which reads fl and does not ask for R.K's reach. Each runs
#       canon_row, what R.K reaches as its parameter and f as its pair.
#   V60 RefText.v, forged by this test's forge.ml (shape refused-parent):
#       in the structure B, which declares D : DT, the sealed
#       K : KT := Placeholder becomes K := B, so the reading refuses B.K.K,
#       whose prefix B.K holds the same module. s reads B.K.K.D.E.c, a child
#       of that refused parent, which the environment holds as KT's text,
#       E : CT with c bodiless, while D's own type gives E c := tt. The
#       reading takes the text, not the declared module's entry, past the
#       refusal, so the report names B.K.K.D.E.c. Run as V24 is.
#   V17 CopyArity.v, CopyType.v's shape (F655, F657) forged by this test's
#       forge.ml (shape copyarity): O's stored type U gives Sub.FF a second
#       parameter, Declare Module FF (X Y : E) : ST, while O's hidden
#       Sub.FF (X : E), R := N.FF X in the body of the sealed Wrap and
#       R2 := N2.FF Z keep one, and each field keeps its body. The copy
#       decision reads FF in O's type, whose parameters do not fit the one
#       argument, a shape only a crafted library holds: the copy keeps the
#       renaming of FF's path alone (Mod_impl.copy_verdict) and does not
#       stop. s := W.value, W := Wrap Z, names W.R.q, which ST leaves
#       without a body, and W.R.helper, which q's declared type names;
#       d := R2.q names R2.q and R2.helper, as F655 and F657 do. s and d
#       alone and in both orders, at -j 1 and -j 2, with
#       -d statement-report-walk and without, give those lines, and each -d
#       run prints the application line of W.R where it requests s and of
#       R2 where it requests d: a copy of T.CopyArity.O.Sub.FF read in the
#       type of T.CopyArity.O. rocqchk -compare on s and on d alone, nothing
#       permitted, at -j 1 and -j 2: each fails on the first of its axioms
#       by name (cmp_reason_of), with those axioms and no flag (v17_row).
#       The row catches a copy that stops at that mismatch: such a copy
#       drops the copied fields from the report, and -compare passes.
#   V18 CopyArityParam.v, V17's shape forged the same way (shape
#       copyarity_param), except that E declares p, Z defines it, and
#       ST (X : E) declares helper and q : (fun _ : nat => nat) X.p, so
#       that q's declared type names FF's parameter X. O's stored type
#       gives Sub.FF a second parameter, while O's hidden Sub.FF and both
#       applications keep one: the copy keeps only the renaming of FF's
#       path, binds no parameter, and q's declared type then names X.p, a
#       parameter that no argument binds. The report on [s; d], s := W.value
#       through W := Wrap Z and d := R2.q through R2 := N2.FF Z, at -j 1 and
#       -j 2, with -d statement-report-walk and without: each run exits 0
#       with one END STATEMENT REPORT; each statement has one statement
#       line, of seven fields, that says not-requested and counts its axiom
#       and flag lines; and each statement's axioms include the copied
#       field, T.CopyArityParam.W.R.q for s and T.CopyArityParam.R2.q for d,
#       and the reference through the unbound X.p that q's declared type
#       names, which the report prints as T.CopyArityParam.X.p. rocqchk
#       -compare on s and on d alone, nothing permitted, at -j 1 and -j 2:
#       each fails (v18_row). The table line gives no axiom or flag set;
#       the names each statement's axioms must include are v18_row's
#       arguments. The row checks that the reading stays fail-closed (the
#       unbound reference is named and -compare fails) and does not end
#       with an error on it. A copy that drops q's declared-type
#       dependencies names no X.p and turns the row red.
#   K1, K2  rocqchk -compare on Growth's and Back's s_ok, s_ax, s_ax2 :=
#       s_ax, s_y (Back) and s_flag, with the library's sealed parameters
#       permitted and with nothing permitted, each alone, in table order
#       twice, reversed, at -j 1 and -j 2, and in both orders under
#       -d statement-report-walk: each statement has the same record in
#       every run; s_ok passes, after the refused theorems too; s_flag
#       fails on its flag, which no config can tolerate; with the
#       parameters permitted, s_ax, s_ax2 and s_y fail with the reason that
#       names the refused path (Growth's B.K, whose prefix B holds the same
#       module; Back's B.R.X.R, whose prefix B.R does), and with nothing
#       permitted on their first axiom (kp_row).
#   K3  rocqchk -compare on Outer's s, nothing permitted, at -j 1 and -j 2,
#       with and without -d statement-report-walk: the same fail in all
#       four, with the reason that names B.R.X.R, so the refusals that the
#       debug follow-ups meet change no verdict (kc_row).
#   K4  rocqchk -compare on Follow's sc alone, a cold read, with
#       T.Follow.Tm.Sub.c permitted, at -j 1 and -j 2, with and without
#       -d statement-report-walk: a pass in all four, and each -d run prints
#       "fields again T.Follow.P", so the refusal that a debug follow-up
#       meets changes no verdict (kc_row).
#   K5 to K7  rocqchk -compare on s2 of Decl6.v, compiled as T.Decl6 (K5),
#       T.Decl6w (K6) and T.Decl6wk (K7), the latter two forged by this
#       test's forge.ml (shapes decl6w and decl6wk: the alias X := W0 in
#       the type of the declared module D made X := W or X := W.K, where
#       W := D.X), with T.<library>.R2.K.c permitted, at -j 1 and -j 2
#       (kc_row): K5 fails on T.Decl6.W0.K.c; K6 and K7 pass, naming the
#       permitted R2.K.c, in every run. There the stop at R2.K.c takes the
#       earlier reading, which gives up on the cycle of names at its second
#       round ([Earlier.Guarded]), and the closure keeps R2.K.c's
#       declaration: row C40's class, a bound in front of a permitted,
#       task-declared parameter.
#   K8  CacheSeen.v, forged by this test's forge.ml (shape cacheseen):
#       B.K := B and Q := B.K.K.A, so that B.K.K.A and Q link to each other
#       and the reading of B.K.K is refused. rocqchk -compare with nothing
#       permitted on t alone, [s; t] and [t; s], at -j 1 and -j 2: s and t
#       fail with the reason "the closure refused the module
#       T.CacheSeen.B.K.K, whose prefix T.CacheSeen.B.K holds the same
#       module", in every run; and the report on [t], [s; t] and [t; s]
#       under -d statement-report-walk: each of [s; t] and [t; s] prints
#       twice the refusal lines of [t], so t meets its refusal after s as
#       alone, and no answer kept for s lets t skip it (cs_row).
#   K8b  K8's runs on CacheSeen.v compiled as T.CacheSeenA and forged with
#       B.K := B alone (shape cacheseen_acyclic): the reading of B.K.K is
#       refused, B.K.K.A's link leads to Q and Q's to Z, with no cycle, so
#       only the taint of that refusal keeps the answer of s's reading out
#       of the cache. The same assertions as K8's, with the reason "the
#       closure refused the module T.CacheSeenA.B.K.K, whose prefix
#       T.CacheSeenA.B.K holds the same module" (cs_row).
#   Y1 to Y4  statement-table depth rows on T.Deep12, T.Deep16, T.Deep20
#       and T.Deep24, generated here by deep_table_source: Two's forged
#       resolvers, an unsealed FF holding
#       a1 := Ou, and Ou's nested a2 ... aD. Each request file is
#       [c; sq; sd; c2:c], each statement closed, not-requested 0 0, with
#       no axiom or flag line. At -j 1 and -j 2, separately, the fixed bound
#       is 10 seconds wall time per run. Y2 to Y4 also run once at -j 1
#       under -d statement-report-walk, whose follow-ups compute fields
#       inside the enclosing fields computations, under the same bound and
#       with the same assertions. Nonzero exit (including 124) or no single
#       END STATEMENT REPORT fails, and so does a report block that differs
#       from the -j 1 run's. Each names line prints measured seconds.
#       Without the statement tables, the fields computations (fields_of_mp,
#       lookup_module_in_impl, plain_prefixes and chain_source in
#       module_reading.ml) read the same prefixes again at each depth, and
#       the runs of Y2 to Y4 exceed the bound: removing the statement tables
#       (mutant (f)) is the fault those rows catch; Y1 stays within it and
#       records the time at the smallest depth.
#   Y5  -o alone on T.Deep24 admitted beside checked T.Ok, at each width,
#       under the same 10-second bound: exit 0, one CONTEXT SUMMARY, and
#       identical whole summaries (summary_of). Each names line prints
#       measured seconds. This uses the summary walk, not the statement
#       fields computations.
#   Y6  order_rows "d nod" on T.Deep8: every permutation of sq, sd and c,
#       each alone and [sd; sd2:sd], at both widths under 60 seconds per
#       run. All statements are closed and have the same lines in every
#       run. The debug -j 1 [sd; sd2] run must compute T.Deep8.Q exactly
#       twice as often as [sd], and [sd] more than zero times. This is the
#       probe_runs count, taken from those order runs; it distinguishes
#       mutant (a), tables not cleared at each statement. A checker without
#       statement tables, which caches no tainted answer, passes this row.
#   Y7  TableContext.v, forged with decl6wk, K7's shape: each of both,
#       read_at (through W) and read_ba (directly through D.X) alone in
#       -compare, nothing permitted, at j1, j2, d1 and d2, under 60 seconds.
#       Every run of one statement must give the same complete record.
#       both's verdict and reason must equal read_ba's, and its axiom
#       set must be the union of read_at's and read_ba's. No unrun value
#       is pinned. The debug runs must actually walk W on read_at and
#       both, and D.X on read_ba and both. These relations also hold on a
#       checker without statement tables.
#       W's walk follows the linked alias D.X := W.K through
#       Mod_impl.declared_link_at and stops there on the walk's cycle
#       check (the implementations form a cycle, 0 steps), which taints
#       nothing; D.X's walk answers no body. This is a regression row for
#       order and union; Y10 holds the stack-dependent context.
#   Y8, Y9  TableDiagnostic.v (cacheseen_acyclic) and TableReplay.v (c7).
#       Both have read_at := Trigger.c before read_ba := R.q in s's
#       closure; the reached q and c fields have closed manifest bodies.
#       kc_row on s, nothing permitted, j1, j2, d1, d2,
#       under 60 seconds: the same complete record, fail with no axiom or
#       flag, reason "the closure refused the module T.<lib>.B.K.K, whose
#       prefix T.<lib>.B.K holds the same module". The debug runs must
#       walk Trigger before that refusal and must read R (walk or held);
#       matching empty records without these witnesses cannot pass.
#       Y8's library is built for this path: Trigger answers R.Inner;
#       resolve_outermost's diagnostic algebraic lookup asks fields_of_mp R.
#       R answers B.K.K.A; chain_source's lookup asks for the parent's B.K.K
#       fields and meets its same-module refusal while R's fields can still
#       be returned. Y9 puts it in walk_of R, via resolve_in and the copy
#       decision for B.K.K.FF, as on V7; its q has a body, so it names no
#       copied assumption. The outer diagnostic restore discards the
#       refusal record. A later ordinary fields read (Y8) or resolution of
#       R (Y9, through_application's link) must meet it again. A checker
#       without statement tables fails both with that reason, so it passes
#       their rows: taint keeps the results out of the caches. Mutant (b),
#       hits not replaying their stored refusal, turns Y9 red; Y8 does not
#       tell it apart. Y8 is a regression row for the later ordinary fields
#       read meeting again the refusal that the diagnostic follow-up's
#       restore discarded.
#       The paired labels read_at and read_ba deliberately hash equally:
#       String.hash uses base 19, and 19 * 'a' + 't' = 19 * 'b' + 'a'.
#       For constants of one module, HMap.SetMake.elements (clib/hMap.ml)
#       therefore compares the labels (KerName.compare in names.ml),
#       returns them in reverse order, and closure's List.rev_append
#       (check_closure.ml) visits read_at first. This fixes the order
#       without assuming that a hashed reference set iterates
#       lexicographically.
#   Y10 TableActive.v, forged with active, V13's shape: ActiveSealed.v's
#       declarations, then read_at := C.x, read_ba := P.x and both, which
#       reads the two, with the paired labels above (read_at first).
#       D.X := P.K and D.Y := C.K are ascribed, not kernel-linked, so the
#       walks of C and P answer D.X and D.Y in 0 steps and the reading's
#       alias_end reads the links on. Reading P while C is being computed
#       leaves the link to C.K, so those fields of P are HY's,
#       P.x := axB; reading P with nothing being computed follows the
#       chain to Z, P.x := z, closed; C is the same with HX's axA.
#       read_at's reference view resolves C (through_application) before
#       C.x is looked up, which computes P and, inside it, C while P is
#       being computed; the lookup of C.x then reads C with nothing being
#       computed. read_ba is the same with C and P exchanged, and both
#       makes both reads. Y7's runs and assertions, the debug runs walking
#       C on read_at, P on read_ba and C and P on both; and every record
#       of every run pinned to pass with no axiom and no flag.
#       A checker without statement tables, where V13's lines are closed,
#       passes these. Mutant (c), which
#       admits fields whose computation met a stack-dependent event,
#       keeps the inner C (P for read_ba), computed while P (C) was being
#       computed, and gives it to the later lookup, where nothing is being
#       computed, so read_at would name T.TableActive.axA and read_ba
#       T.TableActive.axB: mutant (c) must turn this row red.
#   Y11 TableHeld.v, forged with three_held: Three.v's cycle (P := M.Id2 Tm
#       asks Q := N.FF Z, which asks A := K.G Z, which asks P), with
#       L.H := N.FF a functor alias and L's link leading to P, not Q; then
#       read_at := Q.q, read_ba := O.q (O := L.H Z) and both, which reads
#       the two, with the paired labels above (read_at first). read_at's
#       reference view resolves Q with nothing marked: P's ask of Q stops
#       on Q's own mark, which taints the answers of Q, A and P, so no
#       run-wide cache keeps Q and the statement table does. read_ba
#       resolves O in a pass of its own: L.H's verdict resolves P below
#       O's mark, and Q and A below P's, where A's ask of P stops; the
#       pass holds the three tainted answers (held), and N.FF's verdict,
#       later in that pass, takes A from them. both makes read_at's
#       resolution of Q, then read_ba's of O, in one statement. Y7's runs
#       and assertions, the debug runs walking Q on read_at, O on read_ba
#       and Q and O on both. No unrun value is pinned. Without statement
#       tables, Q resolved
#       with nothing marked is not a copy, so read_at passes with no axiom
#       and no flag; in O's pass the held A is a copy, so N.FF is read in
#       N's type, a copy, and read_ba and both fail on the copied
#       assumption T.TableHeld.O.q ("the axiom T.TableHeld.O.q is not
#       permitted"): both's verdict and reason are read_ba's and its axioms
#       the union, and the row passes. Mutant (e), which lets resolve_in
#       take a statement-table answer under resolution marks, answers P's
#       ask of Q in both's pass of O from the entry that read_at's
#       resolution left, so A is not resolved below P's mark. N.FF's
#       verdict then resolves A afresh, where K's link reaches P's held
#       answer, the open Tm, so neither A nor N.FF is a copy and
#       O.q := tt is closed. both would then pass with no axiom while
#       read_ba fails: both's verdict and reason would differ from
#       read_ba's and its axioms from the union, so mutant (e) must turn
#       this row red. read_ba alone resolves O while the table is empty,
#       as both would with read_ba visited first; the paired labels' order
#       lets the row see the mutant, and the row asserts that order: the
#       first walk line of each -d run of both is Q's, read_at's resolution
#       coming before read_ba's of O (table_order_row).
#   Y12 TableReject.v, forged with table_reject: Two.v's forged entries
#       (P := M.Id2 Tm asks Q := N.FF Z, which asks P), with N.FF unsealed
#       and holding R := Mz.Id2 Tv; the same forged entry on the structure
#       Mz, mapping Mz to Zz := Ida C.S, where the ascribed Ida gives Zz no
#       kernel link to C.S; and the alias X := X0 in the type of the
#       declared module D made X := Q.R.V, ascribed (X : HX), so only the
#       reading's alias_end follows it (V13); C := D.X. read_at := C.S.U.d,
#       read_ba := Q.R.V.d and both, which reads the two, with the paired
#       labels above (read_at first). The library is built so that, in the
#       runs of read_at and both with -d statement-report-walk, C's fields
#       entry is refused: computing C's fields records the probe Q.R.V and
#       leaves the link when plain_prefixes fails on Q's walk, which the Two
#       cycle taints, so the entry is kept holding that probe; the link
#       chain then computes Q.R's fields; Q.R's walk answers Tv, its copy
#       verdict at Mz.Id2 asking Zz's resolution, whose walk answers C.S;
#       that resolution's debug follow-up asks C's fields while Q.R is
#       being computed, the entry's probe lies below Q.R, and C is computed
#       afresh. Y7's runs and assertions, except that both's verdict and
#       reason are read_at's; the debug runs walking C and Zz on read_at,
#       Q.R on read_ba and the three on both. No record is pinned; the runs
#       give read_at's failure on T.TableReject.D.X.S.U.d, read_ba's on
#       T.TableReject.Tv.V.d and both's on the two. Y12 is a regression row
#       for one record per statement, both's read_at verdict and reason, the
#       union and those walks on a library whose debug runs refuse a kept
#       fields entry: no line of the debug runs shows that the refusal
#       branch ran, and a reading that takes the kept entry whatever its
#       probes gives the same output.
#   V1, H1 to H7  honest libraries that this test writes (the functions
#       between "honest families" and "end of the honest families" say what
#       each holds): V1, an honest input to the walk node's rule; H1, a
#       stored functor-result copy whose alias reaches a module declared
#       after the functor; H2, strengthening's synthesized alias; H3, a
#       functor that an expression defines, read under a later argument,
#       and Rep.v's Apply AF Z; H4, a nested with Module; each of H1 to H4
#       at depths 1, 2, 8 and 40 and in the forms plain, sealed, hidden in a
#       functor body, included and an alias of an alias; H5 and H6, a
#       module that the type of a prefix the reading cannot read gives as
#       a sealed alias or a declared module, through an application of a
#       functor with a body, of one declared with no body, through a
#       functor alias and through an alias of one, each in three variants;
#       H7, a functor read inside its own application. At -j 1 and -j 2
#       under -d statement-report-walk and at -j 1 without it, every run
#       ends with exit 0 and the same block, no reading refuses a path, and
#       each statement names the axiom that its definition reaches through
#       the implementation; Print Assumptions' names are printed beside
#       them. H5 and H6 also run rocqchk -compare on each statement with
#       nothing permitted and with the constant its definition names
#       permitted: a plain statement passes; one of H5m passes with that
#       constant permitted; every other fails naming the axiom the report
#       names as not permitted (h_row, h56_row). H5x's and H6x's report
#       name A.ax, which Print Assumptions does not: the reading that does
#       not enter functor applications reaches it through the type's
#       K := A, and the union guard keeps it, so -compare fails closed.
#   S15 to S42  Two.v, Three.v, Held.v or Follow.v, forged by this test's
#       forge.ml (shapes two, three, held and follow) so their resolutions
#       ask each other round a cycle, admitted beside the checked library T.Ok. Two.v
#       (S15 to S19): the resolution of P asks that of Q and the resolution
#       of Q asks that of P; the request files [sq], [sp; sq], [sq; sp],
#       [sq; sq] (the second request named sq2) and [sp]. Three.v (S20 to
#       S26): P asks Q, Q asks A and A asks P, and O, outside the cycle,
#       asks Q; the request files [sq], [sp; sq], [sa], [sp; sa], [so],
#       [sp; so] and [sq; so].
#       Held.v (S27 to S34) makes P's verdict resolve U, then W through
#       U.V. U first resolves Q under P's mark; W then reads that held Q
#       answer. Its reader must inherit the stop too. The requests are
#       [sw], [sp; sw], [sw; sp], [sw; sw], [sp; sw; sw], [sp; sq; sw],
#       [sq; sw] and [sp], and each statement is closed.
#       Follow.v (S35 to S42) maps M to X := Id3 P.Sub.Y, where Id3 is
#       ascribed and P := M.Id2 Tm. The debug follow-up for X must wait
#       until P's resolution returns: otherwise reading P.Sub.Y's entry
#       caches fields of P.Sub under a re-entry answer. The requests are
#       [sc], [sp; sc], [sc; sp], [sc; sc], [sp; sc; sc], [sx; sc], [sp]
#       and [sx]. sc names Tm.Sub.c; sp := P.p and sx := X.d are closed.
#       A semicolon separates expected axiom sets for individual requests;
#       a single set applies to every request, as the flag set does.
#       Each runs at -j 1 and at -j 2 under
#       -d statement-report-walk, at -j 1 without it, and at -j 2 with -o:
#       each run exits 0 and prints one report block, in which each
#       statement gives the table's sets; the four blocks are the same,
#       byte for byte, once the lines that begin "Debug: " are left out; and
#       under -d statement-report-walk a walk line stops at a module that a
#       resolution asks while its own walk runs, and no walk line stops
#       elsewhere. So a statement's lines do not depend on the other
#       statements of its request file or on their order.
#   B1 to B6  the walk's bounds in libraries coqc writes: a chain of 62, 63
#       and 64 nested applications, and one module path whose walk costs
#       99999, 100000 and 100001 steps. B3 needs the depth stop on the walk
#       line, B4 and B5 the step count, B6 the step stop.
#   E2  Emp.v, forge.ml of this test's directory removes the field q from
#       FTh's body; checked with -admit, the report names FThZ.q, and the
#       walk line says it read a functor body.
#   E3  rocqchk -compare, at -j 1 and at -j 2, on
#       misc/statement_report_unreadable/Opaque.v as the library T.Unr,
#       with an axiom other that the proof does not reach, and a theorem
#       proved by model, whose config permits other alone, with the test
#       variable that makes the opaque body of secret unreadable: the
#       verdict is fail, naming secret as not permitted, and the warning
#       that names that body is printed once. secret is reached in the
#       public view alone, first by the earlier closure that a permitted
#       axiom makes -compare walk, and that closure's state shares the
#       warned set with the other one (checker/check_closure.ml).
#   X1  2^40 distinct application constants in one closure: the run under
#       timeout 10 must be cut by the limit (exit 124, or 137 if killed for
#       memory), with a STATEMENT REPORT line, no END STATEMENT REPORT line,
#       at least one walk line, and no walk line with a stop or more than
#       100000 steps.
#   D1  B4, B5, B6, F1 and F22 in one request file, in that order and
#       reversed, each alone, with -o in the same run, and F1 alone with -o
#       on T.Rep: each statement's lines are the same in every run, and each
#       axiom F1 names is in that -o summary's Axioms section. Then for each
#       B and S library and Growth, rocqchk -o, the same with
#       -statement-report and with -compare (the library its own challenge
#       and pre-checked, its statement the theorem, the parameter the walk
#       stops at permitted, if it stops): the -o summary and the exit status
#       are the same in the three runs. On S1 to S14 the permitted
#       comparison passes, except on S7, whose closure meets a refusal of a
#       path that holds one module twice, so it fails with the reason that
#       names that path; with no permitted axiom each fails naming that
#       parameter. For Two, Three,
#       Held and Follow, every statement is requested in forward and reverse
#       order, admitted beside checked T.Ok. Each -o/report and -o/compare
#       run has the same whole summary and exit as -o alone; report and
#       compare give the complete expected axiom and flag sets. Two, Three
#       and Held stay closed with nothing permitted. Follow's sc names only
#       Tm.Sub.c: an empty permitted list refuses it and permitting that
#       axiom passes, with and without -d statement-report-walk.
#   C1 to C30, C30b, C33, C34, C36, C40 to C96, C9b, C9c, P59, P59b
#       misc/compare.sh functor-local, functor-prechecked, functor-bz (C47),
#       functor-chain
#       (C33), functor-bound (C40, C42), functor-reimpl (C41),
#       functor-public-stop (C48), functor-reentry-deep (C49),
#       functor-enclosing-guard (C50 to C54, C57 to C59, C61 to C96),
#       functor-stop-public
#       (C55, C56), functor-stop-scope (C60), functor-reentry (P59) and
#       functor-reentry-top (P59b); a row passes
#       when compare.sh prints the ok line of its run, and for the theorems
#       of an honest answer, when the case's expected.json and config name
#       them. P59 and P59b read F59's shape with -compare: the stop at the
#       permitted C59.x reads C59.x as the reading that does not enter
#       functor applications does, which binds each functor argument where
#       the application writes it, as Print Assumptions does, so thm59 fails
#       on the axiom P.Sub.x rests
#       on, which the config does not permit to it: Top.A.P.Sub.ax (P59,
#       the axiom of Gax's body, named under P, which reaches Za as on F37)
#       or Top.A.ax (P59b, an axiom of the library). P59's thm59c, to which
#       Za.Sub.ax is permitted too, fails as well (bad-p59/A.v says why it
#       cannot pass); P59b's control thm59c, to which Top.A.ax is
#       permitted, passes. C48 permits a field of a pre-checked sealed
#       application that its type hides, which the closure reaches in the
#       functor's body: the stop at it keeps the references its declaration
#       gives, untouched by the reading of an argument's public
#       declaration, so the bad answer fails on the axiom of the argument's
#       implementation, where Print Assumptions is closed. C49 is P59's
#       shape with 61, 60 and 59 wrapper functors between the partial
#       application and Swap, where a reading that keeps the substitution
#       in scope would pass two of its theorems (bad-c49/A.v says why):
#       each fails, as P59's does. Print Assumptions does not end on them
#       in this tree, so its bad answer prints none. C50's bad answer proves
#       its theorem through F121's shape, a term that rests on a fixpoint
#       whose guard check is bypassed, which the config does not tolerate:
#       the theorem fails on that flag (bad-c50/A.v says why it does not
#       prove False). The bad answers of C51 to C53 prove the same theorem
#       through the shapes of F149, F150 and F151, with nothing permitted:
#       C51 and C52 through a proof of False that rests on a fixpoint whose
#       guard check is bypassed, which a sealing type proves with an opaque
#       lemma, and fail on that flag; C53 through a match on a constructor
#       whose type the application's type gives from an axiom, and fails on
#       that axiom. C54's bad answer proves it through F152's shape, with
#       nothing permitted, and fails on the axiom of R's sealing type.
#       C55 and C56 permit the parameter y of a plain sealed module, which
#       the bad answer defines from c of an application that the module
#       declares and its type shows (C55) or that lies at the top (C56),
#       whose sealing type defines c from an axiom and whose functor's body
#       defines it as 0: the -compare stop at y takes the earlier reading's
#       node, whose reference to c the closure reads on as the statement
#       report's rule gives it, the application's type, which is its
#       declaration in scope (C55) and its public declaration (C56), so the
#       theorem fails on the axiom, as it does with nothing permitted (C54).
#       C57 and C58 prove the theorem through the shapes of F158 and F160,
#       with nothing permitted, and fail on the axiom; C59 proves it through
#       F177's shape, with nothing permitted, and fails on the flag. C61 to
#       C76 prove the theorem through the shapes of F214 to F229, with
#       nothing permitted, each reading the argument's own declaration (a
#       plain structure's body, C61 to C72; a declared module's type PT, C73
#       to C76) and failing on the flag (the Fix rows) or the axiom (the Ax
#       rows). C77 to C85 are cases,
#       each with nothing permitted and failing on any axiom or flag (a
#       checker that does not read the application names the sealed parameter): C77 to C81 prove the theorem from
#       proofs of False Z2, Z6, Z8, Z9 and Z10 (G12's signature,
#       read through an alias or an application), and
#       C82 to C85 rest on an axiom, a bypassed fixpoint or a declared
#       module's field of an argument whose own declaration gives the field
#       no body, where the seal around it gives that field an opaque lemma, in
#       the plain sealed module Ms. C86 to C89 are those four shapes in the
#       body of a sealed functor Outer (Y : T0) : TS, read through O1 :=
#       Outer A0: the report reads A's implementation with the redeclaration
#       and fails on the axiom (C86, C88, C89) or the flag (C87).
#       C60
#       permits Ms.N.x, an axiom of N's implementation, where the type NT
#       that seals N in Ms proves x with an opaque lemma that rests on ax2,
#       and the honest answer reaches Ms.N.x both from Ms and from the body
#       of a functor declared in Ms, read through R := Ms.F A, where the
#       closure reads it in the declaration in scope: the -compare stop at
#       Ms.N.x asks the earlier reading in the implementation view both
#       times, so thm passes.
#   C31, C32, C35, C37 to C39, C97  rocqchk -compare at -j 1 on B5's and
#       B4's libraries and on those generated below, each its own challenge
#       and pre-checked, its statement the theorem, with one sealed parameter
#       permitted (cb_permit), which the environment declares without a
#       body: the verdict records the table's axioms, and is pass where they
#       are that parameter alone, else fail. C31, C32, C35 and C97 pass, as a
#       reading that does not enter functor applications passes them; C35's
#       Rq is a sealed alias of an application R whose walk stops at the step
#       bound, an input where the earlier reading of Rq gives up, and C97's
#       the same chain with a computation of fields nested in its reads, after
#       which their count goes on where it was, so that the reading gives up
#       before the module B0 that holds its axiom. C37 to C39
#       fail, as that reading fails them: C37 and
#       C38 on the axiom behind a chain that the earlier reading reads
#       through, and C39 on an axiom that the type of the permitted
#       parameter rests on, where that reading gives up.
#
# The output: first one line with the number of ids of the inventory below
# (a list of its own, so that a deleted table line is a missing id), then
# the lines of the runs, then one line per inventory id, in the inventory's
# order, "ok <id>" or "FAIL <id> (path <path>): <reason>", then one line
# with the number of those ids that passed. These two count lines are
# printed once each, by the two echo commands that print the counts, and no
# other line of this file holds their words. The script exits 0 only when
# every id of the inventory passed. Each row also prints lines
# "names <id> -j<n>: ..." with its outcome at that width and the names it
# read. With DECISION_PATH_MAP=1 in the environment it prints only the map of
# the decision paths to their ids, on one line, and exits 0. With
# STATEMENT_REPORT_KEEP_OUT=<dir>, the output of every run is copied to <dir>
# before the script's scratch directory is removed.
#
# The misc rule of test-suite/Makefile runs this script from test-suite/,
# with $BIN and $coqc exported; run on its own, it changes to test-suite/
# and takes BIN from the rocqchk on PATH.

set -u

cd "$(dirname "$0")/.." || exit 1
: "${BIN:=$(dirname "$(command -v rocqchk)")/}"
: "${coqc:=${BIN}rocq c -q}"
export BIN

# ------------------------------------------------------- the inventory

inventory='F1 F2 F3 F4 F5 F6 F7 F8 F9 F10a F10b F11 F12 F13 F14 F15 F16 F17 F18
F19 F20 F21 F22 F23 F24 F25 F26 F27 F28 F29 F30 F31 F32 F33 F34 F35 F37 F38 F39 F40 F41 F42 F43 F44 F45 F46
F47 F48 F49 F50 F51 F52 F53 F54 F55 F56 F57 F58 F59 F60 F61 F62 F63 F64 F65 F66 F67 F68 F69 F70 F71 F72 F73 F74
F75 F76 F77 F78 F79 F80 F81 F82 F83 F84 F85 F86 F87 F88 F89 F90 F91 F92 F93 F94 F95 F96
F97 F98 F99 F100 F101 F102 F103 F104 F105 F106 F107 F108 F109 F110
F111 F112 F113 F114 F115 F116 F117 F118
F119 F120 F121 F122 F123 F124 F125 F126 F127 F128 F129 F130 F131 F132 F133 F134 F135 F136
F137 F138 F139 F140 F142 F143 F144 F145 F146 F147 F148 F148b F149 F150 F151 F152 F153 F154 F155 F156 F157
F158 F159 F160 F161 F162 F163 F164 F165 F166 F167 F168 F169 F170 F171
F172 F173 F174 F175 F176 F177 F178 F179 F180 F181 F182 F183 F184 F185 F186 F187
F188 F189 F190 F191 F192 F193 F194 F195 F196 F197 F198 F199 F200 F201 F202 F203 F204 F205 F206 F207 F208 F209 F210 F211 F212 F213
F214 F215 F216 F217 F218 F219 F220 F221 F222 F223 F224 F225 F226 F227 F228 F229 F230 F231 F232 F233 F234 F235 F236 F237 F238 F239 F240 F241 F242 F243 F244 F245 F246 F247 F248 F249 F250 F251 F252 F253 F254 F255 F256 F257 F258 F259 F260 F261 F262 F263 F264 F265 F266 F267 F268
F269 F270 F271 F272 F273 F274 F275 F276 F277 F278 F279 F280 F281 F282 F283 F284
F285 F286 F287 F288 F289 F290 F291 F292 F293 F294 F295 F296 F297 F298 F299 F300 F301 F302 F303 F304 F305 F306 F307 F308 F309
F310 F311 F312 F313 F314 F315 F316 F317 F318 F319 F320 F321 F322 F323 F324 F325 F326 F327
F328 F329 F330 F331 F332 F333 F334 F335 F336 F337 F338 F339 F340
F341 F342 F343 F344 F345 F346 F347 F348 F349 F350 F351 F352 F353 F354 F355 F356 F357 F358
F359 F360 F361 F362 F363 F364 F365 F366 F367 F368 F369 F370 F371 F372 F373 F374 F375 F376
F377 F378 F379 F380 F381 F382 F383
F384 F385 F386 F387 F388 F389 F390 F391 F392 F393 F394 F395 F396 F397 F398
F399 F400 F401 F402 F403 F404 F405 F406 F407 F408 F409 F410 F411 F412 F413 F414 F415 F416 F417 F418 F419 F420 F421 F422
F423 F424 F425 F426 F427 F428 F429 F430 F431 F432 F433 F434 F435 F436 F437 F438 F439 F440
F441 F442 F443 F444 F445 F446 F447 F448 F449 F450 F451 F452 F453 F454 F455 F456 F457 F458 F459 F460 F461 F462 F463 F464 F465 F466 F467 F468 F469 F470 F471 F472 F473 F474 F475 F476 F477 F478 F479 F480 F481 F482 F483 F484
F485 F486 F487 F488 F489 F490 F491 F492 F493 F494 F495 F496 F497 F498 F499 F500 F501 F502 F503 F504 F505 F506 F507 F508 F509 F510 F511 F512 F513 F514 F515 F516 F517 F518 F519 F520 F521 F522 F523 F524 F525 F526 F527 F528
F529 F530 F531 F532 F533 F534 F535 F536 F537 F538 F539 F540 F541 F542 F543 F544 F545 F546 F547 F548
F549 F550 F551 F552 F553 F554 F555 F556 F557 F558 F559 F560 F561 F562 F563 F564 F565 F566
F567 F568 F569 F570 F571 F572 F573 F574 F575 F576 F577 F578 F579 F580 F581 F582 F583 F584 F585 F586 F587 F588 F589
F590 F591 F592 F593 F594 F595 F596 F597 F598 F599 F600 F601 F602 F603 F604 F605 F606 F607 F608 F609 F610 F611 F612 F613 F614 F615 F616 F617 F618 F619 F620 F621 F622 F623 F624 F625 F626 F627 F628 F629
F630 F631 F632 F633 F634 F635 F636 F637 F638 F639 F640 F641 F642 F643 F644 F645 F646 F647 F648 F649 F650 F651 F652 F653 F654
F655 F656 F657 F658 F659 F660 F661 F662 F663 F664 F665 F666 F667 F668 F669 F670 F671
F672 F673 F674 F675 F676 F677 F678 F679 F680 F681 F682 F683 F684 F685 F686 F687 F688 F689
F690 F691 F692 F693 F694 F695 F696 F697 F698 F699 F700 F701 F702 F703 F704 F705 F706
F707 F708 F709 F710 F711 F712 F713 F714 F715 F716 F717 F718 F719 F720 F721
F722 F723 F724 F725 F726 F727 F728 F729 F730 F731 F732 F733 F734
F735 F736 F737 F738 F739 F740 F741 F742 F743 F744 F745 F746 F747 F748
F749 F750 F751 F752 F753 F754 F755 F756 F757 F758 F759 F760 F761 F762
F801 F802 F803 F804 F805 F806 F807 F808 F809 F810 F811 F812 F813 F814 F815 F816 F817 F818 F819 F820
F821 F822 F823 F824
U3 U4 U5 U6 U7 U8 U9 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 S16 S17 S18 S19
S20 S21 S22 S23 S24 S25 S26 S27 S28 S29 S30 S31 S32 S33 S34 S35 S36 S37 S38 S39 S40 S41 S42 S43 S44 S45 S46 S47 S48 S49 S50 S51 S52 S53 S54 S55 S56 S57 S58 S59 S60 S61 S62 S63 B1 B2 B3 B4 B5 B6
E1 E2 E3 X1 L2 L3 D1 Q1 Q2 Q3 W1 W2 W2b W5 W6 W7 W8 V1 V3 V7 V8 V9 V10 V11 V12 V13 V14 V15 V16 V17 V18 V19 V20 V21 V22 V23 V24 V25 V26 V27 V28 V29 V30 V31 V32 V33 V34 V35 V36 V37 V38 V39 V40 V41 V42 V43 V44 V45 V46 H1 H2 H3 H4 H5 H6 H7 K1 K2 K3 K4 K5 K6 K7 K8 K8b
V47 V48 V49 V50 V51 V52 V53 V54 V55 V56 V57 V58 V59 V60
Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 Y9 Y10 Y11 Y12
G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 G17 G18 G19 G20 G21 G22 G23 G24 G25 G26 G27 G28 G29 G30 G31 G32 G33 G34 G35
G36 G37 G38 G39 G40 G41 G42 G43 G44 G45 G46 G47 G48 G49 G50 G51 G52 G53
G54 G55 G56 G57 G58 G59 G60 G61 G62 G63 G64 G65 G66 G67 G68 G69 G70 G71 G72 G73
C1 C2 C3 C4 C5 C6 C7 C8 C9 C9b C9c C10 C11 C12 C13 C14 C15 C16 C17 C18 C19 C20 C21 C22 C23 C24
C25 C26 C27 C28 C29 C30 C30b C31 C32 C33 C34 C35 C36 C37 C38 C39 C40 C41 C42 C43 C44 C45 C46 C47
C48 C49 C50 C51 C52 C53 C54 C55 C56 C57 C58 C59 C60 C61 C62 C63 C64 C65 C66 C67 C68 C69 C70 C71 C72 C73 C74 C75 C76 C77 C78 C79 C80 C81 C82 C83 C84 C85 C86 C87 C88 C89 C90 C91 C92 C93 C94 C95 C96 C97
P59 P59b'

# Each id's decision path. U1 and
# U2 are statement_report_view.sh's rows of outcome-1 (alias_module and
# fun_alias): the map names them, and this script does not run or count them.
paths='not-algebraic: U3 F162 F190 F566
outcome-1: F18 F24 F25 F26 F27 F37 F38 F39 F40 F41 F42 F43 F44 F45 F46 F47 F48 F49 F51 F59 F60 F61 F62 F63 F64 F65 F66 F67 F68 F69 F70 F71 F72 F73 F74 F75 F76 F77 F78 F81 F82 F83 F84 F85 F107 F108 F109 F110 F116 F117 F121 F126 F127 F128 F129 F134 F135 F136 F147 F148 F148b F150 F154 F155 F156 F157 F163 F164 F165 F166 F169 F175 F176 F191 F196 F197 F198 F201 F202 F203 F204 F205 F206 F207 F208 F209 F210 F211 F212 F213 F238 F239 F240 F241 F242 F243 F244 F245 F247 F248 F249 F250 F252 F254 F256 F258 F267 F268 F376 F555 F556 F557 F558 F564 F596 F597 F598 F599 F600 F601 F602 F603 F604 F605 F606 F607 F608 F609 F610 F611 F612 F613 F614 F615 F616 F617 F618 F619 F620 F621 F622 F623 F624 F625 F626 F627 F628 F629 F630 F631 F632 F633 F634 F635 F636 F637 F638 F639 F640 F641 F642 F643 F644 F647 F648 F649 F650 F651 F652 F653 F654 F682 F683 F684 F685 F690 F691 F692 F693 F694 F695 F696 F697 F698 F699 F703 F704 F705 F706 F712 F713 F716 F725 F726 F727 F728 F732 F733 F735 F736 F737 F738 F740 F741 F742 F743 F744 F745 F747 F748 F753 F754 F755 F756 F757 F758 F759 F760 F761 F762 F801 F802 F805 F806 F807 F808 F809 F810 F811 F812 F813 F814 F815 F816 F817 F818 F823 F824 U4 U5 U6 U7 U8 U9 V9 V10 V11 V13 V15 V41 V42 V43 V44 V46 V60
outcome-2: F1 F2 F3 F4 F5 F6 F7 F8 F9 F10a F10b F11 F12 F13 F14 F15 F16 F19 F20 F21 F22 F23 F28 F29 F30 F31 F32 F33 F50 F52 F53 F54 F55 F56 F57 F58 F101 F104 F111 F112 F115 F118 F122 F123 F130 F131 F132 F139 F149 F151 F152 F153 F158 F159 F160 F161 F167 F168 F170 F171 F172 F173 F174 F177 F178 F179 F180 F181 F182 F183 F184 F185 F186 F187 F188 F189 F192 F193 F194 F195 F199 F214 F215 F216 F217 F218 F219 F220 F221 F222 F223 F224 F225 F226 F227 F228 F229 F230 F231 F232 F233 F234 F235 F236 F237 F246 F251 F253 F255 F257 F259 F260 F261 F262 F263 F264 F265 F266 F563 F565 F567 F568 F569 F570 F571 F572 F573 F577 F578 F579 F580 F581 F582 F583 F584 F585 F586 F587 F588 F589 F590 F591 F592 F593 F594 F595 F645 F646 F803 F819 F820 F821 F822 B1 B2 B4 B5 E1 E2 X1 V16
no-body: F17 F34 F35 F79 F80 F86 F87 F88 F89 F90 F91 F92 F93 F94 F95 F96 F97 F98 F99 F100 F102 F103 F105 F106 F113 F114 F119 F124 F125 F133 F137 F138 F140 F142 F143 F144 F145 F146 F200 F670 F671 F672 F673 F674 F675 F676 F677 F678
stop: S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 S15 S16 S17 S18 S19 S20 S21 S22 S23 S24 S25 S26 S27 S28 S29 S30 S31 S32 S33 S34 S35 S36 S37 S38 S39 S40 S41 S42 S43 S44 S45 S46 S47 S48 S49 S50 S51 S52 S53 S54 S55 S56 S57 S58 S59 S60 S61 S62 Q1 W2 W2b V3 V7 V8 V12 V14 V28 V33 V34 V35 V36 L2 L3 B3 B6
no-refusal: V1 Q2 Q3 W1 W5 W6 W7 W8 H1 H2 H3 H4 H5 H6 H7 S63 V45
memo-guards: V19 V20 V21 V22 V23 V37 V38 V39 V40
compare-stop: C3 C7 C10 C11 C12 C15 C16 C17 C18 C19 C20 C21 C22 C25 C27 C28 C30 C31 C32 C33 C34 C35 C36 C37 C38 C39 C40 C41 C43 C45 C48 C49 C55 C56 C60 P59 P59b K1 K2 K4 K5 K6 K7 C97
compare-walk: C1 C2 C4 C5 C6 C8 C9 C9b C9c C13 C14 C23 C24 C26 C29 C30b C42 C44 C46 C47 C50 C51 C52 C53 C54 C57 C58 C59 C61 C62 C63 C64 C65 C66 C67 C68 C69 C70 C71 C72 C73 C74 C75 C76 C77 C78 C79 C80 C81 C82 C83 C84 C85 C86 C87 C88 C89 C90 C91 C92 C93 C94 C95 C96 E3 K3 K8 K8b
fresh-walk: D1
copy: F120 F269 F278 F285 F286 F290 F292 F296 F298 F299 F300 F301 F304 F305 F309 F310 F311 F315 F317 F318 F320 F321 F322 F323 F325 F326 F327 F328 F329 F330 F331 F332 F334 F335 F336 F337 F338 F339 F340 F346 F349 F350 F351 F352 F353 F358 F359 F360 F364 F365 F366 F367 F368 F371 F372 F377 F378 F379 F380 F381 F382 F384 F385 F386 F387 F388 F389 F390 F391 F394 F395 F396 F397 F399 F400 F401 F402 F404 F405 F406 F407 F409 F410 F411 F412 F414 F415 F416 F417 F419 F421 F422 F423 F424 F425 F426 F427 F428 F429 F430 F431 F432 F433 F434 F435 F436 F437 F438 F439 F440 F441 F442 F443 F444 F445 F446 F447 F448 F449 F450 F451 F452 F453 F454 F455 F456 F457 F458 F459 F460 F461 F462 F463 F464 F466 F467 F468 F469 F471 F472 F473 F474 F475 F476 F477 F478 F480 F481 F482 F483 F485 F486 F487 F488 F489 F490 F491 F492 F493 F494 F495 F496 F497 F498 F499 F500 F501 F502 F503 F504 F505 F506 F507 F508 F510 F511 F512 F513 F515 F516 F517 F518 F519 F520 F521 F522 F524 F525 F526 F527 F529 F530 F531 F532 F534 F535 F536 F537 F539 F540 F541 F542 F544 F545 F546 F547 F549 F550 F552 F553 F574 F575 F669 F679 F680 F681 F686 F687 F688 F689 F700 F701 F702 F707 F709 F710 F711 F714 F715 F717 F718 F719 F720 F721 F722 F723 F724 F729 F730 F731 F734 F749 F750 F751 F752 F804
copy-field: F270 F271 F279 F281 F282 F283 F284 F314 F357 F363 F655 F656 F657 F658 F659 F660 F661 F662 V17 V18
not-copy-body: F272 F274 F333 F341 F342 F343 F344 F345 F347 F348 F355 F361 F362 F369 F370 F373 F374 F375 F383 F392 F393 F398 F403 F408 F413 F418 F420 F465 F470 F479 F484 F509 F514 F523 F528 F533 F538 F543 F548 F551 F554 F559 F560 F561 F562 F576 F663 F664 F665 F666 F667 F668 F708 F739 F746
not-copy-sealed: F273 F288 F289 F293 F294 F297 F303 F306 F307 F308 F316 F324 F354
not-copy-application: F280 F287 F291 F295 F302 F312 F313 F319
statement-tables: Y1 Y2 Y3 Y4 Y5 Y6 Y7 Y8 Y9 Y10 Y11 Y12
pa-canon: G54 G55 G56 G57 G58 G59 G60 G61 G62 G63 G64 V47 V48 V49 V50 V51 V52 V53 V54 V55 V56 V57 V58 V59 G69 G70 G71 G72 G73
class-orders: G65 G66 G67 G68
type-only: F275 F276 F277 F356 V24 V25 V26 V27 V29 V30 V31 V32
pa-bar: G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 G17 G18 G19 G20 G21 G22 G23 G24 G25 G26 G27 G28 G29 G30 G31 G32 G33 G34 G35 G36 G37 G38 G39 G40 G41 G42 G43 G44 G45 G46 G47 G48 G49 G50 G51 G52 G53'
view_rows='U1 U2'

declare -A path_of path_err
map_line=
while read -r p ids; do
  p=${p%:}
  items=
  if [ "$p" = outcome-1 ]; then
    for i in $view_rows; do items="${items:+$items, }$i (statement_report_view.sh)"; done
  fi
  for i in $ids; do
    items="${items:+$items, }$i"
    if [ -n "${path_of[$i]+x}" ]; then path_err[$i]="the map gives it two paths"; fi
    path_of[$i]=$p
  done
  map_line="${map_line:+$map_line; }$p -> $items"
done <<< "$paths"

if [ "${DECISION_PATH_MAP:-}" = 1 ]; then
  printf '%s\n' "$map_line"
  exit 0
fi

# shellcheck disable=SC2086
set -- $inventory
required=$#
echo "cases required: $required"

# ------------------------------------------------------- the row table

table=$(cat <<'EOF'
row F1 Rep T.Rep.f1 outcome-2 T.Rep.FThZ.a -
row F2 Rep T.Rep.f2 outcome-2 - -
row F3 Rep T.Rep.f3 outcome-2 - -
row F4 Rep T.Rep.f4 outcome-2 - -
row F5 Rep T.Rep.f5 outcome-2 T.Rep.Zb.b -
row F6 Rep T.Rep.f6 outcome-2 T.Rep.Zd.p -
row F7 Rep T.Rep.f7 outcome-2 - unsafe-fixpoint:T.Rep.M7.loop
row F8 Rep T.Rep.f8 outcome-2 T.Rep.M8.a -
row F9 Rep T.Rep.f9 outcome-2 T.Rep.FThZ.a -
row F10a Rep T.Rep.f10a outcome-2 T.Rep.O.M.a -
row F10b Rep T.Rep.f10b outcome-2 T.Rep.Os.M.a -
row F11 Rep T.Rep.f11 outcome-2 T.Rep.M11.a -
row F12 Rep T.Rep.f12 outcome-2 T.Rep.Zb.b -
row F13 Rep T.Rep.f13 outcome-2 T.Rep.Zb.b,T.Rep.Zc.c -
row F14 Rep T.Rep.f14 outcome-2 T.Rep.M14.a -
row F15 Rep T.Rep.f16 outcome-2 T.Rep.M16.a -
row F16 Rep T.Rep.f17 outcome-2 T.Rep.Zb.b -
row F17 Rep T.Rep.f18 no-body T.Rep.M18.q -
row F18 Rep T.Rep.f22 outcome-1 T.Rep.M21.a -
row F19 Rep T.Rep.f23 outcome-2 T.Rep.M23.In.a -
row F20 Rep T.Rep.f24 outcome-2 T.Rep.HM.M.a -
row F21 Rep T.Rep.f25 outcome-2 T.Rep.Zb.b,T.Rep.ZK.a -
row F22 Rep T.Rep.f26 outcome-2 T.Rep.RA.a -
row F23 Rep T.Rep.f27 outcome-2 T.Rep.MU.Inner.a,T.Rep.Zb.b -
row F24 Ext T.Ext.g8i outcome-1 T.Ext.M21.a -
row F25 Ext T.Ext.gid outcome-1 T.Ext.M21.a -
row F26 Ext T.Ext.gidi outcome-1 T.Ext.M21.a -
row F27 Ext T.Ext.gboth outcome-1 T.Ext.M21.a -
row F28 Nest2 T.Nest2.n1 outcome-2 T.Nest2.A1.Inner.i -
row F29 Sp2 T.Sp2.f11s outcome-2 T.Sp2.M11s.a -
row F30 Ind T.Ind.fi outcome-2 - assumed-positive:T.Ind.MI.I
row F31 Use T.Use.u outcome-2 T.Lib.FThZ.a -
row F32 Use/norec T.Use.u outcome-2 T.Lib.FThZ.a -
row F33 Use/admit T.Use.u outcome-2 T.Lib.FThZ.a -
row F34 W T.W.gw no-body T.W.M21.a -
row F35 W T.W.gwi no-body T.W.M21.a -
row F37 Al T.Al.f37 outcome-1 T.Al.B.a -
row F38 Al T.Al.f38 outcome-1 T.Al.B.a -
row F39 Al T.Al.f39 outcome-1 - -
row F40 Al T.Al.f40 outcome-1 - -
row F41 Al T.Al.f41 outcome-1 - -
row F42 Al T.Al.f42 outcome-1 - -
row F43 Al T.Al.f43 outcome-1 T.Al.O43.R1.R2.A.ax -
row F44 Al T.Al.f44 outcome-1 - unsafe-fixpoint:T.Al.O44.RG.A.g
row F45 Al T.Al.f45 outcome-1 - unsafe-fixpoint:T.Al.O45.RG.A.g
row F46 Al T.Al.f46 outcome-1 - unsafe-fixpoint:T.Al.O46.C.g
row F47 Al T.Al.f47 outcome-1 - unsafe-fixpoint:T.Al.C47.g
row F48 Al T.Al.f48 outcome-1 - unsafe-fixpoint:T.Al.R48.C.g
row F49 Al T.Al.f49 outcome-1 - -
row F50 Al T.Al.f50 outcome-2 - -
row F51 Al T.Al.f51 outcome-1 - -
row F52 Al T.Al.f52 outcome-2 - -
row F53 Shapes T.Shapes.f53 outcome-2 T.Shapes.S3.Za.a -
row F54 Shapes T.Shapes.f54 outcome-2 T.Shapes.S2.Zfix.afix -
row F55 Shapes T.Shapes.f55 outcome-2 - -
row F56 Shapes T.Shapes.f56 outcome-2 T.Shapes.S2i.Zfix.afix -
row F57 Shapes T.Shapes.f57 outcome-2 T.Shapes.S4.Zb.b,T.Shapes.S4.Zc.c -
row F58 Shapes T.Shapes.f58 outcome-2 T.Shapes.S5.Z.z -
row F59 Cap T.Cap.f59 outcome-1 T.Cap.Za.Sub.ax -
row F60 Eid T.Eid.f60 outcome-1 - -
row F61 Eid T.Eid.f61 outcome-1 T.Eid.EBx.Sub.ax -
row F62 Deep T.Deep.f62 outcome-1 T.Deep.M21.X.ax -
row F63 Deep T.Deep.f63 outcome-1 T.Deep.Za.Sub.Deep.ax -
row F64 Sib T.Sib.f64 outcome-1 T.Sib.EBh.Hid.ax -
row F65 Sib T.Sib.f65 outcome-1 - unsafe-fixpoint:T.Sib.EBg.Hid.g
row F66 Sib T.Sib.f66 outcome-1 T.Sib.EBu.Hid.ax -
row F67 Sib T.Sib.f67 outcome-1 T.Sib.EBc.ax -
row F68 Hide T.Hide.f68 outcome-1 T.Hide.Ca.M0.ax -
row F69 Hide T.Hide.f69 outcome-1 T.Hide.Mi.M0.ax -
row F70 Hide T.Hide.f70 outcome-1 T.Hide.Cs.M0.ax -
row F71 Hide T.Hide.f71 outcome-1 T.Hide.Cu.M0.ax -
row F72 Hide T.Hide.f72 outcome-1 - unsafe-fixpoint:T.Hide.Cg.M0.g
row F73 Hide T.Hide.f73 outcome-1 T.Hide.Ce.Hid.ax -
row F74 Hide T.Hide.f74 outcome-1 T.Sib.Bh.Hid.ax -
row F75 HidInd T.HidInd.f75 outcome-1 - -
row F76 HidInd T.HidInd.f76 outcome-1 - -
row F77 HidInd T.HidInd.f77 outcome-1 T.HidInd.EBa.Hid.ax -
row F78 HidInd T.HidInd.f78 outcome-1 - assumed-positive:T.HidInd.EBp.Hid.I
row F79 DeclFun T.DeclFun.f79 no-body T.DeclFun.R0.R.y,T.DeclFun.ax0 -
row F80 DeclFun T.DeclFun.f80 no-body T.DeclFun.R2.R.y,T.DeclFun.ax0 -
row F81 Below T.Below.f81 outcome-1 T.Below.Ca.M1.Sub1.ax -
row F82 Below T.Below.f82 outcome-1 - unsafe-fixpoint:T.Below.Cg.M1.Sub1.g
row F83 Below T.Below.f83 outcome-1 T.Below.Mi.M1.Sub1.ax -
row F84 Below T.Below.f84 outcome-1 T.Below.Cs.M1.Sub1.ax -
row F85 Below T.Below.f85 outcome-1 T.Below.Ce.M1.Hid.ax -
row F86 DeclApp T.DeclApp.f86 no-body T.DeclApp.Ra.p,T.DeclApp.Ma.ax -
row F87 DeclApp T.DeclApp.f87 no-body T.DeclApp.Rh.p,T.DeclApp.Mh.Hid.ax -
row F88 DeclApp T.DeclApp.f88 no-body T.DeclApp.Ri.p,T.DeclApp.Mi.Hid.ax -
row F89 DeclMod T.DeclMod.f89 no-body T.DeclMod.Md.ax,T.DeclMod.Rd.p -
row F90 DeclMod T.DeclMod.f90 no-body T.DeclMod.Mh.ax,T.DeclMod.Rh.p -
row F91 DeclMod T.DeclMod.f91 no-body T.DeclMod.Md.ax,T.DeclMod.Ru.p -
row F92 DeclMod T.DeclMod.f92 no-body T.DeclMod.Mm.ax -
row F93 X1_0000061 T.X1_0000061.s no-body T.X1_0000061.M0.ax0 -
row F94 X1_0000121 T.X1_0000121.s no-body T.X1_0000121.M0.ax0,T.X1_0000121.M1.p1 -
row F95 X2_0000241 T.X2_0000241.s no-body T.X2_0000241.M2.M0.ax0,T.X2_0000241.M2.Sub2.p1 -
row F96 X2_0008993 T.X2_0008993.s no-body T.X2_0008993.M0.ax0,T.X2_0008993.M1.p1,T.X2_0008993.M2.p2 -
row F97 PArgs T.PArgs.fa no-body T.PArgs.Ma.ax,T.PArgs.R2.p -
row F98 PLocal T.PLocal.fo no-body T.PLocal.Ma.ax,T.PLocal.Ro.p -
row F99 PSelf T.PSelf.fq no-body T.PSelf.Ma.ax,T.PSelf.Rq.p,T.PSelf.Rq.q -
row F100 PWrap T.PWrap.fw no-body T.PWrap.Ma.ax,T.PWrap.Rw.p -
row F101 PBody T.PBody.fc outcome-2 T.PBody.Mm.ax -
row F102 PMani T.PMani.fu no-body T.PMani.Mm.ax,T.PMani.Ru.p -
row F103 PMani T.PMani.fs no-body T.PMani.Mm.ax,T.PMani.Rs.p -
row F104 PBody T.PBody.fb outcome-2 T.PBody.Mm.ax -
row F105 S2_0017667 T.S2_0017667.s no-body T.S2_0017667.M2.p2 unsafe-fixpoint:T.S2_0017667.M0.g0
row F106 S4_23277468 T.S4_23277468.s no-body T.S4_23277468.M2.ax2,T.S4_23277468.M4.p4 -
row F107 AlSrc T.AlSrc.f107 outcome-1 T.AlSrc.Mm.ax -
row F108 AlSrc T.AlSrc.f108 outcome-1 T.AlSrc.Mm.ax -
row F109 AlSrc T.AlSrc.f109 outcome-1 T.AlSrc.Mm.ax -
row F110 AlSrc T.AlSrc.f110 outcome-1 T.AlSrc.Mm.ax -
row F111 ArgInd T.ArgInd.f111 outcome-2 T.ArgInd.tax -
row F112 ArgInd T.ArgInd.f112 outcome-2 T.ArgInd.tax -
row F113 HidDecl T.HidDecl.f113 no-body T.HidDecl.Md.ax,T.HidDecl.S.Rd.p -
row F114 HidDecl T.HidDecl.f114 no-body T.HidDecl.Md.ax,T.HidDecl.R.Rd.p -
row F115 EnclFix T.EnclFix.f115 outcome-2 - unsafe-fixpoint:T.EnclFix.Ms.f
row F116 S4_17535850 T.S4_17535850.s outcome-1 T.S4_17535850.M3.M0.Sub0.x0,T.S4_17535850.M3.M1.p1 -
row F117 S4_29218047 T.S4_29218047.s outcome-1 T.S4_29218047.M4.R1.p1 unsafe-fixpoint:T.S4_29218047.M2.M0.g0
row F118 M3_0027682 T.M3_0027682.s outcome-2 T.M3_0027682.M3.M0.ax0 -
row F119 PAlFun T.PAlFun.fa2 no-body T.PAlFun.Ra.hax -
row F120 PAlFun T.PAlFun.fs copy T.PAlFun.Rs.hax,T.PAlFun.Rs.p -
row F121 EnclIn T.EnclIn.f121 outcome-1 - unsafe-fixpoint:T.EnclIn.Ms.f
row F122 EnclIn T.EnclIn.f122 outcome-2 - unsafe-fixpoint:T.EnclIn.Mb.f
row F123 EnclIn T.EnclIn.f123 outcome-2 - unsafe-fixpoint:T.EnclIn.Mc.f
row F124 DeclLev T.DeclLev.f124 no-body T.DeclLev.Md.ax,T.DeclLev.S.Rd.p -
row F125 DeclLev T.DeclLev.f125 no-body T.DeclLev.Md.ax,T.DeclLev.S2.Rd.p -
row F126 PIn T.PIn.f9 outcome-1 T.PIn.R9.Sub.hax -
row F127 PIn T.PIn.f9b outcome-1 T.PIn.R9b.Sub.Inner.hax -
row F128 PAlOut T.PAlOut.f5 outcome-1 T.PAlOut.Nn.ax -
row F129 PAlOut T.PAlOut.f5b outcome-1 T.PAlOut.Nn.ax -
row F130 POpq T.POpq.fo outcome-2 T.POpq.Mo.ax -
row F131 PInd T.PInd.fj outcome-2 T.PInd.Mj.ax -
row F132 PInd T.PInd.fk outcome-2 T.PInd.Mm.ax -
row F133 PSelfD T.PSelfD.fq no-body T.PSelfD.Ma.ax,T.PSelfD.Rq.p,T.PSelfD.Rq.q -
row F134 PAlU T.PAlU.f5s outcome-1 T.PAlU.Nn.ax -
row F135 PHid2 T.PHid2.fa outcome-1 T.PHid2.Nn.ax -
row F136 Once T.Once.s outcome-1 T.Once.Zm.M0.Sub0.x0,T.Once.Zm.M1.p1 -
row F137 DeclLevApp T.DeclLevApp.f137 no-body T.DeclLevApp.Md.ax,T.DeclLevApp.S.Rd.p -
row F138 PFull T.PFull.fu no-body T.PFull.Ru.hax -
row F139 EnclIn3 T.EnclIn3.f3 outcome-2 - unsafe-fixpoint:T.EnclIn3.M3.f
row F140 PAlFun T.PAlFun.fa2 no-body T.PAlFun.Ra.hax -
row F142 PFull T.PFull.ff no-body T.PFull.Rf.hax -
row F143 PFr T.PFr.fr no-body T.PFr.Ro.Rr.hax -
row F144 PEnv T.PEnv.fe no-body T.PEnv.Re.hax -
row F145 PDL2 T.PDL2.f2 no-body T.PDL2.Md.ax,T.PDL2.S.Rd.p -
row F146 PDLm T.PDLm.fm no-body T.PDLm.Md.ax,T.PDLm.Ro.Rd.p -
row F147 PTie4 T.PTie4.s4 outcome-1 T.PTie4.M4.R1.p1 unsafe-fixpoint:T.PTie4.M2.M0.g0
row F148 PTie5 T.PTie5.s5 outcome-1 T.PTie5.M4a.R1.p1 -
row F148b PTie5 T.PTie5.s5b outcome-1 T.PTie5.M4c.R1.p1 -
row F149 Fal T.Fal.f149 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.Fal.O1.f
row F150 FalArg T.FalArg.f150 outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.FalArg.Ms.f
row F151 FalInd T.FalInd.f151 outcome-2 T.FalInd.ax_sig -
row F152 AppIn T.AppIn.f152 outcome-2 T.AppIn.ax -
row F153 AppIn T.AppIn.f153 outcome-2 T.AppIn.ax -
row F154 AppIn T.AppIn.f154 outcome-1 T.AppIn.ax -
row F155 AlArg T.AlArg.f155 outcome-1 T.AlArg.ax -
row F156 AlArg T.AlArg.f156 outcome-1 - -
row F157 AlArg T.AlArg.f157 outcome-1 T.AlArg.ax -
row F158 SealIn T.SealIn.f158 outcome-2 T.SealIn.ax -
row F159 SealIn T.SealIn.f159 outcome-2 - unsafe-fixpoint:T.SealIn.O1f.K.g
row F160 SealIn T.SealIn.f160 outcome-2 T.SealIn.ax -
row F161 SealIn T.SealIn.f161 outcome-2 - unsafe-fixpoint:T.SealIn.O1u.K.g
row F162 SealIn T.SealIn.f162 not-algebraic - -
row F163 Opq T.Opq.f163 outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.Opq.Ma2.f0
row F164 Opq T.Opq.f164 outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.Opq.Mb2.Sub1.f0
row F165 Opq T.Opq.f165 outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.Opq.Mc2.f0
row F166 AlApp T.AlApp.pa outcome-1 T.AlApp.ax -
row F167 IdIn T.IdIn.pf outcome-2 T.IdIn.ax -
row F168 NestApp T.NestApp.pd outcome-2 T.NestApp.ax -
row F169 SubK T.SubK.pe outcome-1 T.SubK.ax -
row F170 TopZ T.TopZ.pc outcome-2 T.TopZ.ax_sig -
row F171 OwnInd T.OwnInd.pb outcome-2 T.OwnInd.ax_sig -
row F172 AlIn T.AlIn.pi outcome-2 T.AlIn.ax -
row F173 SealSub T.SealSub.ps outcome-2 T.SealSub.ax -
row F174 SealAl T.SealAl.pl outcome-2 T.SealAl.ax -
row F175 O2_0007299 T.O2_0007299.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.O2_0007299.M1.f0
row F176 O3_0649795 T.O3_0649795.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.O3_0649795.M2.Sub2.Sub1.f0
row F177 AppSeal T.AppSeal.f177 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.AppSeal.Ms.I.f
row F178 AppBody T.AppBody.f178 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.AppBody.O1.I.f
row F179 SealBody T.SealBody.f179 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.SealBody.Impl0.f
row F180 AppSealW T.AppSealW.f180 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.AppSealW.R.Ms.I.f
row F181 AlBody T.AlBody.f181 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.AlBody.O1.K.f
row F182 IdBody T.IdBody.f182 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.IdBody.O1.K.f
row F183 AppSealR T.AppSealR.f183 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.AppSealR.Ms.I.f
row F184 SealFixBody T.SealFixBody.f184 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.SealFixBody.O1.K.f
row F185 SealW T.SealW.f185 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.SealW.Impl0.f
row F186 AlW T.AlW.f186 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.AlW.R.Ms.K.f
row F187 AlSub T.AlSub.f187 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.AlSub.O1.K.f
row F188 IndK T.IndK.f188 outcome-2 T.IndK.ax -
row F189 IndK T.IndK.f189 outcome-2 T.IndK.ax -
row F190 IndK T.IndK.f190 not-algebraic T.IndK.ax -
row F191 O3_0397546 T.O3_0397546.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.O3_0397546.M3.M0.f0
row F192 Q2_0001199 T.Q2_0001199.s outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.Q2_0001199.G0.f0
row F193 Q2_0001200 T.Q2_0001200.s outcome-2 T.Q2_0001200.G0.ax0 indices-not-mattering:Corelib.Init.Logic.eq
row F194 IdSeal T.IdSeal.s outcome-2 T.IdSeal.ax -
row F195 ScopeTwo T.ScopeTwo.pk outcome-2 T.ScopeTwo.ax -
row F196 GOut T.GOut.pg outcome-1 T.GOut.ax -
row F197 ImplSeal T.ImplSeal.pm outcome-1 T.ImplSeal.ax -
row F198 SubChain T.SubChain.pq outcome-1 - -
row F199 HidApp T.HidApp.ph outcome-2 T.HidApp.ax -
row F200 S3_0017700 T.S3_0017700.s no-body T.S3_0017700.M3.M0.Sub0.x0,T.S3_0017700.M3.Sub3.p2 -
row F201 M3_0019833 T.M3_0019833.s outcome-1 T.M3_0019833.M3.M0.ax0 -
row F202 M2_0003761 T.M2_0003761.s outcome-1 T.M2_0003761.M0.ax0 -
row F203 M2_0003793 T.M2_0003793.s outcome-1 T.M2_0003793.M1.ax0 -
row F204 ArgSeal T.ArgSeal.s outcome-1 T.ArgSeal.ax -
row F205 ArgAl T.ArgAl.s outcome-1 T.ArgAl.ax -
row F206 ArgDecl T.ArgDecl.s outcome-1 T.ArgDecl.ax -
row F207 ArgHid T.ArgHid.s outcome-1 T.ArgHid.ax -
row F208 ArgSub T.ArgSub.s outcome-1 T.ArgSub.M2.M0.Sub.ax0 -
row F209 M2_0000258 T.M2_0000258.s outcome-1 T.M2_0000258.M2.M0.ax0 -
row F210 S4_2465020 T.S4_2465020.s outcome-1 T.S4_2465020.M4.M0.Sub0.x0,T.S4_2465020.M4.Sub4.p3 -
row F211 S4_15741362 T.S4_15741362.s outcome-1 T.S4_15741362.M3.M0.Sub0.x0,T.S4_15741362.M4.Sub3.R2.p2 -
row F212 S4_15691184 T.S4_15691184.s outcome-1 T.S4_15691184.M3.M0.Sub0.x0,T.S4_15691184.M4.Sub3.R2.p2 -
row F213 ChnII T.ChnII.s outcome-1 T.ChnII.M4.M0.Sub0.x0,T.ChnII.M4.Sub4.p3 -
row F214 PArgFix T.PArgFix.f214 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.PArgFix.Impl0.f
row F215 PArgAx T.PArgAx.f215 outcome-2 T.PArgAx.Ax.axf indices-not-mattering:Corelib.Init.Logic.eq
row F216 POutFix T.POutFix.f216 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.POutFix.Impl0.f
row F217 POutAx T.POutAx.f217 outcome-2 T.POutAx.Ax.axf indices-not-mattering:Corelib.Init.Logic.eq
row F218 PInWFix T.PInWFix.f218 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.PInWFix.Impl0.f
row F219 PInWAx T.PInWAx.f219 outcome-2 T.PInWAx.Ax.axf indices-not-mattering:Corelib.Init.Logic.eq
row F220 PReadFix T.PReadFix.f220 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.PReadFix.Impl0.f
row F221 PReadAx T.PReadAx.f221 outcome-2 T.PReadAx.Ax.axf indices-not-mattering:Corelib.Init.Logic.eq
row F222 PChainFix T.PChainFix.f222 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.PChainFix.Impl0.f
row F223 PChainAx T.PChainAx.f223 outcome-2 T.PChainAx.Ax.axf indices-not-mattering:Corelib.Init.Logic.eq
row F224 PDeepFix T.PDeepFix.f224 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.PDeepFix.Impl0.f
row F225 PDeepAx T.PDeepAx.f225 outcome-2 T.PDeepAx.Ax.axf indices-not-mattering:Corelib.Init.Logic.eq
row F226 PDeclFix T.PDeclFix.f226 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.PDeclFix.Impl0.f
row F227 PDeclAx T.PDeclAx.f227 outcome-2 T.PDeclAx.Ax.axf indices-not-mattering:Corelib.Init.Logic.eq
row F228 PDeclSubFix T.PDeclSubFix.f228 outcome-2 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.PDeclSubFix.Impl0.f
row F229 PDeclSubAx T.PDeclSubAx.f229 outcome-2 T.PDeclSubAx.Ax.axf indices-not-mattering:Corelib.Init.Logic.eq
row F230 RdAx T.RdAx.f230 outcome-2 T.RdAx.Ms.A.ax -
row F231 RdFix T.RdFix.f231 outcome-2 - unsafe-fixpoint:T.RdFix.Ms.A.g
row F232 RdAsm T.RdAsm.f232 outcome-2 T.RdAsm.Ms.A.f -
row F233 RdDecl T.RdDecl.f233 outcome-2 T.RdDecl.Ms.A.f -
row F234 RdOAx T.RdOAx.f234 outcome-2 T.RdOAx.O1.A.ax -
row F235 RdOFix T.RdOFix.f235 outcome-2 - unsafe-fixpoint:T.RdOFix.O1.A.g
row F236 RdOAsm T.RdOAsm.f236 outcome-2 T.RdOAsm.O1.A.f -
row F237 RdODecl T.RdODecl.f237 outcome-2 T.RdODecl.O1.A.f -
row F238 Z2 T.Z2.f238 outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.Z2.O.RG.A.f
row F239 Z6 T.Z6.f239 outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.Z6.M.R.f
row F240 Z8 T.Z8.f240 outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.Z8.M2.M0.f
row F241 Z9 T.Z9.f241 outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.Z9.M3.M0.f
row F242 Z10 T.Z10.f242 outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.Z10.M2.M0.Sub.f
row F243 A2 T.A2.f243 outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.A2.Mp.f
row F244 A4 T.A4.f244 outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.A4.RG.A.f
row F245 A6 T.A6.f245 outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.A6.Mp.f
row F246 X32 T.X32.pa outcome-2 T.X32.ax indices-not-mattering:Corelib.Init.Logic.eq
row F247 A4Q T.A4Q.goal outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.A4Q.RG.A.f
row F248 Z2Q T.Z2Q.goal outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.Z2Q.O.RG.A.f
row F249 Z8Q T.Z8Q.goal outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.Z8Q.M2.M0.f
row F250 X16 T.X16.pf outcome-1 T.X16.ax indices-not-mattering:Corelib.Init.Logic.eq
row F251 X16 T.X16.goal outcome-2 T.X16.ax -
row F252 X17 T.X17.pe outcome-1 T.X17.ax indices-not-mattering:Corelib.Init.Logic.eq
row F253 X17 T.X17.goal outcome-2 T.X17.ax -
row F254 X18 T.X18.pb outcome-1 T.X18.ax indices-not-mattering:Corelib.Init.Logic.eq
row F255 X18 T.X18.goal outcome-2 T.X18.ax -
row F256 X19 T.X19.pi outcome-1 T.X19.ax indices-not-mattering:Corelib.Init.Logic.eq
row F257 X19 T.X19.goal outcome-2 T.X19.ax -
row F258 X20 T.X20.ps outcome-1 T.X20.ax indices-not-mattering:Corelib.Init.Logic.eq
row F259 X20 T.X20.goal outcome-2 T.X20.ax -
row F260 Copy T.Copy.f260 outcome-2 T.Copy.Ai.q -
row F261 Copy T.Copy.f261 outcome-2 T.Copy.Aii.a,T.Copy.Aii.q -
row F262 Copy T.Copy.f262 outcome-2 T.Copy.Aid.a,T.Copy.Aid.q -
row F263 Copy T.Copy.f263 outcome-2 T.Copy.Bai.q -
row F264 Copy T.Copy.f264 outcome-2 T.Copy.Baii.a,T.Copy.Baii.q -
row F265 Copy T.Copy.f265 outcome-2 T.Copy.Au.a -
row F266 STsub T.STsub.g outcome-2 T.STsub.M1.Sub1.ax0 -
row F267 P1 T.P1.p1 outcome-1 - -
row F268 P1 T.P1.p1b outcome-1 - -
row F269 CopyForm T.CopyForm.f269 copy T.CopyForm.Rs.a,T.CopyForm.Rs.q -
row F270 CopyForm T.CopyForm.f270 copy-field T.CopyForm.Rn.Inner.a,T.CopyForm.Rn.Inner.q -
row F271 CopyForm T.CopyForm.f271 copy-field T.CopyForm.Rh.C.a,T.CopyForm.Rh.C.q -
row F272 CopyForm T.CopyForm.f272 not-copy-body T.CopyForm.Ru.a -
row F273 CopyForm T.CopyForm.f273 not-copy-sealed T.CopyForm.Rp.a -
row F274 CopyForm T.CopyForm.f274 not-copy-body T.CopyForm.Oh.R.a -
row F275 CopyForm T.CopyForm.f275 type-only T.CopyForm.Rci.q -
row F276 CopyForm T.CopyForm.f276 type-only T.CopyForm.Ric.q -
row F277 CopyForm T.CopyForm.f277 type-only T.CopyForm.Rpc.q -
row F278 CopyForm T.CopyForm.f278 copy T.CopyForm.Rgo.q -
row F279 CopyForm T.CopyForm.f279 copy-field T.CopyForm.Rs.a,T.CopyForm.Rs.q -
row F280 CopyForm T.CopyForm.f280 not-copy-application - -
row F281 CopyForm T.CopyForm.f281 copy-field T.CopyForm.Rhh.q -
row F282 CopyForm T.CopyForm.f282 copy-field T.CopyForm.Rmd.q -
row F283 CopyForm T.CopyForm.f283 copy-field - -
row F284 CopyForm T.CopyForm.f284 copy-field T.CopyForm.Ruk.q -
row F285 CopyForm T.CopyForm.f285 copy T.CopyForm.Rd.a,T.CopyForm.Rd.q -
row F286 CopyForm T.CopyForm.f286 copy T.CopyForm.Sgr.a,T.CopyForm.Sgr.q -
row F287 CopyForm T.CopyForm.f287 not-copy-application T.CopyForm.Sgu.a -
row F288 CopyForm T.CopyForm.f288 not-copy-sealed - -
row F289 CopyForm T.CopyForm.f289 not-copy-sealed T.CopyForm.Rdu.a -
row F290 CopyForm T.CopyForm.f290 copy T.CopyForm.Sgn.a,T.CopyForm.Sgn.q -
row F291 CopyForm T.CopyForm.f291 not-copy-application T.CopyForm.Sgnu.a -
row F292 CopyForm T.CopyForm.f292 copy T.CopyForm.Rw.a,T.CopyForm.Rw.q -
row F293 CopyForm T.CopyForm.f293 not-copy-sealed T.CopyForm.Rhp.a -
row F294 CopyForm T.CopyForm.f294 not-copy-sealed T.CopyForm.Rhu.a -
row F295 CopyForm T.CopyForm.f295 not-copy-application T.CopyForm.Rge.a -
row F296 CopyForm T.CopyForm.f296 copy T.CopyForm.Rhps.a,T.CopyForm.Rhps.q -
row F297 CopyForm T.CopyForm.f297 not-copy-sealed T.CopyForm.Rhpa.a -
row F298 CopyForm T.CopyForm.f298 copy T.CopyForm.Ohh2.R.a,T.CopyForm.Ohh2.R.q -
row F299 CopyForm T.CopyForm.f299 copy T.CopyForm.Rhho.C.a,T.CopyForm.Rhho.C.q -
row F300 CopyForm T.CopyForm.f300 copy T.CopyForm.Sgi.a,T.CopyForm.Sgi.q -
row F301 CopyForm T.CopyForm.f301 copy T.CopyForm.Sgr2.a,T.CopyForm.Sgr2.q -
row F302 CopyForm T.CopyForm.f302 not-copy-application T.CopyForm.Sgiu.a -
row F303 CopyForm T.CopyForm.f303 not-copy-sealed T.CopyForm.Srs.a -
row F304 CopyForm T.CopyForm.f304 copy T.CopyForm.Ohd2.Hid.R.a,T.CopyForm.Ohd2.Hid.R.q -
row F305 CopyForm T.CopyForm.f305 copy T.CopyForm.Rhhd2.Hid.R.a,T.CopyForm.Rhhd2.Hid.R.q -
row F306 CopyForm T.CopyForm.f306 not-copy-sealed T.CopyForm.Ohdf.Hid.R.a -
row F307 CopyForm T.CopyForm.f307 not-copy-sealed T.CopyForm.Rhhdf.Hid.R.a -
row F308 CopyForm T.CopyForm.f308 not-copy-sealed T.CopyForm.Rp2.a -
row F309 CopyForm T.CopyForm.f309 copy T.CopyForm.Rbod.a,T.CopyForm.Rbod.q -
row F310 CopyForm T.CopyForm.f310 copy T.CopyForm.Sis.a,T.CopyForm.Sis.q -
row F311 CopyForm T.CopyForm.f311 copy T.CopyForm.Ohs.R.a,T.CopyForm.Ohs.R.q -
row F312 CopyForm T.CopyForm.f312 not-copy-application T.CopyForm.Rgt.a -
row F313 CopyForm T.CopyForm.f313 not-copy-application T.CopyForm.Rgd.a -
row F314 CopyForm T.CopyForm.f314 copy-field - -
row F315 CopyForm T.CopyForm.f315 copy T.CopyForm.Rgo2.a,T.CopyForm.Rgo2.q -
row F316 CopyForm T.CopyForm.f316 not-copy-sealed T.CopyForm.Sars.a -
row F317 CopyForm T.CopyForm.f317 copy T.CopyForm.Sasp.a,T.CopyForm.Sasp.q -
row F318 CopyForm T.CopyForm.f318 copy T.CopyForm.Srsp.a,T.CopyForm.Srsp.q -
row F319 CopyForm T.CopyForm.f319 not-copy-application T.CopyForm.Rge2.a -
row F320 CopyForm T.CopyForm.f320 copy T.CopyForm.Sdd.q -
row F321 CopyForm T.CopyForm.f321 copy T.CopyForm.Rna.a,T.CopyForm.Rna.q -
row F322 CopyForm T.CopyForm.f322 copy T.CopyForm.Rnn.a,T.CopyForm.Rnn.q -
row F323 CopyForm T.CopyForm.f323 copy T.CopyForm.Raid.a,T.CopyForm.Raid.q -
row F324 CopyForm T.CopyForm.f324 not-copy-sealed T.CopyForm.Rnau.a -
row F325 CopyForm T.CopyForm.f325 copy T.CopyForm.Rdx.q -
row F326 CopyForm T.CopyForm.f326 copy T.CopyForm.Sgx.a,T.CopyForm.Sgx.q -
row F327 CopyForm T.CopyForm.f327 copy T.CopyForm.Rde.a,T.CopyForm.Rde.q -
row F328 CopyForm T.CopyForm.f328 copy T.CopyForm.Sin.a,T.CopyForm.Sin.q -
row F329 CopyForm T.CopyForm.f329 copy T.CopyForm.Sia.a,T.CopyForm.Sia.q -
row F330 CopyForm T.CopyForm.f330 copy T.CopyForm.Sin2.a,T.CopyForm.Sin2.q -
row F331 CopyForm T.CopyForm.f331 copy T.CopyForm.Rda.a,T.CopyForm.Rda.q -
row F332 CopyForm T.CopyForm.f332 copy T.CopyForm.Rnb.a,T.CopyForm.Rnb.q -
row F333 CopyForm T.CopyForm.f333 not-copy-body T.CopyForm.Rgf.a -
row F334 CopyForm T.CopyForm.f334 copy T.CopyForm.Rga.a,T.CopyForm.Rga.q -
row F335 CopyForm T.CopyForm.f335 copy T.CopyForm.Rgb5.a,T.CopyForm.Rgb5.q -
row F336 CopyForm T.CopyForm.f336 copy T.CopyForm.Ohn.R.a,T.CopyForm.Ohn.R.q -
row F337 CopyForm T.CopyForm.f337 copy T.CopyForm.Rn3.a,T.CopyForm.Rn3.q -
row F338 CopyForm T.CopyForm.f338 copy T.CopyForm.Swn.a,T.CopyForm.Swn.q -
row F339 CopyForm T.CopyForm.f339 copy T.CopyForm.Sna.q -
row F340 CopyForm T.CopyForm.f340 copy T.CopyForm.Snn.q -
row F341 CopyForm T.CopyForm.f341 not-copy-body T.CopyForm.Rgf2.a -
row F342 CopyForm T.CopyForm.f342 not-copy-body T.CopyForm.Rguf.a -
row F343 CopyForm T.CopyForm.f343 not-copy-body T.CopyForm.Rgpp.a -
row F344 CopyForm T.CopyForm.f344 not-copy-body T.CopyForm.Rgq.a -
row F345 CopyForm T.CopyForm.f345 not-copy-body T.CopyForm.Rhf.a -
row F346 CopyForm T.CopyForm.f346 copy T.CopyForm.Rdf.a,T.CopyForm.Rdf.q -
row F347 CopyForm T.CopyForm.f347 not-copy-body T.CopyForm.Rko.a -
row F348 CopyForm T.CopyForm.f348 not-copy-body T.CopyForm.Rgu0.a -
row F349 CopyForm T.CopyForm.f349 copy T.CopyForm.Rfa.a,T.CopyForm.Rfa.q -
row F350 CopyForm T.CopyForm.f350 copy T.CopyForm.Rfe.a,T.CopyForm.Rfe.q -
row F351 CopyForm T.CopyForm.f351 copy T.CopyForm.Rfp.a,T.CopyForm.Rfp.q -
row F352 CopyForm T.CopyForm.f352 copy T.CopyForm.Rfs.a,T.CopyForm.Rfs.q -
row F353 CopyForm T.CopyForm.f353 copy T.CopyForm.Rfni.a,T.CopyForm.Rfni.q -
row F354 CopyForm T.CopyForm.f354 not-copy-sealed T.CopyForm.Rpsf.a -
row F355 CopyForm T.CopyForm.f355 not-copy-body - -
row F356 CopyForm T.CopyForm.f356 type-only T.CopyForm.A0.q -
row F357 CopyForm T.CopyForm.f357 copy-field T.CopyForm.A5.In.q -
row F358 CopyForm T.CopyForm.f358 copy T.CopyForm.Rdn.a,T.CopyForm.Rdn.q -
row F359 CopyForm T.CopyForm.f359 copy T.CopyForm.Rg0.a,T.CopyForm.Rg0.q -
row F360 CopyForm T.CopyForm.f360 copy T.CopyForm.Sl.a,T.CopyForm.Sl.q -
row F361 CopyForm T.CopyForm.f361 not-copy-body T.CopyForm.Rwl.a -
row F362 CopyForm T.CopyForm.f362 not-copy-body T.CopyForm.Rdwl.a -
row F363 CopyForm T.CopyForm.f363 copy-field T.CopyForm.A8.Cb.In.q -
row F364 CopyForm T.CopyForm.f364 copy T.CopyForm.R6.q -
row F365 CopyForm T.CopyForm.f365 copy T.CopyForm.R7.q -
row F366 CopyForm T.CopyForm.f366 copy T.CopyForm.R62.q -
row F367 CopyForm T.CopyForm.f367 copy T.CopyForm.Ri6.q -
row F368 CopyForm T.CopyForm.f368 copy T.CopyForm.Rx.q -
row F369 CopyForm T.CopyForm.f369 not-copy-body T.CopyForm.Rhn.a -
row F370 CopyForm T.CopyForm.f370 not-copy-body T.CopyForm.Rho.a -
row F371 CopyForm T.CopyForm.f371 copy T.CopyForm.Rxw.q -
row F372 CopyForm T.CopyForm.f372 copy T.CopyForm.Rxwa.a,T.CopyForm.Rxwa.q -
row F373 CopyForm T.CopyForm.f373 not-copy-body - -
row F374 CopyForm T.CopyForm.f374 not-copy-body - -
row F375 CopyForm T.CopyForm.f375 not-copy-body - -
row F376 Al T.Al.f376 outcome-1 - -
row F377 OwnSub T.OwnSub.f377 copy T.OwnSub.R1.q -
row F378 OwnSub T.OwnSub.f378 copy T.OwnSub.R1n.q -
row F379 OwnSub T.OwnSub.f379 copy T.OwnSub.R1a.a,T.OwnSub.R1a.q -
row F380 OwnSub T.OwnSub.f380 copy T.OwnSub.R2.q -
row F381 OwnSub T.OwnSub.f381 copy T.OwnSub.R3.q -
row F382 OwnSub T.OwnSub.f382 copy T.OwnSub.R4.q -
row F383 OwnSub T.OwnSub.f383 not-copy-body - -
row F384 OwnSub T.OwnSub.f384 copy T.OwnSub.Ri1.q -
row F385 OwnSub T.OwnSub.f385 copy T.OwnSub.Ri2.q -
row F386 OwnSub T.OwnSub.f386 copy T.OwnSub.Ri3.q -
row F387 OwnSub T.OwnSub.f387 copy T.OwnSub.Ri4.q -
row F388 OwnSub T.OwnSub.f388 copy T.OwnSub.Rs1.q -
row F389 OwnSub T.OwnSub.f389 copy T.OwnSub.Rs2.q -
row F390 OwnSub T.OwnSub.f390 copy T.OwnSub.Rs3.q -
row F391 OwnSub T.OwnSub.f391 copy T.OwnSub.Rs4.q -
row F392 OwnSub T.OwnSub.f392 not-copy-body - -
row F393 OwnSub T.OwnSub.f393 not-copy-body - -
row F394 OwnSub T.OwnSub.f394 copy T.OwnSub.Nc1.R.q -
row F395 OwnSub T.OwnSub.f395 copy T.OwnSub.Nc2.R.q -
row F396 OwnSub T.OwnSub.f396 copy T.OwnSub.Nc3.R.q -
row F397 OwnSub T.OwnSub.f397 copy T.OwnSub.Nc4.R.q -
row F398 OwnSub T.OwnSub.f398 not-copy-body - -
row F399 OwnView T.OwnView.f399 copy T.OwnView.RH1.R.q -
row F400 OwnView T.OwnView.f400 copy T.OwnView.RH2.R.q -
row F401 OwnView T.OwnView.f401 copy T.OwnView.RH3.R.q -
row F402 OwnView T.OwnView.f402 copy T.OwnView.RH4.R.q -
row F403 OwnView T.OwnView.f403 not-copy-body - -
row F404 OwnView T.OwnView.f404 copy T.OwnView.Rg1.C.q -
row F405 OwnView T.OwnView.f405 copy T.OwnView.Rg2.C.q -
row F406 OwnView T.OwnView.f406 copy T.OwnView.Rg3.C.q -
row F407 OwnView T.OwnView.f407 copy T.OwnView.Rg4.C.q -
row F408 OwnView T.OwnView.f408 not-copy-body - -
row F409 OwnView T.OwnView.f409 copy T.OwnView.Nr1.R.q -
row F410 OwnView T.OwnView.f410 copy T.OwnView.Nr2.R.q -
row F411 OwnView T.OwnView.f411 copy T.OwnView.Nr3.R.q -
row F412 OwnView T.OwnView.f412 copy T.OwnView.Nr4.R.q -
row F413 OwnView T.OwnView.f413 not-copy-body - -
row F414 OwnView T.OwnView.f414 copy T.OwnView.Nd1.R.q -
row F415 OwnView T.OwnView.f415 copy T.OwnView.Nd2.R.q -
row F416 OwnView T.OwnView.f416 copy T.OwnView.Nd3.R.q -
row F417 OwnView T.OwnView.f417 copy T.OwnView.Nd4.R.q -
row F418 OwnView T.OwnView.f418 not-copy-body - -
row F419 OwnView T.OwnView.f419 copy T.OwnView.Np.R.q -
row F420 OwnView T.OwnView.f420 not-copy-body - -
row F421 OwnView T.OwnView.f421 copy T.OwnView.Nk.KK.R.q -
row F422 OwnView T.OwnView.f422 copy T.OwnView.KKo.R.q -
row F423 OwnViewAx T.OwnViewAx.f423 copy T.OwnViewAx.RHa1.R.a,T.OwnViewAx.RHa1.R.q -
row F424 OwnViewAx T.OwnViewAx.f424 copy T.OwnViewAx.RHa2.R.a,T.OwnViewAx.RHa2.R.q -
row F425 OwnViewAx T.OwnViewAx.f425 copy T.OwnViewAx.RHa3.R.a,T.OwnViewAx.RHa3.R.q -
row F426 OwnViewAx T.OwnViewAx.f426 copy T.OwnViewAx.RHa4.R.a,T.OwnViewAx.RHa4.R.q -
row F427 OwnViewAx T.OwnViewAx.f427 copy T.OwnViewAx.Rga1.C.a,T.OwnViewAx.Rga1.C.q -
row F428 OwnViewAx T.OwnViewAx.f428 copy T.OwnViewAx.Rga2.C.a,T.OwnViewAx.Rga2.C.q -
row F429 OwnViewAx T.OwnViewAx.f429 copy T.OwnViewAx.Rga3.C.a,T.OwnViewAx.Rga3.C.q -
row F430 OwnViewAx T.OwnViewAx.f430 copy T.OwnViewAx.Rga4.C.a,T.OwnViewAx.Rga4.C.q -
row F431 OwnViewAx T.OwnViewAx.f431 copy T.OwnViewAx.Nra1.R.a,T.OwnViewAx.Nra1.R.q -
row F432 OwnViewAx T.OwnViewAx.f432 copy T.OwnViewAx.Nra2.R.a,T.OwnViewAx.Nra2.R.q -
row F433 OwnViewAx T.OwnViewAx.f433 copy T.OwnViewAx.Nra3.R.a,T.OwnViewAx.Nra3.R.q -
row F434 OwnViewAx T.OwnViewAx.f434 copy T.OwnViewAx.Nra4.R.a,T.OwnViewAx.Nra4.R.q -
row F435 OwnViewAx T.OwnViewAx.f435 copy T.OwnViewAx.Nda1.R.a,T.OwnViewAx.Nda1.R.q -
row F436 OwnViewAx T.OwnViewAx.f436 copy T.OwnViewAx.Nda2.R.a,T.OwnViewAx.Nda2.R.q -
row F437 OwnViewAx T.OwnViewAx.f437 copy T.OwnViewAx.Nda3.R.a,T.OwnViewAx.Nda3.R.q -
row F438 OwnViewAx T.OwnViewAx.f438 copy T.OwnViewAx.Nda4.R.a,T.OwnViewAx.Nda4.R.q -
row F439 OwnViewAx T.OwnViewAx.f439 copy T.OwnViewAx.Npa.R.a,T.OwnViewAx.Npa.R.q -
row F440 OwnViewAx T.OwnViewAx.f440 copy T.OwnViewAx.Npp.R.q -
row F441 OwnBind T.OwnBind.f441 copy T.OwnBind.RGa1.C.q -
row F442 OwnBind T.OwnBind.f442 copy T.OwnBind.RGa2.C.q -
row F443 OwnBind T.OwnBind.f443 copy T.OwnBind.RGa3.C.q -
row F444 OwnBind T.OwnBind.f444 copy T.OwnBind.RGa4.C.q -
row F445 OwnBind T.OwnBind.f445 copy T.OwnBind.RHb1.R.q -
row F446 OwnBind T.OwnBind.f446 copy T.OwnBind.RHb2.R.q -
row F447 OwnBind T.OwnBind.f447 copy T.OwnBind.RHb3.R.q -
row F448 OwnBind T.OwnBind.f448 copy T.OwnBind.RHb4.R.q -
row F449 OwnBind T.OwnBind.f449 copy T.OwnBind.RGy1.C.q -
row F450 OwnBind T.OwnBind.f450 copy T.OwnBind.RGy2.C.q -
row F451 OwnBind T.OwnBind.f451 copy T.OwnBind.RGy3.C.q -
row F452 OwnBind T.OwnBind.f452 copy T.OwnBind.RGy4.C.q -
row F453 OwnBind T.OwnBind.f453 copy T.OwnBind.RGn1.C.q -
row F454 OwnBind T.OwnBind.f454 copy T.OwnBind.RGn2.C.q -
row F455 OwnBind T.OwnBind.f455 copy T.OwnBind.RGn3.C.q -
row F456 OwnBind T.OwnBind.f456 copy T.OwnBind.RGn4.C.q -
row F457 OwnBind T.OwnBind.f457 copy T.OwnBind.RGj1.C.q -
row F458 OwnBind T.OwnBind.f458 copy T.OwnBind.RGj2.C.q -
row F459 OwnBind T.OwnBind.f459 copy T.OwnBind.RGj3.C.q -
row F460 OwnBind T.OwnBind.f460 copy T.OwnBind.RGj4.C.q -
row F461 OwnBind T.OwnBind.f461 copy T.OwnBind.Gi1.Rgi.C.q -
row F462 OwnBind T.OwnBind.f462 copy T.OwnBind.Gi2.Rgi.C.q -
row F463 OwnBind T.OwnBind.f463 copy T.OwnBind.Gi3.Rgi.C.q -
row F464 OwnBind T.OwnBind.f464 copy T.OwnBind.Gi4.Rgi.C.q -
row F465 OwnBind T.OwnBind.f465 not-copy-body - -
row F466 OwnBind T.OwnBind.f466 copy T.OwnBind.RGs1.C.q -
row F467 OwnBind T.OwnBind.f467 copy T.OwnBind.RGs2.C.q -
row F468 OwnBind T.OwnBind.f468 copy T.OwnBind.RGs3.C.q -
row F469 OwnBind T.OwnBind.f469 copy T.OwnBind.RGs4.C.q -
row F470 OwnBind T.OwnBind.f470 not-copy-body - -
row F471 OwnBind T.OwnBind.f471 copy T.OwnBind.RO1.Na.R.q -
row F472 OwnBind T.OwnBind.f472 copy T.OwnBind.RO2.Na.R.q -
row F473 OwnBind T.OwnBind.f473 copy T.OwnBind.RO3.Na.R.q -
row F474 OwnBind T.OwnBind.f474 copy T.OwnBind.RO4.Na.R.q -
row F475 OwnBind T.OwnBind.f475 copy T.OwnBind.RO1.Na.R.q -
row F476 OwnBind T.OwnBind.f476 copy T.OwnBind.RO2.Na.R.q -
row F477 OwnBind T.OwnBind.f477 copy T.OwnBind.RO3.Na.R.q -
row F478 OwnBind T.OwnBind.f478 copy T.OwnBind.RO4.Na.R.q -
row F479 OwnBind T.OwnBind.f479 not-copy-body - -
row F480 OwnBind T.OwnBind.f480 copy T.OwnBind.RO1.Na.R.q -
row F481 OwnBind T.OwnBind.f481 copy T.OwnBind.RO2.Na.R.q -
row F482 OwnBind T.OwnBind.f482 copy T.OwnBind.RO3.Na.R.q -
row F483 OwnBind T.OwnBind.f483 copy T.OwnBind.RO4.Na.R.q -
row F484 OwnBind T.OwnBind.f484 not-copy-body - -
row F485 OwnBindAx T.OwnBindAx.f485 copy T.OwnBindAx.RGaa1.C.a,T.OwnBindAx.RGaa1.C.q -
row F486 OwnBindAx T.OwnBindAx.f486 copy T.OwnBindAx.RGaa2.C.a,T.OwnBindAx.RGaa2.C.q -
row F487 OwnBindAx T.OwnBindAx.f487 copy T.OwnBindAx.RGaa3.C.a,T.OwnBindAx.RGaa3.C.q -
row F488 OwnBindAx T.OwnBindAx.f488 copy T.OwnBindAx.RGaa4.C.a,T.OwnBindAx.RGaa4.C.q -
row F489 OwnBindAx T.OwnBindAx.f489 copy T.OwnBindAx.RHba1.R.a,T.OwnBindAx.RHba1.R.q -
row F490 OwnBindAx T.OwnBindAx.f490 copy T.OwnBindAx.RHba2.R.a,T.OwnBindAx.RHba2.R.q -
row F491 OwnBindAx T.OwnBindAx.f491 copy T.OwnBindAx.RHba3.R.a,T.OwnBindAx.RHba3.R.q -
row F492 OwnBindAx T.OwnBindAx.f492 copy T.OwnBindAx.RHba4.R.a,T.OwnBindAx.RHba4.R.q -
row F493 OwnBindAx T.OwnBindAx.f493 copy T.OwnBindAx.RGya1.C.a,T.OwnBindAx.RGya1.C.q -
row F494 OwnBindAx T.OwnBindAx.f494 copy T.OwnBindAx.RGya2.C.a,T.OwnBindAx.RGya2.C.q -
row F495 OwnBindAx T.OwnBindAx.f495 copy T.OwnBindAx.RGya3.C.a,T.OwnBindAx.RGya3.C.q -
row F496 OwnBindAx T.OwnBindAx.f496 copy T.OwnBindAx.RGya4.C.a,T.OwnBindAx.RGya4.C.q -
row F497 OwnBindAx T.OwnBindAx.f497 copy T.OwnBindAx.RGna1.C.a,T.OwnBindAx.RGna1.C.q -
row F498 OwnBindAx T.OwnBindAx.f498 copy T.OwnBindAx.RGna2.C.a,T.OwnBindAx.RGna2.C.q -
row F499 OwnBindAx T.OwnBindAx.f499 copy T.OwnBindAx.RGna3.C.a,T.OwnBindAx.RGna3.C.q -
row F500 OwnBindAx T.OwnBindAx.f500 copy T.OwnBindAx.RGna4.C.a,T.OwnBindAx.RGna4.C.q -
row F501 OwnBindAx T.OwnBindAx.f501 copy T.OwnBindAx.RGja1.C.a,T.OwnBindAx.RGja1.C.q -
row F502 OwnBindAx T.OwnBindAx.f502 copy T.OwnBindAx.RGja2.C.a,T.OwnBindAx.RGja2.C.q -
row F503 OwnBindAx T.OwnBindAx.f503 copy T.OwnBindAx.RGja3.C.a,T.OwnBindAx.RGja3.C.q -
row F504 OwnBindAx T.OwnBindAx.f504 copy T.OwnBindAx.RGja4.C.a,T.OwnBindAx.RGja4.C.q -
row F505 OwnBindAx T.OwnBindAx.f505 copy T.OwnBindAx.Gia1.Rgi.C.a,T.OwnBindAx.Gia1.Rgi.C.q -
row F506 OwnBindAx T.OwnBindAx.f506 copy T.OwnBindAx.Gia2.Rgi.C.a,T.OwnBindAx.Gia2.Rgi.C.q -
row F507 OwnBindAx T.OwnBindAx.f507 copy T.OwnBindAx.Gia3.Rgi.C.a,T.OwnBindAx.Gia3.Rgi.C.q -
row F508 OwnBindAx T.OwnBindAx.f508 copy T.OwnBindAx.Gia4.Rgi.C.a,T.OwnBindAx.Gia4.Rgi.C.q -
row F509 OwnBindAx T.OwnBindAx.f509 not-copy-body T.OwnBindAx.RGaau.C.a -
row F510 OwnBindAx T.OwnBindAx.f510 copy T.OwnBindAx.RGsa1.C.a,T.OwnBindAx.RGsa1.C.q -
row F511 OwnBindAx T.OwnBindAx.f511 copy T.OwnBindAx.RGsa2.C.a,T.OwnBindAx.RGsa2.C.q -
row F512 OwnBindAx T.OwnBindAx.f512 copy T.OwnBindAx.RGsa3.C.a,T.OwnBindAx.RGsa3.C.q -
row F513 OwnBindAx T.OwnBindAx.f513 copy T.OwnBindAx.RGsa4.C.a,T.OwnBindAx.RGsa4.C.q -
row F514 OwnBindAx T.OwnBindAx.f514 not-copy-body T.OwnBindAx.RGsau.C.a -
row F515 OwnBindAx T.OwnBindAx.f515 copy T.OwnBindAx.ROa1.Na.R.a,T.OwnBindAx.ROa1.Na.R.q -
row F516 OwnBindAx T.OwnBindAx.f516 copy T.OwnBindAx.ROa2.Na.R.a,T.OwnBindAx.ROa2.Na.R.q -
row F517 OwnBindAx T.OwnBindAx.f517 copy T.OwnBindAx.ROa3.Na.R.a,T.OwnBindAx.ROa3.Na.R.q -
row F518 OwnBindAx T.OwnBindAx.f518 copy T.OwnBindAx.ROa4.Na.R.a,T.OwnBindAx.ROa4.Na.R.q -
row F519 OwnBindAx T.OwnBindAx.f519 copy T.OwnBindAx.ROa1.Na.R.a,T.OwnBindAx.ROa1.Na.R.q -
row F520 OwnBindAx T.OwnBindAx.f520 copy T.OwnBindAx.ROa2.Na.R.a,T.OwnBindAx.ROa2.Na.R.q -
row F521 OwnBindAx T.OwnBindAx.f521 copy T.OwnBindAx.ROa3.Na.R.a,T.OwnBindAx.ROa3.Na.R.q -
row F522 OwnBindAx T.OwnBindAx.f522 copy T.OwnBindAx.ROa4.Na.R.a,T.OwnBindAx.ROa4.Na.R.q -
row F523 OwnBindAx T.OwnBindAx.f523 not-copy-body T.OwnBindAx.ROau.Na.R.a -
row F524 OwnBindAx T.OwnBindAx.f524 copy T.OwnBindAx.ROa1.Na.R.a,T.OwnBindAx.ROa1.Na.R.q -
row F525 OwnBindAx T.OwnBindAx.f525 copy T.OwnBindAx.ROa2.Na.R.a,T.OwnBindAx.ROa2.Na.R.q -
row F526 OwnBindAx T.OwnBindAx.f526 copy T.OwnBindAx.ROa3.Na.R.a,T.OwnBindAx.ROa3.Na.R.q -
row F527 OwnBindAx T.OwnBindAx.f527 copy T.OwnBindAx.ROa4.Na.R.a,T.OwnBindAx.ROa4.Na.R.q -
row F528 OwnBindAx T.OwnBindAx.f528 not-copy-body T.OwnBindAx.ROau.Na.R.a -
row F529 OwnNest T.OwnNest.f529 copy T.OwnNest.RGb1.C.q -
row F530 OwnNest T.OwnNest.f530 copy T.OwnNest.RGb2.C.q -
row F531 OwnNest T.OwnNest.f531 copy T.OwnNest.RGb3.C.q -
row F532 OwnNest T.OwnNest.f532 copy T.OwnNest.RGb4.C.q -
row F533 OwnNest T.OwnNest.f533 not-copy-body - -
row F534 OwnNest T.OwnNest.f534 copy T.OwnNest.R41.KK.C.q -
row F535 OwnNest T.OwnNest.f535 copy T.OwnNest.R42.KK.C.q -
row F536 OwnNest T.OwnNest.f536 copy T.OwnNest.R43.KK.C.q -
row F537 OwnNest T.OwnNest.f537 copy T.OwnNest.R44.KK.C.q -
row F538 OwnNest T.OwnNest.f538 not-copy-body - -
row F539 OwnNestAx T.OwnNestAx.f539 copy T.OwnNestAx.RGba1.C.a,T.OwnNestAx.RGba1.C.q -
row F540 OwnNestAx T.OwnNestAx.f540 copy T.OwnNestAx.RGba2.C.a,T.OwnNestAx.RGba2.C.q -
row F541 OwnNestAx T.OwnNestAx.f541 copy T.OwnNestAx.RGba3.C.a,T.OwnNestAx.RGba3.C.q -
row F542 OwnNestAx T.OwnNestAx.f542 copy T.OwnNestAx.RGba4.C.a,T.OwnNestAx.RGba4.C.q -
row F543 OwnNestAx T.OwnNestAx.f543 not-copy-body T.OwnNestAx.RGbau.C.a -
row F544 OwnNestAx T.OwnNestAx.f544 copy T.OwnNestAx.R4a1.KK.C.a,T.OwnNestAx.R4a1.KK.C.q -
row F545 OwnNestAx T.OwnNestAx.f545 copy T.OwnNestAx.R4a2.KK.C.a,T.OwnNestAx.R4a2.KK.C.q -
row F546 OwnNestAx T.OwnNestAx.f546 copy T.OwnNestAx.R4a3.KK.C.a,T.OwnNestAx.R4a3.KK.C.q -
row F547 OwnNestAx T.OwnNestAx.f547 copy T.OwnNestAx.R4a4.KK.C.a,T.OwnNestAx.R4a4.KK.C.q -
row F548 OwnNestAx T.OwnNestAx.f548 not-copy-body T.OwnNestAx.R4au.KK.C.a -
row F549 OwnDecl T.OwnDecl.f549 copy T.OwnDecl.Rd.q -
row F550 OwnDecl T.OwnDecl.f550 copy T.OwnDecl.Ri.q -
row F551 OwnDecl T.OwnDecl.f551 not-copy-body - -
row F552 OwnDecl T.OwnDecl.f552 copy T.OwnDecl.Rda.a,T.OwnDecl.Rda.q -
row F553 OwnDecl T.OwnDecl.f553 copy T.OwnDecl.Ria.a,T.OwnDecl.Ria.q -
row F554 OwnDecl T.OwnDecl.f554 not-copy-body T.OwnDecl.Rua.a -
row F555 NoApp T.NoApp.s5 outcome-1 - unsafe-fixpoint:T.NoApp.A.loop,unsafe-fixpoint:T.NoApp.B.loop
row F556 NoApp T.NoApp.s5b outcome-1 - unsafe-fixpoint:T.NoApp.B.loop
row F557 NoApp T.NoApp.s5c outcome-1 - unsafe-fixpoint:T.NoApp.A.loop,unsafe-fixpoint:T.NoApp.B2.loop
row F558 NoApp T.NoApp.s6 outcome-1 - assumed-positive:T.NoApp.AI.I,assumed-positive:T.NoApp.BI.I
row F559 MkHid T.MkHid.f559 not-copy-body - -
row F560 MkHid T.MkHid.f560 not-copy-body - -
row F561 MkHid T.MkHid.f561 not-copy-body T.MkHid.RRa.a -
row F562 MkHid T.MkHid.f562 not-copy-body T.MkHid.RRba.a -
row F563 TwoDecl T.TwoDecl.s63 outcome-2 T.TwoDecl.RF.a unsafe-fixpoint:T.TwoDecl.A.loop,unsafe-fixpoint:T.TwoDecl.B.loop
row F564 TwoDecl T.TwoDecl.s64 outcome-1 - unsafe-fixpoint:T.TwoDecl.C.loop,unsafe-fixpoint:T.TwoDecl.RG.loop
row F565 TwoDecl T.TwoDecl.s65 outcome-2 - unsafe-fixpoint:T.TwoDecl.A.loop,unsafe-fixpoint:T.TwoDecl.B.loop
row F566 NoApp T.NoApp.s7 not-algebraic - unsafe-fixpoint:T.NoApp.O.Hid.loop,unsafe-fixpoint:T.NoApp.O.Sub.loop
row F567 TwoBody T.TwoBody.h1 outcome-2 - unsafe-fixpoint:T.TwoBody.R1.A.loop,unsafe-fixpoint:T.TwoBody.R1.B.loop
row F568 TwoBody T.TwoBody.h2 outcome-2 - unsafe-fixpoint:T.TwoBody.A0.loop,unsafe-fixpoint:T.TwoBody.R2.B.loop
row F569 TwoBody T.TwoBody.h3 outcome-2 - unsafe-fixpoint:T.TwoBody.R3.C.loop,unsafe-fixpoint:T.TwoBody.R3.RG.loop
row F570 TwoBody T.TwoBody.h4 outcome-2 - unsafe-fixpoint:T.TwoBody.R4.A.loop
row F571 Manifest T.Manifest.h1 outcome-2 - unsafe-fixpoint:T.Manifest.R1.A.loop,unsafe-fixpoint:T.Manifest.R1.B.loop
row F572 Manifest T.Manifest.h2 outcome-2 - unsafe-fixpoint:T.Manifest.A0.loop,unsafe-fixpoint:T.Manifest.R2.B.loop
row F573 Manifest T.Manifest.h3 outcome-2 - unsafe-fixpoint:T.Manifest.R3.C.loop,unsafe-fixpoint:T.Manifest.R3.RG.loop
row F574 OwnDecl T.OwnDecl.f574 copy T.OwnDecl.Rdf.q unsafe-fixpoint:T.OwnDecl.Rdf.loop
row F575 OwnDecl T.OwnDecl.f575 copy T.OwnDecl.Rif.q unsafe-fixpoint:T.OwnDecl.Rif.loop
row F576 OwnDecl T.OwnDecl.f576 not-copy-body - unsafe-fixpoint:T.OwnDecl.Ruf.loop
row F577 NestedId T.NestedId.h77 outcome-2 - unsafe-fixpoint:T.NestedId.R1.A.N.loop,unsafe-fixpoint:T.NestedId.R1.B.N.loop
row F578 NestedId T.NestedId.h78 outcome-2 - unsafe-fixpoint:T.NestedId.R2.A.N.loop,unsafe-fixpoint:T.NestedId.R2.B.N.loop
row F579 NestedId T.NestedId.h79 outcome-2 - unsafe-fixpoint:T.NestedId.R3.A.N.loop,unsafe-fixpoint:T.NestedId.R3.B.N.loop
row F580 NestedId T.NestedId.h80 outcome-2 - unsafe-fixpoint:T.NestedId.R3.A.N.loop,unsafe-fixpoint:T.NestedId.R3.C.N.loop
row F581 NestedId T.NestedId.h81 outcome-2 - unsafe-fixpoint:T.NestedId.R4.A.N.loop,unsafe-fixpoint:T.NestedId.R4.B.N.loop
row F582 NestedId T.NestedId.h82 outcome-2 - assumed-positive:T.NestedId.R5.AI.N.I,assumed-positive:T.NestedId.R5.BI.N.I
row F583 NestedId T.NestedId.h83 outcome-2 - unsafe-fixpoint:T.NestedId.R6.A.N.loop
row F584 NestedId T.NestedId.h84 outcome-2 - unsafe-fixpoint:T.NestedId.R7.A.N.loop
row F585 NestedId T.NestedId.h85 outcome-2 - unsafe-fixpoint:T.NestedId.R8.A.N.loop
row F586 SigAl T.SigAl.h86 outcome-2 - unsafe-fixpoint:T.SigAl.R1.A.N.loop,unsafe-fixpoint:T.SigAl.R1.B.N.loop
row F587 SigAl T.SigAl.h87 outcome-2 - unsafe-fixpoint:T.SigAl.R1.A.N.loop,unsafe-fixpoint:T.SigAl.R1.Y.loop
row F588 SigAl T.SigAl.h88 outcome-2 T.SigAl.R2.Y.x unsafe-fixpoint:T.SigAl.R2.A.x,unsafe-fixpoint:T.SigAl.R2.B.x,unsafe-fixpoint:T.SigAl.R2.Y.x
row F589 SigAl T.SigAl.h89 outcome-2 - unsafe-fixpoint:T.SigAl.R3.A.N.loop,unsafe-fixpoint:T.SigAl.R3.B.N.loop
row F590 SigAl T.SigAl.h90 outcome-2 - unsafe-fixpoint:T.SigAl.R4.A.N.loop,unsafe-fixpoint:T.SigAl.R4.B.N.loop
row F591 SigAl T.SigAl.h91 outcome-2 - unsafe-fixpoint:T.SigAl.R4.A.N.loop,unsafe-fixpoint:T.SigAl.R4.Y.loop
row F592 SigAl T.SigAl.h92 outcome-2 - unsafe-fixpoint:T.SigAl.R5.A.N.loop,unsafe-fixpoint:T.SigAl.R5.B.N.loop
row F593 SigAl T.SigAl.h93 outcome-2 - unsafe-fixpoint:T.SigAl.R5.A.N.loop,unsafe-fixpoint:T.SigAl.R5.Y.loop
row F594 NestedId T.NestedId.h94 outcome-2 T.NestedId.R9.M.A.x unsafe-fixpoint:T.NestedId.R9.M.A.x
row F595 NestedId T.NestedId.h95 outcome-2 T.NestedId.R10.A.x unsafe-fixpoint:T.NestedId.R10.A.x
row F596 O3_0626147 T.O3_0626147.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.O3_0626147.M1.Sub1.f0
row F597 O3_0235075 T.O3_0235075.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.O3_0235075.M3.f0
row F598 O3_0626247 T.O3_0626247.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.O3_0626247.M1.Sub1.f0,unsafe-fixpoint:T.O3_0626247.M2.Sub1.f0
row F599 Mixed T.Mixed.mixed outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.O3_0626147.M1.Sub1.f0,unsafe-fixpoint:T.O3_0626247.M1.Sub1.f0,unsafe-fixpoint:T.O3_0626247.M2.Sub1.f0
row F600 IdAlias T.IdAlias.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.IdAlias.M1.Sub1.f0,unsafe-fixpoint:T.IdAlias.M2.Sub1.f0
row F601 IdGate T.IdGate.M.x outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.IdGate.G.f,unsafe-fixpoint:T.IdGate.M.f
row F602 O3_0626147 T.O3_0626147.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.O3_0626147.M1.Sub1.f0
row F603 O3_0626247 T.O3_0626247.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.O3_0626247.M1.Sub1.f0,unsafe-fixpoint:T.O3_0626247.M2.Sub1.f0
row F604 D3_0013301 T.D3_0013301.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.D3_0013301.P0.f0
row F605 D3_0013302 T.D3_0013302.s outcome-1 - -
row F606 D3_0012824 T.D3_0012824.s outcome-1 - -
row F607 D3_0012984 T.D3_0012984.s outcome-1 - -
row F608 D3_0013144 T.D3_0013144.s outcome-1 - -
row F609 D3_0013304 T.D3_0013304.s outcome-1 - -
row F610 D3_0013464 T.D3_0013464.s outcome-1 - -
row F611 D0_0001443 T.D0_0001443.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.D0_0001443.P0.f0
row F612 D0_0001444 T.D0_0001444.s outcome-1 - -
row F613 D0_0001445 T.D0_0001445.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.D0_0001445.P0.f0
row F614 D0_0001446 T.D0_0001446.s outcome-1 - -
row F615 D0_0001447 T.D0_0001447.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.D0_0001447.P0.f0
row F616 D0_0001448 T.D0_0001448.s outcome-1 - -
row F617 D1_0003843 T.D1_0003843.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.D1_0003843.P0.f0
row F618 D1_0003844 T.D1_0003844.s outcome-1 - -
row F619 D1_0003845 T.D1_0003845.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.D1_0003845.P0.f0
row F620 D1_0003846 T.D1_0003846.s outcome-1 - -
row F621 D1_0003847 T.D1_0003847.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.D1_0003847.P0.f0
row F622 D1_0003848 T.D1_0003848.s outcome-1 - -
row F623 D2_0001501 T.D2_0001501.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.D2_0001501.P0.f0
row F624 IdFbody T.IdFbody.sf outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.IdFbody.P0.f0
row F625 IdFbody T.IdFbody.sc outcome-1 - -
row F626 DeclAppPrefix T.DeclAppPrefix.saf outcome-1 T.DeclAppPrefix.DA.Sub.InF.y indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.DeclAppPrefix.P0.f0
row F627 DeclAppPrefix T.DeclAppPrefix.sac outcome-1 T.DeclAppPrefix.DA.Sub.InC.y -
row F628 DeclAppPrefix T.DeclAppPrefix.sbf outcome-1 T.DeclAppPrefix.DB.Sub.InF.y indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.DeclAppPrefix.P0.f0
row F629 DeclAppPrefix T.DeclAppPrefix.sbc outcome-1 T.DeclAppPrefix.DB.Sub.InC.y -
row F630 D0_0001441 T.D0_0001441.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.D0_0001441.P0.f0
row F631 D1_0003841 T.D1_0003841.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.D1_0003841.P0.f0
row F632 D2_0001441 T.D2_0001441.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.D2_0001441.P0.f0
row F633 D3_0003857 T.D3_0003857.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.D3_0003857.P0.f0
row F634 D1_0002241 T.D1_0002241.s outcome-1 - indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.D1_0002241.P0.f0
row F635 DeclAppPrefix T.DeclAppPrefix.sxs outcome-1 T.DeclAppPrefix.XS.Z.y -
row F636 DeclAppPrefix T.DeclAppPrefix.sxbs outcome-1 T.DeclAppPrefix.XBS.Z.y -
row F637 DeclAppPrefix T.DeclAppPrefix.sx outcome-1 T.DeclAppPrefix.DA.Sub.InF.Z.y -
row F638 DeclAppPrefix T.DeclAppPrefix.sxb outcome-1 T.DeclAppPrefix.DB.Sub.InF.Z.y -
row F639 DeclAppImpl T.DeclAppImpl.s outcome-1 - -
row F640 DeclAppImpl T.DeclAppImpl.su outcome-1 - -
row F641 DeclAppImpl T.DeclAppImpl.s2 outcome-1 - -
row F642 DeclAppImpl T.DeclAppImpl.s0 outcome-1 - -
row F643 DeclAppImpl T.DeclAppImpl.su0 outcome-1 - -
row F644 DeclAppPrefix T.DeclAppPrefix.sc outcome-1 T.DeclAppPrefix.C.y,T.DeclAppPrefix.DA.Sub.InF.Z.y -
row F645 DupLabel T.DupLabel.sb outcome-2 - unsafe-fixpoint:T.DupLabel.R1.A.N.loop,unsafe-fixpoint:T.DupLabel.R1.B.N.loop
row F646 DupLabel T.DupLabel.sb2 outcome-2 - unsafe-fixpoint:T.DupLabel.R2.A.N.loop,unsafe-fixpoint:T.DupLabel.R2.B.N.loop
row F647 DeclImplApp T.DeclImplApp.s2_closed outcome-1 - -
row F648 DeclImplApp T.DeclImplApp.s2_ax outcome-1 T.DeclImplApp.ax -
row F649 DeclImplApp T.DeclImplApp.s_closed outcome-1 - -
row F650 DeclImplApp T.DeclImplApp.s_ax outcome-1 T.DeclImplApp.ax -
row F651 DeclImplApp T.DeclImplApp.s2u_closed outcome-1 - -
row F652 DeclImplApp T.DeclImplApp.s2u_ax outcome-1 T.DeclImplApp.ax -
row F653 DeclImplApp T.DeclImplApp.su_closed outcome-1 - -
row F654 DeclImplApp T.DeclImplApp.su_ax outcome-1 T.DeclImplApp.ax -
row F655 CopyType T.CopyType.s9 copy-field T.CopyType.W.R.helper,T.CopyType.W.R.q -
row F656 CopyType T.CopyType.s9r copy-field T.CopyType.W.R.r,T.CopyType.gax -
row F657 CopyType T.CopyType.s9d copy-field T.CopyType.R2.helper,T.CopyType.R2.q -
row F658 CopyType T.CopyType.s9dr copy-field T.CopyType.R2.r,T.CopyType.gax -
row F659 CopyParam T.CopyParam.st copy-field T.CopyParam.W.R.t,T.CopyParam.Z.p -
row F660 CopyParam T.CopyParam.sp copy-field T.CopyParam.W.R.plain -
row F661 CopyParam T.CopyParam.sdt copy-field T.CopyParam.R2.t,T.CopyParam.Z.p -
row F662 CopyParam T.CopyParam.sdp copy-field T.CopyParam.R2.plain -
row F663 AscFun T.AscFun.sadd not-copy-body - indices-not-mattering:Corelib.Init.Logic.eq
row F664 AscFun T.AscFun.sfind not-copy-body - -
row F665 AscFun T.AscFun.sT not-copy-body - -
row F666 AscFun T.AscFun.szero not-copy-body - indices-not-mattering:Corelib.Init.Logic.eq
row F667 AscFun T.AscFun.thm not-copy-body - -
row F668 AscFun T.AscFun.thma not-copy-body T.AscFun.Sa.a -
row F669 AscFun T.AscFun.fcopy copy T.AscFun.Rgfi.a,T.AscFun.Rgfi.q -
row F670 AscText T.AscText.fg no-body T.AscText.Rg.q -
row F671 AscText T.AscText.fg2 no-body T.AscText.Rg2.q -
row F672 BelowCopy T.BelowCopy.fh no-body T.BelowCopy.Rh.c -
row F673 BelowCopy T.BelowCopy.fhb no-body T.BelowCopy.Rhb.c -
row F674 BelowCopy T.BelowCopy.fk no-body T.BelowCopy.Rk.c -
row F675 SealText T.SealText.f no-body T.SealText.R.q -
row F676 SealText T.SealText.fb no-body T.SealText.Rb.q -
row F677 SealText T.SealText.fc no-body T.SealText.Rc.q -
row F678 SealText T.SealText.f2 no-body T.SealText.Rg.q -
row F679 CopyBelow T.CopyBelow.f copy T.CopyBelow.R2.q -
row F680 CopyBelow T.CopyBelow.fa copy T.CopyBelow.R2a.q -
row F681 CopyBelow T.CopyBelow.fi copy T.CopyBelow.R2i.q -
row F682 SealOut T.SealOut.q outcome-1 T.SealOut.Outer.D.Sub.In.y -
row F683 SealOutD T.SealOutD.q outcome-1 T.SealOutD.Outer.Mid.D.Sub.In.y -
row F684 SealOutF T.SealOutF.q outcome-1 T.SealOutF.Outer.D.Sub.In.y -
row F685 SealOutR T.SealOutR.q outcome-1 T.SealOutR.Outer.D.Sub.In.y,T.SealOutR.P0.In.y -
row F686 CopyHid T.CopyHid.f copy T.CopyHid.RK.c,T.CopyHid.RK.qa -
row F687 CopyHid0 T.CopyHid0.f copy T.CopyHid0.RK.c -
row F688 CopyHid T.CopyHid.g copy T.CopyHid.R.d -
row F689 CopyHid0 T.CopyHid0.g copy T.CopyHid0.R.d -
row F690 DeclMan T.DeclMan.f outcome-1 T.DeclMan.P.K.c,T.DeclMan.ax -
row F691 DeclMan T.DeclMan.fi outcome-1 T.DeclMan.P.K.c,T.DeclMan.ax -
row F692 DeclMan T.DeclMan.fm outcome-1 T.DeclMan.Pm.M.K.c,T.DeclMan.ax -
row F693 DeclMan T.DeclMan.fa outcome-1 T.DeclMan.Pa.K.c,T.DeclMan.Ya.c -
row F694 DeclMan T.DeclMan.fd outcome-1 T.DeclMan.Pd.K.c,T.DeclMan.ax -
row F695 DeclMan T.DeclMan.fy outcome-1 T.DeclMan.Py.K.c -
row F696 DeclMan T.DeclMan.fz outcome-1 T.DeclMan.Pz.K.c -
row F697 DeclMan T.DeclMan.g outcome-1 T.DeclMan.D.K.c,T.DeclMan.ax -
row F698 DeclMan T.DeclMan.ge outcome-1 T.DeclMan.D.K.c,T.DeclMan.ax -
row F699 DeclMan T.DeclMan.gd outcome-1 T.DeclMan.ax -
row F700 DeclMan T.DeclMan.ff copy T.DeclMan.Rf.c,T.DeclMan.a -
row F701 DeclMan T.DeclMan.fu copy T.DeclMan.Ru.c,T.DeclMan.a -
row F702 DeclMan T.DeclMan.fz2 copy T.DeclMan.Rz.c -
row F703 DeclMan T.DeclMan.f15 outcome-1 T.DeclMan.PM.M.K.c,T.DeclMan.ax -
row F704 DeclMan T.DeclMan.f15i outcome-1 T.DeclMan.PM.M.K.c,T.DeclMan.ax -
row F705 DeclMan T.DeclMan.f15u outcome-1 T.DeclMan.ax -
row F706 DeclMan T.DeclMan.fo outcome-1 T.DeclMan.Po.K.l,T.DeclMan.ax -
row F707 ManApp T.ManApp.F1.s copy T.ManApp.F1.App.x,T.ManApp.F1.ax -
row F708 ManApp T.ManApp.F2.s not-copy-body T.ManApp.F2.ax -
row F709 ManApp T.ManApp.F3a.s copy T.ManApp.F3a.R.Sub.c,T.ManApp.F3a.ax -
row F710 ManApp T.ManApp.F3b.s copy T.ManApp.F3b.R.Sub.c,T.ManApp.F3b.ax -
row F711 ManApp T.ManApp.F3c.s copy T.ManApp.F3c.Outer.D.Sub.c,T.ManApp.F3c.ax -
row F712 ManApp T.ManApp.F3i.s outcome-1 T.ManApp.F3i.ax -
row F713 ManApp T.ManApp.F2m.s outcome-1 T.ManApp.F2m.ax -
row F714 ManApp T.ManApp.F2d.s copy T.ManApp.F2d.DM.Sub.N.x,T.ManApp.F2d.ax -
row F715 ManApp T.ManApp.R2F2.s copy T.ManApp.R2F2.S.c,T.ManApp.R2F2.ax -
row F716 ManApp T.ManApp.R2F4.s outcome-1 T.ManApp.R2F4.D.Sub.c,T.ManApp.R2F4.ax -
row F717 ManApp T.ManApp.R3F1.s copy T.ManApp.R3F1.S.c,T.ManApp.R3F1.ax -
row F718 ManApp T.ManApp.R3F1b.s copy T.ManApp.R3F1b.S.c,T.ManApp.R3F1b.ax -
row F719 ManApp T.ManApp.R3F2.s copy T.ManApp.R3F2.R.Sub.N.c,T.ManApp.R3F2.ax -
row F720 ManApp T.ManApp.R3F2b.s copy T.ManApp.R3F2b.R.Sub.N.c,T.ManApp.R3F2b.ax -
row F721 ManApp T.ManApp.R3F3.s copy T.ManApp.R3F3.S.c,T.ManApp.R3F3.a -
row F722 ManApp T.ManApp.R4F1.s copy T.ManApp.R4F1.R.Sub.N.M.c,T.ManApp.R4F1.W.M.ax -
row F723 ManApp T.ManApp.R4F1b.s copy T.ManApp.R4F1b.R.Sub.N.N2.c,T.ManApp.R4F1b.W.ax -
row F724 ManApp T.ManApp.R4F2.s copy T.ManApp.R4F2.Q.c,T.ManApp.R4F2.a -
row F725 ManApp T.ManApp.R4F3a.s outcome-1 T.ManApp.R4F3a.a -
row F726 ManApp T.ManApp.R4F3b.s outcome-1 - -
row F727 ManApp T.ManApp.R4F6.s outcome-1 T.ManApp.R4F6.R.Sub.N.c,T.ManApp.R4F6.ax -
row F728 ManApp T.ManApp.R4F5.s outcome-1 T.ManApp.R4F5.P0.ax,T.ManApp.R4F5.R.Sub.c -
row F729 AxisMan T.AxisMan.Iu.s copy T.AxisMan.Iu.S.c,T.AxisMan.Iu.ax -
row F730 AxisMan T.AxisMan.It.s copy T.AxisMan.It.S.c,T.AxisMan.It.ax -
row F731 AxisMan T.AxisMan.Ia.s copy T.AxisMan.Ia.R.Sub.c,T.AxisMan.Ia.ax -
row F732 AxisMan T.AxisMan.Iy.s outcome-1 T.AxisMan.Iy.D.Sub.c,T.AxisMan.Iy.ax -
row F733 AxisMan T.AxisMan.Iyc.s outcome-1 T.AxisMan.Iyc.D.Sub.c -
row F734 AxisMan T.AxisMan.R3d.s copy T.AxisMan.R3d.S.c,T.AxisMan.R3d.a -
row F735 AxisMan T.AxisMan.B1m.s outcome-1 T.AxisMan.B1m.D.Sub.c,T.AxisMan.B1m.ax -
row F736 AxisMan T.AxisMan.B2m.s outcome-1 T.AxisMan.B2m.R.D.Sub.c,T.AxisMan.B2m.ax -
row F737 AxisMan T.AxisMan.R3m.s outcome-1 T.AxisMan.R3m.O.D.Sub.N.c,T.AxisMan.R3m.ax -
row F738 AxisMan T.AxisMan.R2m.s outcome-1 T.AxisMan.R2m.D2.K.N.c,T.AxisMan.R2m.ax -
row F739 AxisMan T.AxisMan.RNm.s not-copy-body T.AxisMan.RNm.ax -
row F740 AxisMan T.AxisMan.R1m.s outcome-1 T.AxisMan.R1m.R.Sub.N.c,T.AxisMan.R1m.ax -
row F741 AxisMan T.AxisMan.Rk.s outcome-1 T.AxisMan.Rk.D.Sub.c,T.AxisMan.Rk.ax -
row F742 AxisMan T.AxisMan.RNd2.s outcome-1 T.AxisMan.RNd2.ax -
row F743 AxisMan T.AxisMan.IdP.s outcome-1 T.AxisMan.IdP.O.D.Sub.N.c,T.AxisMan.IdP.ax -
row F744 AxisMan T.AxisMan.IdN.s outcome-1 T.AxisMan.IdN.D.Sub.N.c,T.AxisMan.IdN.ax -
row F745 AxisMan T.AxisMan.IdAl.s outcome-1 T.AxisMan.IdAl.D.Sub.c,T.AxisMan.IdAl.ax,T.AxisMan.IdAl.ax2 -
row F746 AxisMan T.AxisMan.Ro.s not-copy-body T.AxisMan.Ro.ax -
row F747 AxisMan T.AxisMan.LI.s outcome-1 T.AxisMan.LI.D.K.c,T.AxisMan.LI.ax,T.AxisMan.LI.ax2 -
row F748 AxisMan T.AxisMan.IdTwice.s outcome-1 T.AxisMan.IdTwice.D.Sub.c,T.AxisMan.IdTwice.ax2 -
row F749 CopyLink T.CopyLink.ka copy T.CopyLink.R.K.c,T.CopyLink.qax -
row F750 CopyLink T.CopyLink.kt copy T.CopyLink.R.Kt.c,T.CopyLink.qax -
row F751 CopyLink T.CopyLink.kg copy T.CopyLink.R.KG.L.d,T.CopyLink.gax -
row F752 CopyLink T.CopyLink.kw copy T.CopyLink.W.R3.KG.L.d,T.CopyLink.gax -
row F753 DeclId T.DeclId.s outcome-1 T.DeclId.D.K.c,T.DeclId.yax -
row F754 DeclId T.DeclId.sd outcome-1 T.DeclId.yax -
row F755 A10 T.A10.Typed.s outcome-1 T.A10.Typed.D.Sub.c,T.A10.Typed.D2.K.c,T.A10.Typed.ax2 -
row F756 A10 T.A10.Untyped.s outcome-1 T.A10.Untyped.D.Sub.c,T.A10.Untyped.ax2 -
row F757 PRcBr T.PRcBr.s outcome-1 T.PRcBr.D.E.c,T.PRcBr.ax3 -
row F758 PRcBr T.PRcBr.t outcome-1 T.PRcBr.ax3 -
row F759 FlagChain T.FlagChain.s1 outcome-1 T.FlagChain.ax -
row F760 FlagChain T.FlagChain.s2 outcome-1 T.FlagChain.ax -
row F761 FlagChain T.FlagChain.s3 outcome-1 T.FlagChain.ax -
row F762 FlagChain T.FlagChain.s4 outcome-1 T.FlagChain.ax -
row F801 GapW T.GapW.RA.s outcome-1 T.GapW.RA.ax -
row F802 GapW T.GapW.RA.s2 outcome-1 T.GapW.RA.ax -
row F803 GapW T.GapW.RA.s0 outcome-2 T.GapW.RA.ax -
row F804 GapW T.GapW.RC.f copy T.GapW.RC.Q.qc,T.GapW.RC.R.K.qc -
row F805 GapW T.GapW.RF.s outcome-1 T.GapW.RF.D.M.K.c,T.GapW.RF.ax -
row F806 GapW T.GapW.RF.s1 outcome-1 T.GapW.RF.D1.M.K.c,T.GapW.RF.ax -
row F807 GapW T.GapW.RH.s outcome-1 T.GapW.RH.D.Sub.c,T.GapW.RH.D2.K.c,T.GapW.RH.ax -
row F808 GapW T.GapW.RH.sa outcome-1 T.GapW.RH.D2.K.c,T.GapW.RH.Da.Sub.c,T.GapW.RH.ax -
row F809 GapW T.GapW.RB.s outcome-1 T.GapW.RB.D.E.c -
row F810 GapW T.GapW.RB0.s outcome-1 T.GapW.RB0.D.E.c -
row F811 TextRoute T.TextRoute.P2a.s outcome-1 T.TextRoute.P2a.X.ax -
row F812 TextRoute T.TextRoute.P2a.sz outcome-1 - -
row F813 TextRoute T.TextRoute.P2b.s outcome-1 T.TextRoute.P2b.Ou.Sub.oa -
row F814 TextRoute T.TextRoute.P2b.sz outcome-1 - -
row F815 TextRoute T.TextRoute.P2c.s outcome-1 T.TextRoute.P2c.Ou.Sub.oa -
row F816 TextRoute T.TextRoute.P2c.sz outcome-1 - -
row F817 TextRoute T.TextRoute.P2e.s outcome-1 T.TextRoute.P2e.Ou.Sub.oa -
row F818 TextRoute T.TextRoute.P2e.sz outcome-1 - -
row F819 TextRoute T.TextRoute.P3.s outcome-2 T.TextRoute.P3.M.R.a2 -
row F820 TextRoute T.TextRoute.P3.s0 outcome-2 - -
row F821 TextRoute T.TextRoute.P4.s outcome-2 T.TextRoute.P4.E2.a -
row F822 TextRoute T.TextRoute.P4.s2 outcome-2 T.TextRoute.P4.E2.a -
row F823 ManChain T.ManChain.s outcome-1 T.ManChain.D1.K.c,T.ManChain.D2.K.c,T.ManChain.D3.K.c,T.ManChain.ax -
row F824 ManChain T.ManChain.sd outcome-1 T.ManChain.ax -
row U3 Rep T.Rep.f15 not-algebraic T.Rep.M15.a -
row U4 Al T.Al.u4 outcome-1 T.Al.A.Sub.ax unsafe-fixpoint:T.Al.C.Sub.loop
row U5 Al T.Al.u5 outcome-1 - -
row U6 Al T.Al.u6 outcome-1 T.Al.DM.Sub.x -
row U7 Al T.Al.u7 outcome-1 - unsafe-fixpoint:T.Al.A2.Sub.f
row U8 Al T.Al.u8 outcome-1 T.Al.DM.Sub.x -
row U9 Al T.Al.u9 outcome-1 - -
row S1 S1 T.Stops.s1 stop T.Stops.Self.p -
row S2 S2 T.Stops.s2 stop T.Stops.Ping.p -
row S3 S3 T.Stops.s3 stop T.Stops.Up.C.p -
row S4 S4 T.Stops.s4 stop T.Stops.NotF.p -
row S5 S5 T.Stops.s5 stop T.Stops.RW.ax -
row S6 S6 T.Stops.s6 stop T.Stops.RE.ax -
row S7 S7 T.Stops.s7 stop T.Stops.RC.ax -
row S8 S8 T.Stops.s8 stop T.Stops.RG.q -
row S9 S9 T.Loop.s9 stop T.Loop.R.Grow.q -
row S10 S10 T.Cyc.s10 stop T.Cyc.R.p -
row S11 S11 T.Cyc.s11 stop T.Cyc.Ping.p -
row S12 S12 T.Stops.s6 stop T.Stops.RE.ax -
row S13 S13 T.Cyc.s13 stop T.Cyc.Rd.p -
row S14 S14 T.Forged.s stop T.Forged.R.q -
row S15 Two sq stop - -
row S16 Two sp,sq stop - -
row S17 Two sq,sp stop - -
row S18 Two sq,sq stop - -
row S19 Two sp stop - -
row S20 Three sq stop - -
row S21 Three sp,sq stop - -
row S22 Three sa stop - -
row S23 Three sp,sa stop - -
row S24 Three so stop - -
row S25 Three sp,so stop - -
row S26 Three sq,so stop - -
row S27 Held sw stop - -
row S28 Held sp,sw stop - -
row S29 Held sw,sp stop - -
row S30 Held sw,sw stop - -
row S31 Held sp,sw,sw stop - -
row S32 Held sp,sq,sw stop - -
row S33 Held sq,sw stop - -
row S34 Held sp stop - -
row S35 Follow sc stop T.Follow.Tm.Sub.c -
row S36 Follow sp,sc stop -;T.Follow.Tm.Sub.c -
row S37 Follow sc,sp stop T.Follow.Tm.Sub.c;- -
row S38 Follow sc,sc stop T.Follow.Tm.Sub.c -
row S39 Follow sp,sc,sc stop -;T.Follow.Tm.Sub.c;T.Follow.Tm.Sub.c -
row S40 Follow sx,sc stop -;T.Follow.Tm.Sub.c -
row S41 Follow sp stop - -
row S42 Follow sx stop - -
row S43 S43 T.Stops.s43 stop T.Stops.Up.C.p,T.Stops.W.C.p -
row S44 Growth s_flag stop - unsafe-fixpoint:T.Growth.B.A.loop
row S45 Growth s_ax stop T.Growth.B.A.ax -
row S46 Growth s_flag,s_ax stop -;T.Growth.B.A.ax unsafe-fixpoint:T.Growth.B.A.loop;-
row S47 Growth s_ax,s_flag stop T.Growth.B.A.ax;- -;unsafe-fixpoint:T.Growth.B.A.loop
row S48 Typed s_flag stop T.Typed.R.B.A.loop unsafe-fixpoint:T.Typed.R.B.A.loop
row S49 Typed s_ax stop T.Typed.R.B.A.ax -
row S50 Typed s_flag,s_ax stop T.Typed.R.B.A.loop;T.Typed.R.B.A.ax unsafe-fixpoint:T.Typed.R.B.A.loop;-
row S51 Typed s_ax,s_flag stop T.Typed.R.B.A.ax;T.Typed.R.B.A.loop -;unsafe-fixpoint:T.Typed.R.B.A.loop
row S52 Resolve s_flag stop T.Resolve.R.B.A.loop unsafe-fixpoint:T.Resolve.R.B.A.loop
row S53 Resolve s_ax stop T.Resolve.R.B.A.ax -
row S54 Resolve s_flag,s_ax stop T.Resolve.R.B.A.loop;T.Resolve.R.B.A.ax unsafe-fixpoint:T.Resolve.R.B.A.loop;-
row S55 Resolve s_ax,s_flag stop T.Resolve.R.B.A.ax;T.Resolve.R.B.A.loop -;unsafe-fixpoint:T.Resolve.R.B.A.loop
row S56 Outer s stop - -
row S57 Back s_ax stop T.Back.B.R.A.ax,T.Back.Placeholder.ax -
row S58 Back s_y stop T.Back.Placeholder.ax,T.Back.Y.ax -
row S59 Back s_flag stop - unsafe-fixpoint:T.Back.B.R.A.loop
row S60 Back s_ax,s_y,s_flag stop T.Back.B.R.A.ax,T.Back.Placeholder.ax;T.Back.Placeholder.ax,T.Back.Y.ax;- -;-;unsafe-fixpoint:T.Back.B.R.A.loop
row S61 Back s_flag,s_y,s_ax stop -;T.Back.Placeholder.ax,T.Back.Y.ax;T.Back.B.R.A.ax,T.Back.Placeholder.ax unsafe-fixpoint:T.Back.B.R.A.loop;-;-
row S62 S62 T.SealStop.s62 stop T.SealStop.Na.Sub.c -
row S63 Chain s,c no-refusal - -
row Q1 Growth s_ax,s_ax stop T.Growth.B.A.ax;T.Growth.B.A.ax -;-
row W2 W2 s_ax,s_x,s_z stop T.W2.B.A.ax;T.W2.X.ax;T.W2.Z.ax -;-;-
row W2b W2 s_z,s_x,s_ax stop T.W2.Z.ax;T.W2.X.ax;T.W2.B.A.ax -;-;-
row V3 S14 T.Forged.s stop T.Forged.R.q -
row V7 C7 s,t stop T.C7.R.q;- -;-
row V8 ChainStop s_ping,s_chain,s_honest stop T.ChainStop.Ping.p;T.ChainStop.W1.p,T.ChainStop.W2.p;- -;-;-
row V19 MemoLeCycle read_at,read_ba memo-guards T.MemoLeCycle.ax;- -;-
row V20 MemoSeen read_at,read_ba memo-guards -;T.MemoSeen.B.K.K.Y.c,T.MemoSeen.ax -;-
row V21 MemoTaintLe read_at,read_ba memo-guards - -
row V22 MemoTaintTi read_at,read_ba memo-guards - -
row V23 NoneStack read_at,read_ba memo-guards -;- -;-
row V24 SealFb f type-only T.SealFb.R.q -
row V25 SealFb fh type-only T.SealFb.Rh.c -
row V26 SealFb fk type-only T.SealFb.Rk.c -
row V27 SealFb fp type-only T.SealFb.Rp.c -
row V28 SealStopIn s stop T.SealStopIn.Na.Sub.Inner.c -
row V29 SealFbO f type-only T.SealFbO.R.q -
row V30 SealFbO fh type-only T.SealFbO.Rh.c -
row V31 SealFbO fk type-only T.SealFbO.Rk.c -
row V32 SealFbO fp type-only T.SealFbO.Rp.c -
row V33 SealStopId s stop T.SealStopId.Na.Sub.c -
row V34 SealStopId si stop T.SealStopId.Na.Sub2.Inner.c -
row V35 SealStopId s2 stop T.SealStopId.Na.Sub.c,T.SealStopId.X.c -
row V36 SealStopId si2 stop T.SealStopId.Na.Sub2.Inner.c,T.SealStopId.X.c -
row V37 MemoCycT read_at,read_ba,read_d,read_e memo-guards T.MemoCycT.D1.P.c;-;T.MemoCycT.D1.P.c;- -;-;-;-
row V38 MemoCycU read_at,read_ba,read_d,read_e memo-guards -;T.MemoCycU.D2.Q.c;-;T.MemoCycU.D2.Q.c -;-;-;-
row V39 MemoCycT read_at,read_ba memo-guards - -
row V40 MemoCycU read_at,read_ba memo-guards - -
row V41 IdChain66 s outcome-1 T.IdChain66.Ou.Sub.oa -
row V42 IdChain66 sz outcome-1 - -
row V9 ColdGate M.x,wrapped outcome-1 -;- indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ColdGate.M.f;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ColdGate.M.f
row V10 DeclSub s,s2 outcome-1 -;- indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.DeclSub.P0.f0;-
row V11 ClassProbe s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14 outcome-1 -;-;-;-;-;-;-;-;-;-;-;-;-;- indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0;indices-not-mattering:Corelib.Init.Logic.eq,unsafe-fixpoint:T.ClassProbe.P0.f0
row V12 Active P.x,C.x stop T.Active.P.x;T.Active.C.x -;-
row V13 ActiveSealed P.x,C.x outcome-1 -;- -;-
row V14 IdCycle R.x,z stop T.IdCycle.R.x;- -;-
row V15 FieldIndex v5,v6 outcome-1 T.FieldIndex.Box.Q0.ax;T.FieldIndex.Box.Q0.ax -;-
row V16 AltView s,t,u outcome-2 -;-;- unsafe-fixpoint:T.AltView.A.N.loop,unsafe-fixpoint:T.AltView.B.N.loop;unsafe-fixpoint:T.AltView.B.N.loop;unsafe-fixpoint:T.AltView.A.N.loop
row V43 CacheFlag h,g,k outcome-1 T.CacheFlag.P.D.K.c,T.CacheFlag.ax;T.CacheFlag.P.D2.K.c,T.CacheFlag.ax;T.CacheFlag.ax -;-;-
row V44 DupImpl s outcome-1 T.DupImpl.ax1 -
row V45 Lib - no-refusal - -
row V46 SealCyc s outcome-1 T.SealCyc.O.Sub.c -
row V47 G_cls_hb_so_in_str_d1m_xa T.G_cls_hb_so_in_str_d1m_xa.fl pa-canon - -
row V48 G_cls_hb_so_in_str_d1m_xa T.G_cls_hb_so_in_str_d1m_xa.fi pa-canon - -
row V49 G_cls_hb_so_ta_str_d2m_xa T.G_cls_hb_so_ta_str_d2m_xa.fl pa-canon - -
row V50 G_cls_hb_so_ta_str_d2m_xa T.G_cls_hb_so_ta_str_d2m_xa.fi pa-canon - -
row V51 G_cls_hb_sp_ua_appl_d2m_xa T.G_cls_hb_sp_ua_appl_d2m_xa.fl pa-canon - -
row V52 G_cls_hb_sd_ua_decl_d0_xa T.G_cls_hb_sd_ua_decl_d0_xa.fl pa-canon - -
row V53 G_cls_hb_sd_ua_decl_d0_xa T.G_cls_hb_sd_ua_decl_d0_xa.fi pa-canon - -
row V54 G_cls_hb_sd_ia_appl_d0_xa T.G_cls_hb_sd_ia_appl_d0_xa.fl pa-canon - -
row V55 G_cls_hb_sd_ia_appl_d0_xa T.G_cls_hb_sd_ia_appl_d0_xa.fi pa-canon - -
row V56 G_cls_hb_sd_ga_appl_d0_xa T.G_cls_hb_sd_ga_appl_d0_xa.fl pa-canon - -
row V57 G_cls_hb_sd_ga_appl_d0_xa T.G_cls_hb_sd_ga_appl_d0_xa.fi pa-canon - -
row V58 G_cls_hb_sn_ia_seal_d2m_xa T.G_cls_hb_sn_ia_seal_d2m_xa.fl pa-canon - -
row V59 G_cls_hb_sn_ia_seal_d2m_xa T.G_cls_hb_sn_ia_seal_d2m_xa.fi pa-canon - -
row V60 RefText s outcome-1 T.RefText.B.K.K.D.E.c -
row V17 CopyArity s,d copy-field T.CopyArity.W.R.helper,T.CopyArity.W.R.q;T.CopyArity.R2.helper,T.CopyArity.R2.q -;-
row V18 CopyArityParam s,d copy-field - -
row K1 Growth s_ok,s_ax,s_ax2,s_flag compare-stop - -
row K2 Back s_ok,s_ax,s_ax2,s_y,s_flag compare-stop - -
row K3 Outer s compare-walk - -
row K4 Follow sc compare-stop - -
row K5 Decl6 s2 compare-stop - -
row K6 Decl6w s2 compare-stop - -
row K7 Decl6wk s2 compare-stop - -
row K8 CacheSeen s,t compare-walk - -
row K8b CacheSeenA s,t compare-walk - -
row G1 G_d1a_ea T.G_d1a_ea.f pa-bar - -
row G2 G_d1b_op T.G_d1b_op.f pa-bar - -
row G3 G_d1n_aa2 T.G_d1n_aa2.f pa-bar - -
row G4 G_d2_oa T.G_d2_oa.f pa-bar - -
row G5 G_d3_ps T.G_d3_ps.f pa-bar - -
row G6 G_alias_nc T.G_alias_nc.f pa-bar - -
row G7 G_body_ob T.G_body_ob.f pa-bar - -
row G8 G_declared_cp T.G_declared_cp.f pa-bar - -
row G9 G_alias_op T.G_alias_op.f pa-bar - -
row G10 G_man_ft_appl_d2f T.G_man_ft_appl_d2f.f pa-bar - -
row G11 G_man_fu_appl_d1f T.G_man_fu_appl_d1f.f pa-bar - -
row G12 G_man_mt_man_d1f T.G_man_mt_man_d1f.f pa-bar - -
row G13 G_man_at_str_d2m T.G_man_at_str_d2m.f pa-bar - -
row G14 G_man_it_seal_d2f T.G_man_it_seal_d2f.f pa-bar - -
row G15 G_man_au_str_d2m T.G_man_au_str_d2m.f pa-bar - -
row G16 G_man_ft_seal_d1m T.G_man_ft_seal_d1m.f pa-bar - -
row G17 G_man_fu_man_d1m T.G_man_fu_man_d1m.f pa-bar - -
row G18 G_man_it_appl_d0 T.G_man_it_appl_d0.f pa-bar - -
row G19 G_man_it_appl_d2m_rn T.G_man_it_appl_d2m_rn.f pa-bar - -
row G20 G_man_it_man_d2f T.G_man_it_man_d2f.f pa-bar - -
row G21 G_man_iu_man_d1f T.G_man_iu_man_d1f.f pa-bar - -
row G22 G_man_mt_appl_d1m_rn_rs T.G_man_mt_appl_d1m_rn_rs.f pa-bar - -
row G23 G_man_mu_man_d1m_ctl T.G_man_mu_man_d1m_ctl.f pa-bar - -
row G24 G_man_it_man_d0_rn T.G_man_it_man_d0_rn.f pa-bar - -
row G25 G_man_fu_aappl_d2m T.G_man_fu_aappl_d2m.f pa-bar - -
row G26 G_man_it_iappl_d1m T.G_man_it_iappl_d1m.f pa-bar - -
row G27 G_man_fu_appl_d1f_rf T.G_man_fu_appl_d1f_rf.f pa-bar - -
row G28 G_man_iu_str_d2f_ro T.G_man_iu_str_d2f_ro.f pa-bar - -
row G29 G_man_at_str_d2f_ri T.G_man_at_str_d2f_ri.f pa-bar - -
row G30 G_man_wm_man_d1p T.G_man_wm_man_d1p.f pa-bar - -
row G31 G_man_it_appl_d1a_rn T.G_man_it_appl_d1a_rn.f pa-bar - -
row G32 G_man_ft_appl_d1s T.G_man_ft_appl_d1s.f pa-bar - -
row G33 G_man_it_appl_d1p_rn T.G_man_it_appl_d1p_rn.f pa-bar - -
row G34 G_man_ft_appl_dn_rn T.G_man_ft_appl_dn_rn.f pa-bar - -
row G35 G_man_mu_seal_d1p_rn T.G_man_mu_seal_d1p_rn.f pa-bar - -
row G36 G_man_it_ra_man_d1m_ax T.G_man_it_ra_man_d1m_ax.f pa-bar T.G_man_it_ra_man_d1m_ax.R.Sub.N.c -
row G37 G_man_it_ra_man_d1m_cl T.G_man_it_ra_man_d1m_cl.f pa-bar T.G_man_it_ra_man_d1m_cl.R.Sub.N.c -
row G38 G_man_it_ra_man_d1m_op T.G_man_it_ra_man_d1m_op.f pa-bar T.G_man_it_ra_man_d1m_op.R.Sub.N.c -
row G39 G_man_it_ra_man_d2m_ax T.G_man_it_ra_man_d2m_ax.f pa-bar T.G_man_it_ra_man_d2m_ax.R.Sub.N.M.c -
row G40 G_man_it_ra_man_d2m_cl T.G_man_it_ra_man_d2m_cl.f pa-bar T.G_man_it_ra_man_d2m_cl.R.Sub.N.M.c -
row G41 G_man_it_ra_man_d2m_op T.G_man_it_ra_man_d2m_op.f pa-bar T.G_man_it_ra_man_d2m_op.R.Sub.N.M.c -
row G42 G_mx_it_d_ra_man_d1p_ax T.G_mx_it_d_ra_man_d1p_ax.f pa-bar T.G_mx_it_d_ra_man_d1p_ax.R.Sub.N.c -
row G43 G_mx_it_d_rn_man_d1p_ax T.G_mx_it_d_rn_man_d1p_ax.f pa-bar T.G_mx_it_d_rn_man_d1p_ax.D.Sub.N.c -
row G44 G_mx_it_d_ra_man_d1s_ax T.G_mx_it_d_ra_man_d1s_ax.f pa-bar T.G_mx_it_d_ra_man_d1s_ax.R.Sub.N.c -
row G45 G_mx_it_d_ra_man_d1s_cl T.G_mx_it_d_ra_man_d1s_cl.f pa-bar T.G_mx_it_d_ra_man_d1s_cl.R.Sub.N.c -
row G46 G_mx_it_r_ro_man_d1m_ax T.G_mx_it_r_ro_man_d1m_ax.f pa-bar T.G_mx_it_r_ro_man_d1m_ax.O.D.Sub.N.c -
row G47 G_mx_it_r_ro_man_d1m_cl T.G_mx_it_r_ro_man_d1m_cl.f pa-bar T.G_mx_it_r_ro_man_d1m_cl.O.D.Sub.N.c -
row G48 G_mx_it_r_ro_man_d2m_ax T.G_mx_it_r_ro_man_d2m_ax.f pa-bar T.G_mx_it_r_ro_man_d2m_ax.O.D.Sub.N.M.c -
row G49 G_mx_it_r_ro_man_d2m_cl T.G_mx_it_r_ro_man_d2m_cl.f pa-bar T.G_mx_it_r_ro_man_d2m_cl.O.D.Sub.N.M.c -
row G50 G_mx_it_r_rf_man_d1m_ax T.G_mx_it_r_rf_man_d1m_ax.f pa-bar T.G_mx_it_r_rf_man_d1m_ax.R.D.Sub.N.c -
row G51 G_mx_it_r_rf_man_d1m_cl T.G_mx_it_r_rf_man_d1m_cl.f pa-bar T.G_mx_it_r_rf_man_d1m_cl.R.D.Sub.N.c -
row G52 G_mx_it_r_rf_man_d2m_ax T.G_mx_it_r_rf_man_d2m_ax.f pa-bar T.G_mx_it_r_rf_man_d2m_ax.R.D.Sub.N.M.c -
row G53 G_mx_it_r_rf_man_d2m_cl T.G_mx_it_r_rf_man_d2m_cl.f pa-bar T.G_mx_it_r_rf_man_d2m_cl.R.D.Sub.N.M.c -
row Y1 Deep12 c,sq,sd,c statement-tables - -
row Y2 Deep16 c,sq,sd,c statement-tables - -
row Y3 Deep20 c,sq,sd,c statement-tables - -
row Y4 Deep24 c,sq,sd,c statement-tables - -
row Y5 Deep24 - statement-tables - -
row Y6 Deep8 sq,sd,c statement-tables -;-;- -;-;-
row Y7 TableContext read_at,read_ba,both statement-tables - -
row Y8 TableDiagnostic s statement-tables - -
row Y9 TableReplay s statement-tables - -
row Y10 TableActive read_at,read_ba,both statement-tables - -
row Y11 TableHeld read_at,read_ba,both statement-tables - -
row Y12 TableReject read_at,read_ba,both statement-tables - -
row B1 B1 T.B1.b outcome-2 T.B1.R.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.hidden -
row B2 B2 T.B2.b outcome-2 T.B2.R.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.hidden -
row B3 B3 T.B3.b stop T.B3.R.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.N.q -
row B4 B4 T.B4.b outcome-2 T.B4.R.hidden -
row B5 B5 T.B5.b outcome-2 T.B5.R.hidden -
row B6 B6 T.B6.b stop T.B6.R.q -
row E1 Rep T.Rep.f3 outcome-2 T.Rep.FThOZ.q -
row E2 E2 T.Emp.e2 outcome-2 T.Emp.FThZ.q -
row E3 E3 T.Thm.thm compare-walk T.Unr.secret -
row X1 X1 T.X1.x outcome-2 - -
row L2 L2 T.Hid.h stop - unsafe-fixpoint:T.Hid.R.A.loop
row L3 L3 T.Ord.thmA stop - -
row V1 V1 - no-refusal - -
row Q2 Q2 T.Q2.h no-refusal - unsafe-fixpoint:T.Q2.E.D1.D2.D3.D4.D5.D6.D7.D8.D9.D10.D11.D12.D13.D14.D15.D16.D17.D18.D19.D20.D21.D22.D23.D24.D25.D26.D27.D28.D29.D30.D31.D32.D33.D34.D35.D36.D37.D38.D39.D40.R.A.loop
row Q3 Q3 T.Q3A.h no-refusal - unsafe-fixpoint:T.Q3A.E.D1.D2.D3.D4.D5.D6.D7.D8.D9.D10.D11.D12.D13.D14.D15.D16.D17.D18.D19.D20.D21.D22.D23.D24.D25.D26.D27.D28.D29.D30.D31.D32.D33.D34.D35.D36.D37.D38.D39.D40.R.A.loop
row W1 W1 T.W1.thmA no-refusal - -
row W5 W5 T.W5.s no-refusal T.W5.Q0.ax -
row W6 W6 T.W6.s no-refusal T.W6.R.Box.Q0.ax -
row W7 W7 T.W7.thm no-refusal - -
row W8 W8 T.W8.thm no-refusal - -
row H1 H1 - no-refusal - -
row H2 H2 - no-refusal - -
row H3 H3 - no-refusal - -
row H4 H4 - no-refusal - -
row H5 H5 - no-refusal - -
row H6 H6 - no-refusal - -
row H7 H7 - no-refusal - -
row D1 D1 - fresh-walk - -
row C1 functor-local thm1 compare-walk - -
row C2 functor-prechecked bad-c2 compare-walk - -
row C3 functor-local thm3 compare-stop - -
row C4 functor-prechecked thm compare-walk - -
row C5 functor-local bad-c5 compare-walk - -
row C6 functor-local bad-c6 compare-walk - -
row C7 functor-local thm7 compare-stop - -
row C8 functor-local bad-c8 compare-walk - -
row C9 functor-local bad-c9 compare-walk - -
row C9b functor-local bad-c9b compare-walk - -
row C9c functor-local bad-c9c compare-walk - -
row C10 functor-local thm10 compare-stop - -
row C11 functor-local thm11 compare-stop - -
row C12 functor-local thm12 compare-stop - -
row C13 functor-local bad-c13 compare-walk - -
row C14 functor-local thm14 compare-walk - -
row C15 functor-local thm15 compare-stop - -
row C16 functor-local thm16 compare-stop - -
row C17 functor-local thm17 compare-stop - -
row C18 functor-local thm18 compare-stop - -
row C19 functor-local thm19 compare-stop - -
row C20 functor-local thm20 compare-stop - -
row C21 functor-prechecked thm21 compare-stop - -
row C22 functor-local thm22 compare-stop - -
row C23 functor-local thm23 compare-walk - -
row C24 functor-prechecked bad-c24 compare-walk - -
row C25 functor-local thm25 compare-stop - -
row C26 functor-local bad-c26 compare-walk - -
row C27 functor-local thm27 compare-stop - -
row C28 functor-local thm28 compare-stop - -
row C29 functor-local bad-c29 compare-walk - -
row C30 functor-local thm30 compare-stop - -
row C30b functor-local bad-c30b compare-walk - -
row C31 B5 T.B5.b compare-stop T.B5.R.q -
row C32 B4 T.B4.b compare-stop T.B4.R.q -
row C33 functor-chain thm33 compare-stop - -
row C34 functor-prechecked thm34 compare-stop - -
row C35 C35 T.C35.b compare-stop T.C35.Rq.q -
row C36 functor-prechecked thm36 compare-stop - -
row C37 C37 T.C37.b compare-stop T.C37.B0.hidden -
row C38 C38 T.C38.b compare-stop T.C38.B0.hidden -
row C39 C35 T.C35.b39 compare-stop T.C35.Rq39.q,T.C35.ax0 -
row C97 C97 T.C97.b compare-stop T.C97.Rq.q -
row C40 functor-bound thm40 compare-stop - -
row C41 functor-reimpl thm41 compare-stop - -
row C42 functor-bound bad-c42 compare-walk - -
row C43 functor-prechecked thm43 compare-stop - -
row C44 functor-prechecked bad-c44 compare-walk - -
row C45 functor-prechecked bad-c45 compare-stop - -
row C46 functor-prechecked bad-c46 compare-walk - -
row C47 functor-bz thm47 compare-walk - -
row C48 functor-public-stop bad-c48 compare-stop - -
row C49 functor-reentry-deep bad-c49 compare-stop - -
row C50 functor-enclosing-guard bad-c50 compare-walk - -
row C51 functor-enclosing-guard bad-c51 compare-walk - -
row C52 functor-enclosing-guard bad-c52 compare-walk - -
row C53 functor-enclosing-guard bad-c53 compare-walk - -
row C54 functor-enclosing-guard bad-c54 compare-walk - -
row C55 functor-stop-public bad-c55 compare-stop - -
row C56 functor-stop-public bad-c56 compare-stop - -
row C57 functor-enclosing-guard bad-c57 compare-walk - -
row C58 functor-enclosing-guard bad-c58 compare-walk - -
row C59 functor-enclosing-guard bad-c59 compare-walk - -
row C61 functor-enclosing-guard bad-c61 compare-walk - -
row C62 functor-enclosing-guard bad-c62 compare-walk - -
row C63 functor-enclosing-guard bad-c63 compare-walk - -
row C64 functor-enclosing-guard bad-c64 compare-walk - -
row C65 functor-enclosing-guard bad-c65 compare-walk - -
row C66 functor-enclosing-guard bad-c66 compare-walk - -
row C67 functor-enclosing-guard bad-c67 compare-walk - -
row C68 functor-enclosing-guard bad-c68 compare-walk - -
row C69 functor-enclosing-guard bad-c69 compare-walk - -
row C70 functor-enclosing-guard bad-c70 compare-walk - -
row C71 functor-enclosing-guard bad-c71 compare-walk - -
row C72 functor-enclosing-guard bad-c72 compare-walk - -
row C73 functor-enclosing-guard bad-c73 compare-walk - -
row C74 functor-enclosing-guard bad-c74 compare-walk - -
row C75 functor-enclosing-guard bad-c75 compare-walk - -
row C76 functor-enclosing-guard bad-c76 compare-walk - -
row C77 functor-enclosing-guard bad-c77 compare-walk - -
row C78 functor-enclosing-guard bad-c78 compare-walk - -
row C79 functor-enclosing-guard bad-c79 compare-walk - -
row C80 functor-enclosing-guard bad-c80 compare-walk - -
row C81 functor-enclosing-guard bad-c81 compare-walk - -
row C82 functor-enclosing-guard bad-c82 compare-walk - -
row C83 functor-enclosing-guard bad-c83 compare-walk - -
row C84 functor-enclosing-guard bad-c84 compare-walk - -
row C85 functor-enclosing-guard bad-c85 compare-walk - -
row C86 functor-enclosing-guard bad-c86 compare-walk - -
row C87 functor-enclosing-guard bad-c87 compare-walk - -
row C88 functor-enclosing-guard bad-c88 compare-walk - -
row C89 functor-enclosing-guard bad-c89 compare-walk - -
row C90 functor-enclosing-guard bad-c90 compare-walk - -
row C91 functor-enclosing-guard bad-c91 compare-walk - -
row C92 functor-enclosing-guard bad-c92 compare-walk - -
row C93 functor-enclosing-guard bad-c93 compare-walk - -
row C94 functor-enclosing-guard bad-c94 compare-walk - -
row C95 functor-enclosing-guard bad-c95 compare-walk - -
row C96 functor-enclosing-guard bad-c96 compare-walk - -
row C60 functor-stop-scope thm compare-stop - -
row P59 functor-reentry bad-p59 compare-stop - -
row P59b functor-reentry-top bad-p59b compare-stop - -
row G54 G_cls_ty_ft_rp_decl_d3f_ap T.G_cls_ty_ft_rp_decl_d3f_ap.f pa-canon - -
row G55 G_cls_ty_it_rl_declu_d3f_xa T.G_cls_ty_it_rl_declu_d3f_xa.fw pa-canon - -
row G56 G_cls_ty_mu_rf_man_d1k_ax T.G_cls_ty_mu_rf_man_d1k_ax.fw pa-canon - -
row G57 G_cls_ty_sb_rn_str_d3m_xa T.G_cls_ty_sb_rn_str_d3m_xa.f pa-canon - -
row G58 G_cls_hb_sd_ta_man_d1f_ap T.G_cls_hb_sd_ta_man_d1f_ap.fi pa-canon - -
row G59 G_cls_hb_sl_ia_decl_d0_ax T.G_cls_hb_sl_ia_decl_d0_ax.fw pa-canon - -
row G60 G_cls_hb_sn_in_str_d3f_xa T.G_cls_hb_sn_in_str_d3f_xa.fw pa-canon - -
row G61 G_cls_hb_so_in_str_d1m_xa T.G_cls_hb_so_in_str_d1m_xa.f pa-canon - -
row G62 G_cls_hb_sp_ga_seal_d2f_cl T.G_cls_hb_sp_ga_seal_d2f_cl.fw pa-canon - -
row G63 G_cls_hb_sp_ua_appl_d2m_xa T.G_cls_hb_sp_ua_appl_d2m_xa.fl pa-canon - -
row G64 G_cls_hb_sr_in_str_d2m_ax T.G_cls_hb_sr_in_str_d2m_ax.fl pa-canon - -
row G65 G_cyc_11 read_a,read_b,read_d,read_e,read_w,read_t class-orders - -
row G66 G_cyc_12 read_a,read_b,read_d,read_e,read_w,read_t class-orders - -
row G67 G_cyc_21 read_a,read_b,read_d,read_e,read_w,read_t class-orders - -
row G68 G_cyc_22 read_a,read_b,read_d,read_e,read_w,read_t class-orders - -
row G69 G_cls_hb_sp_ia_decl_d1f_ap T.G_cls_hb_sp_ia_decl_d1f_ap.f pa-canon - -
row G70 G_cls_ty_mt_ri_str_d1f_ax T.G_cls_ty_mt_ri_str_d1f_ax.f pa-canon - -
row G71 G_cls_ty_sb_ro_str_d1p_ax T.G_cls_ty_sb_ro_str_d1p_ax.f pa-canon - -
row G72 G_cls_ty_it_ri_str_d3f_ap T.G_cls_ty_it_ri_str_d3f_ap.f pa-canon - -
row G73 G_cls_hb_so_ia_man_d3f_cl T.G_cls_hb_so_ia_man_d3f_cl.f pa-canon - -
EOF
)

declare -A t_lib t_stmt t_path t_ax t_fl dup res
order=()
while read -r kw id l s p a f extra; do
  [ "$kw" = row ] || continue
  if [ -z "$f" ] || [ -n "$extra" ]; then dup[$id]="its table line does not have six fields"; continue; fi
  if [ -n "${t_lib[$id]+x}" ]; then dup[$id]="two table lines name it"; continue; fi
  t_lib[$id]=$l; t_stmt[$id]=$s; t_path[$id]=$p; t_ax[$id]=$a; t_fl[$id]=$f
  order+=("$id")
done <<< "$table"

# ------------------------------------------------------- helpers

w=$(mktemp -d)
trap 'if [ -n "${STATEMENT_REPORT_KEEP_OUT:-}" ]; then cp -r "$w/out" "$STATEMENT_REPORT_KEEP_OUT"; fi; rm -rf "$w"' EXIT
mkdir "$w/lib" "$w/req" "$w/out" "$w/pa" "$w/cfg"
lib=$w/lib
F=misc/statement_report_functor

# The libraries of the F rows and of U4 to U9, each compiled from $F/<name>.v,
# in this order: T.Use requires T.Lib, T.Hide requires T.Sib, and T.Mixed
# requires T.O3_0626147 and T.O3_0626247.
flibs='Rep Ext Nest2 Sp2 Ind W Al Lib Use Shapes Eid Cap Deep Sib Hide HidInd DeclFun Below DeclApp DeclMod X1_0000061 X1_0000121 X2_0000241 X2_0008993 PArgs PLocal PSelf PWrap PBody PMani S2_0017667 S4_23277468 AlSrc ArgInd HidDecl EnclFix S4_17535850 S4_29218047 M3_0027682 PAlFun EnclIn DeclLev PIn PAlOut POpq PInd PSelfD PAlU PHid2 Once DeclLevApp PFull EnclIn3 PFr PEnv PDL2 PDLm PTie4 PTie5 Fal FalArg FalInd AppIn AlArg SealIn Opq AlApp IdIn NestApp SubK TopZ OwnInd AlIn SealSub SealAl O2_0007299 O3_0649795 AppSeal AppBody SealBody AppSealW AlBody IdBody AppSealR SealFixBody SealW AlW AlSub IndK O3_0397546 Q2_0001199 Q2_0001200 IdSeal ScopeTwo GOut ImplSeal SubChain HidApp S3_0017700 M3_0019833 M2_0003761 M2_0003793 ArgSeal ArgAl ArgDecl ArgHid ArgSub M2_0000258 S4_2465020 S4_15741362 S4_15691184 ChnII PArgFix PArgAx POutFix POutAx PInWFix PInWAx PReadFix PReadAx PChainFix PChainAx PDeepFix PDeepAx PDeclFix PDeclAx PDeclSubFix PDeclSubAx RdAx RdFix RdAsm RdDecl RdOAx RdOFix RdOAsm RdODecl Z2 Z6 Z8 Z9 Z10 A2 A4 A6 X16 X17 X18 X19 X20 X32 A4Q Z2Q Z8Q Copy STsub P1 CopyForm OwnSub OwnView OwnViewAx OwnBind OwnBindAx OwnNest OwnNestAx OwnDecl NoApp MkHid TwoDecl TwoBody Manifest NestedId SigAl O3_0626147 O3_0235075 O3_0626247 Mixed ColdGate IdAlias IdGate DeclSub ClassProbe D3_0013301 D3_0013302 D3_0012824 D3_0012984 D3_0013144 D3_0013304 D3_0013464 D0_0001443 D0_0001444 D0_0001445 D0_0001446 D0_0001447 D0_0001448 D1_0003843 D1_0003844 D1_0003845 D1_0003846 D1_0003847 D1_0003848 D2_0001501 IdFbody DeclAppPrefix D0_0001441 D1_0003841 D2_0001441 D3_0003857 D1_0002241 DeclAppImpl FieldIndex DupLabel DeclImplApp AltView'
flibs="$flibs CopyType CopyParam AscFun AscText BelowCopy SealText CopyBelow"
flibs="$flibs SealOut SealOutD SealOutF SealOutR CopyHid CopyHid0 DeclMan ManApp AxisMan CopyLink DeclId A10 CacheFlag PRcBr"
flibs="$flibs FlagChain ManChain"
flibs="$flibs G_d1a_ea G_d1b_op G_d1n_aa2 G_d2_oa G_d3_ps G_alias_nc G_body_ob G_declared_cp G_alias_op"
flibs="$flibs G_cls_ty_ft_rp_decl_d3f_ap G_cls_ty_it_rl_declu_d3f_xa G_cls_ty_mu_rf_man_d1k_ax G_cls_ty_sb_rn_str_d3m_xa"
flibs="$flibs G_cls_hb_sd_ta_man_d1f_ap G_cls_hb_sl_ia_decl_d0_ax G_cls_hb_sn_in_str_d3f_xa G_cls_hb_so_in_str_d1m_xa"
flibs="$flibs G_cls_hb_sp_ga_seal_d2f_cl G_cls_hb_sp_ua_appl_d2m_xa G_cls_hb_sr_in_str_d2m_ax"
flibs="$flibs G_cls_hb_so_ta_str_d2m_xa G_cls_hb_sd_ua_decl_d0_xa G_cls_hb_sd_ia_appl_d0_xa G_cls_hb_sd_ga_appl_d0_xa"
flibs="$flibs G_cls_hb_sn_ia_seal_d2m_xa"
flibs="$flibs G_cls_hb_sp_ia_decl_d1f_ap G_cls_ty_mt_ri_str_d1f_ax G_cls_ty_sb_ro_str_d1p_ax G_cls_ty_it_ri_str_d3f_ap"
flibs="$flibs G_cls_hb_so_ia_man_d3f_cl"
flibs="$flibs G_man_ft_appl_d2f G_man_fu_appl_d1f G_man_mt_man_d1f G_man_at_str_d2m G_man_it_seal_d2f"
flibs="$flibs G_man_au_str_d2m G_man_ft_seal_d1m G_man_fu_man_d1m G_man_it_appl_d0 G_man_it_appl_d2m_rn"
flibs="$flibs G_man_it_man_d2f G_man_iu_man_d1f G_man_mt_appl_d1m_rn_rs G_man_mu_man_d1m_ctl G_man_it_man_d0_rn"
flibs="$flibs G_man_fu_aappl_d2m G_man_it_iappl_d1m G_man_fu_appl_d1f_rf G_man_iu_str_d2f_ro G_man_at_str_d2f_ri"
flibs="$flibs G_man_wm_man_d1p G_man_it_appl_d1a_rn G_man_ft_appl_d1s G_man_it_appl_d1p_rn G_man_ft_appl_dn_rn"
flibs="$flibs G_man_mu_seal_d1p_rn GapW TextRoute"
flibs="$flibs G_man_it_ra_man_d1m_ax G_man_it_ra_man_d1m_cl G_man_it_ra_man_d1m_op G_man_it_ra_man_d2m_ax"
flibs="$flibs G_man_it_ra_man_d2m_cl G_man_it_ra_man_d2m_op G_mx_it_d_ra_man_d1p_ax G_mx_it_d_rn_man_d1p_ax"
flibs="$flibs G_mx_it_d_ra_man_d1s_ax G_mx_it_d_ra_man_d1s_cl G_mx_it_r_ro_man_d1m_ax G_mx_it_r_ro_man_d1m_cl"
flibs="$flibs G_mx_it_r_ro_man_d2m_ax G_mx_it_r_ro_man_d2m_cl G_mx_it_r_rf_man_d1m_ax G_mx_it_r_rf_man_d1m_cl"
flibs="$flibs G_mx_it_r_rf_man_d2m_ax G_mx_it_r_rf_man_d2m_cl"

# shellcheck source=misc/rocqchk_summary_common.bash
. misc/rocqchk_summary_common.bash

pass_row() { res[$1]=; }
fail_row() { res[$1]=$2; }

# compared <id>: whether the row is also read with -compare: an F row but
# F32, which has no -compare form, and F645 and F646, whose library no
# -compare run reads (cflibs), or U4 to U9.
compared() { case $1 in F32|F645|F646) return 1 ;; F*|U[4-9]) return 0 ;; *) return 1 ;; esac; }

# The answer Print Assumptions must give, "<axioms>|<flags>" as a table line
# writes them, for each U row and for the F rows whose table it does not
# give: its own answer, the one coqc gave when this test was written (see the
# header). An F row with none needs the table's sets (pa_required).
declare -A pa_pin=([F37]='T.Al.CB.a|-' [F38]='T.Al.EB.a|-'
  [F44]='-|unsafe-fixpoint:T.Al.C44.g' [F45]='-|unsafe-fixpoint:T.Al.O45.C.g'
  [F46]='-|unsafe-fixpoint:T.Al.O46.RG.A.g' [F51]='T.Al.C51.ax|-' [F53]='-|-' [F59]='-|-'
  [F62]='T.Deep.C62.ax|-' [F63]='-|-' [F68]='T.Hide.Ca.Sub.ax|-'
  [F72]='-|unsafe-fixpoint:T.Hide.Cg.Sub.g' [F81]='T.Below.Ca.Sub3.Sub1.ax|-'
  [F82]='-|unsafe-fixpoint:T.Below.Cg.Sub3.Sub1.g' [F84]='T.Below.Cs.Sub3.Sub1.ax|-'
  [F85]='T.Below.Ce.Sub3.Hid.ax|-' [F107]='T.AlSrc.C5.ax|-' [F115]='-|-'
  [F116]='T.S4_17535850.M4.M0.Sub0.x0,T.S4_17535850.M4.Sub3.p1|-'
  [F117]='T.S4_29218047.M4.R1.p1|unsafe-fixpoint:T.S4_29218047.M3.M0.g0'
  [F118]='T.M3_0027682.M3.M1.ax0|-' [F121]='-|-' [F122]='-|-' [F123]='-|-'
  [F126]='-|-' [F127]='-|-' [F135]='-|-'
  [F136]='T.Once.Am.M0.Sub0.x0,T.Once.Am.Sub3.p1|-' [F139]='-|-'
  [F147]='T.PTie4.M4.R1.p1,T.PTie4.M4b.R1.p1|unsafe-fixpoint:T.PTie4.M3.M0.g0,unsafe-fixpoint:T.PTie4.M3b.M0.g0'
  [F148]='T.PTie5.M4a.R1.p1,T.PTie5.M4b.R1.p1,T.PTie5.M4c.R1.p1,T.PTie5.M4d.R1.p1,T.PTie5.M4e.R1.p1,T.PTie5.M4f.R1.p1|-'
  [F148b]='T.PTie5.M4c.R1.p1,T.PTie5.M4e.R1.p1|-' [F149]='-|-' [F150]='-|-'
  [F161]='-|-' [F162]='T.SealIn.ax|-' [F163]='-|-' [F164]='-|-' [F165]='-|-' [F166]='T.AlApp.ax|-'
  [F167]='T.IdIn.ax|-' [F169]='T.SubK.ax|-' [F171]='T.OwnInd.ax_sig|-'
  [F172]='T.AlIn.ax|-' [F173]='T.SealSub.ax|-' [F175]='-|-' [F176]='-|-'
  [F596]='-|-' [F597]='-|-' [F598]='-|-' [F599]='-|-'
  [F600]='-|-' [F601]='-|-' [F602]='-|-' [F603]='-|-'
  [F604]='-|-' [F611]='-|-' [F613]='-|-' [F615]='-|-' [F617]='-|-' [F619]='-|-' [F621]='-|-'
  [F623]='-|unsafe-fixpoint:T.D2_0001501.Q2.f0' [F624]='-|-'
  [F626]='-|-' [F628]='-|-' [F627]='-|-' [F629]='-|-' [F635]='-|-' [F636]='-|-'
  [F637]='-|-' [F638]='-|-' [F644]='-|-' [F120]='T.PAlFun.Rs.hax|-'
  [F630]='-|-' [F631]='-|-' [F632]='-|-' [F633]='-|-' [F634]='-|-'
  [F177]='-|-' [F178]='-|-' [F179]='-|-' [F180]='-|-' [F181]='-|-' [F182]='-|-' [F183]='-|-' [F184]='-|-'
  [F185]='-|-' [F186]='-|-' [F187]='-|-' [F188]='-|-' [F189]='-|-' [F190]='-|-' [F191]='-|-'
  [F192]='-|-' [F193]='-|-' [F194]='-|-' [F195]='-|-' [F197]='-|-' [F199]='-|-'
  [F208]='T.ArgSub.M2.M0.Sub.ax0|-' [F209]='T.M2_0000258.M2.M0.ax0|-'
  [F210]='T.S4_2465020.M4.M1.Sub0.x0,T.S4_2465020.M4.Sub4.p3|-'
  [F211]='T.S4_15741362.M4.M1.Sub0.x0,T.S4_15741362.M4.Sub3.R2.p2|-'
  [F212]='T.S4_15691184.M4.M1.Sub0.x0,T.S4_15691184.M4.Sub3.R2.p2|-'
  [F213]='T.ChnII.M4.M1b.Sub0.x0,T.ChnII.M4.Sub4.p3|-'
  [F214]='-|-' [F215]='-|-' [F216]='-|-' [F217]='-|-' [F218]='-|-' [F219]='-|-'
  [F220]='-|-' [F221]='-|-' [F222]='-|-' [F223]='-|-' [F224]='-|-' [F225]='-|-'
  [F226]='-|-' [F227]='-|-' [F228]='-|-' [F229]='-|-'
  [F230]='-|-' [F231]='-|-' [F232]='-|-' [F233]='-|-'
  [F234]='-|-' [F235]='-|-' [F236]='-|-' [F237]='-|-'
  [F238]='-|unsafe-fixpoint:T.Z2.O.RG.A.f' [F239]='-|unsafe-fixpoint:T.Z6.M.R.f'
  [F240]='-|unsafe-fixpoint:T.Z8.M2.M0.f' [F241]='-|unsafe-fixpoint:T.Z9.M3.M0.f'
  [F242]='-|unsafe-fixpoint:T.Z10.M2.M0.Sub.f'
  [F243]='-|unsafe-fixpoint:T.A2.Mp.f' [F244]='-|unsafe-fixpoint:T.A4.RG.A.f'
  [F245]='-|unsafe-fixpoint:T.A6.Mp.f'
  [F246]='T.X32.ax|-' [F247]='-|unsafe-fixpoint:T.A4Q.RG.A.f'
  [F248]='-|unsafe-fixpoint:T.Z2Q.O.RG.A.f' [F249]='-|unsafe-fixpoint:T.Z8Q.M2.M0.f'
  [F250]='T.X16.ax|-' [F252]='T.X17.ax|-' [F254]='T.X18.ax|-' [F256]='T.X19.ax|-' [F258]='T.X20.ax|-'
  [F260]='-|-' [F261]='T.Copy.Aii.a|-' [F262]='T.Copy.Aid.a|-' [F263]='-|-'
  [F264]='T.Copy.Baii.a|-' [F266]='-|-'
  [F269]='T.CopyForm.Rs.a|-' [F270]='T.CopyForm.Rn.Inner.a|-' [F271]='T.CopyForm.Rh.C.a|-'
  [F278]='-|-' [F279]='T.CopyForm.Rs.a|-' [F281]='-|-' [F282]='-|-' [F284]='-|-'
  [F285]='T.CopyForm.Rd.a|-' [F286]='T.CopyForm.Sgr.a|-' [F290]='T.CopyForm.Sgn.a|-'
  [F292]='T.CopyForm.Rw.a|-'
  [F296]='T.CopyForm.Rhps.a|-' [F298]='T.CopyForm.Ohh2.R.a|-' [F299]='T.CopyForm.Rhho.C.a|-'
  [F300]='T.CopyForm.Sgi.a|-' [F301]='T.CopyForm.Sgr2.a|-'
  [F304]='T.CopyForm.Ohd2.R.a|-' [F305]='T.CopyForm.Rhhd2.Hid.R.a|-' [F306]='T.CopyForm.Ohdf.R.a|-'
  [F309]='T.CopyForm.Rbod.a|-' [F310]='T.CopyForm.Sis.a|-' [F311]='T.CopyForm.Ohs.R.a|-'
  [F315]='T.CopyForm.Rgo2.a|-' [F317]='T.CopyForm.Sasp.a|-' [F318]='T.CopyForm.Srsp.a|-'
  [F320]='-|-' [F321]='T.CopyForm.Rna.a|-' [F322]='T.CopyForm.Rnn.a|-' [F323]='T.CopyForm.Raid.a|-'
  [F325]='-|-' [F326]='T.CopyForm.Sgx.a|-' [F327]='T.CopyForm.Rde.a|-'
  [F328]='T.CopyForm.Sin.a|-' [F329]='T.CopyForm.Sia.a|-' [F330]='T.CopyForm.Sin2.a|-'
  [F331]='T.CopyForm.Rda.a|-' [F332]='T.CopyForm.Rnb.a|-' [F334]='T.CopyForm.Rga.a|-'
  [F335]='T.CopyForm.Rgb5.a|-' [F336]='T.CopyForm.Ohn.R.a|-' [F337]='T.CopyForm.Rn3.a|-'
  [F338]='T.CopyForm.Swn.a|-' [F339]='-|-' [F340]='-|-' [F349]='T.CopyForm.Rfa.a|-'
  [F350]='T.CopyForm.Rfe.a|-' [F351]='T.CopyForm.Rfp.a|-' [F352]='T.CopyForm.Rfs.a|-'
  [F353]='T.CopyForm.Rfni.a|-' [F357]='-|-'
  [F358]='T.CopyForm.Rdn.a|-' [F359]='T.CopyForm.Rg0.a|-' [F360]='T.CopyForm.Sl.a|-'
  [F363]='-|-' [F364]='-|-' [F365]='-|-' [F366]='-|-' [F367]='-|-' [F368]='-|-'
  [F371]='-|-' [F372]='T.CopyForm.Rxwa.a|-' [F376]='T.Al.C51.ax|-'
  [F377]='-|-' [F378]='-|-' [F379]='T.OwnSub.R1a.a|-' [F380]='-|-' [F381]='-|-' [F382]='-|-'
  [F384]='-|-' [F385]='-|-' [F386]='-|-' [F387]='-|-' [F388]='-|-' [F389]='-|-' [F390]='-|-' [F391]='-|-'
  [F422]='-|-'
  [F529]='-|-' [F530]='-|-' [F531]='-|-' [F532]='-|-' [F534]='-|-' [F535]='-|-'
  [F536]='-|-' [F537]='-|-' [F539]='T.OwnNestAx.RGba1.C.a|-' [F540]='T.OwnNestAx.RGba2.C.a|-' [F541]='T.OwnNestAx.RGba3.C.a|-' [F542]='T.OwnNestAx.RGba4.C.a|-'
  [F544]='T.OwnNestAx.R4a1.KK.C.a|-' [F545]='T.OwnNestAx.R4a2.KK.C.a|-' [F546]='T.OwnNestAx.R4a3.KK.C.a|-' [F547]='T.OwnNestAx.R4a4.KK.C.a|-'
  [F549]='-|-' [F550]='-|-' [F552]='T.OwnDecl.Rda.a|-' [F553]='T.OwnDecl.Ria.a|-'
  [F570]='-|unsafe-fixpoint:T.TwoBody.R4.A.loop,unsafe-fixpoint:T.TwoBody.R4.B.loop'
  [F574]='-|unsafe-fixpoint:T.OwnDecl.Rdf.loop'
  [F575]='-|unsafe-fixpoint:T.OwnDecl.Rif.loop'
  [F579]='-|unsafe-fixpoint:T.NestedId.R3.A.N.loop,unsafe-fixpoint:T.NestedId.R3.B.N.loop,unsafe-fixpoint:T.NestedId.R3.C.N.loop'
  [F583]='-|unsafe-fixpoint:T.NestedId.R6.A.N.loop,unsafe-fixpoint:T.NestedId.R6.B.N.loop'
  [F584]='-|unsafe-fixpoint:T.NestedId.R7.A.N.loop,unsafe-fixpoint:T.NestedId.R7.B.N.loop'
  [F585]='-|unsafe-fixpoint:T.NestedId.R8.A.N.loop,unsafe-fixpoint:T.NestedId.R8.B.N.loop'
  [F587]='-|unsafe-fixpoint:T.SigAl.R1.A.N.loop,unsafe-fixpoint:T.SigAl.R1.B.N.loop,unsafe-fixpoint:T.SigAl.R1.Y.loop'
  [F588]='T.SigAl.R2.B.x,T.SigAl.R2.Y.x|unsafe-fixpoint:T.SigAl.R2.A.x,unsafe-fixpoint:T.SigAl.R2.B.x,unsafe-fixpoint:T.SigAl.R2.Y.x'
  [F591]='-|unsafe-fixpoint:T.SigAl.R4.A.N.loop,unsafe-fixpoint:T.SigAl.R4.B.N.loop,unsafe-fixpoint:T.SigAl.R4.Y.loop'
  [F593]='-|unsafe-fixpoint:T.SigAl.R5.A.N.loop,unsafe-fixpoint:T.SigAl.R5.B.N.loop,unsafe-fixpoint:T.SigAl.R5.Y.loop'
  [F594]='T.NestedId.R9.M.A.x,T.NestedId.R9.M.B.x|unsafe-fixpoint:T.NestedId.R9.M.A.x,unsafe-fixpoint:T.NestedId.R9.M.B.x'
  [F595]='T.NestedId.R10.A.x,T.NestedId.R10.B.x|unsafe-fixpoint:T.NestedId.R10.A.x,unsafe-fixpoint:T.NestedId.R10.B.x'
  [F394]='-|-' [F395]='-|-' [F396]='-|-' [F397]='-|-' [F399]='-|-' [F400]='-|-'
  [F401]='-|-' [F402]='-|-' [F404]='-|-' [F405]='-|-' [F406]='-|-' [F407]='-|-'
  [F409]='-|-' [F410]='-|-' [F411]='-|-' [F412]='-|-' [F414]='-|-' [F415]='-|-'
  [F416]='-|-' [F417]='-|-' [F419]='-|-' [F421]='-|-' [F423]='T.OwnViewAx.RHa1.R.a|-' [F424]='T.OwnViewAx.RHa2.R.a|-'
  [F425]='T.OwnViewAx.RHa3.R.a|-' [F426]='T.OwnViewAx.RHa4.R.a|-' [F427]='T.OwnViewAx.Rga1.C.a|-' [F428]='T.OwnViewAx.Rga2.C.a|-' [F429]='T.OwnViewAx.Rga3.C.a|-' [F430]='T.OwnViewAx.Rga4.C.a|-'
  [F431]='T.OwnViewAx.Nra1.R.a|-' [F432]='T.OwnViewAx.Nra2.R.a|-' [F433]='T.OwnViewAx.Nra3.R.a|-' [F434]='T.OwnViewAx.Nra4.R.a|-' [F435]='T.OwnViewAx.Nda1.R.a|-' [F436]='T.OwnViewAx.Nda2.R.a|-'
  [F437]='T.OwnViewAx.Nda3.R.a|-' [F438]='T.OwnViewAx.Nda4.R.a|-' [F439]='T.OwnViewAx.Npa.R.a|-' [F461]='-|-' [F462]='-|-' [F463]='-|-'
  [F464]='-|-' [F466]='-|-' [F467]='-|-' [F468]='-|-' [F469]='-|-' [F471]='-|-'
  [F472]='-|-' [F473]='-|-' [F474]='-|-' [F475]='-|-' [F476]='-|-' [F477]='-|-'
  [F478]='-|-' [F480]='-|-' [F481]='-|-' [F482]='-|-' [F483]='-|-' [F505]='T.OwnBindAx.Gia1.Rgi.C.a|-'
  [F506]='T.OwnBindAx.Gia2.Rgi.C.a|-' [F507]='T.OwnBindAx.Gia3.Rgi.C.a|-' [F508]='T.OwnBindAx.Gia4.Rgi.C.a|-' [F510]='T.OwnBindAx.RGsa1.C.a|-' [F511]='T.OwnBindAx.RGsa2.C.a|-' [F512]='T.OwnBindAx.RGsa3.C.a|-'
  [F513]='T.OwnBindAx.RGsa4.C.a|-' [F515]='T.OwnBindAx.ROa1.Na.R.a|-' [F516]='T.OwnBindAx.ROa2.Na.R.a|-' [F517]='T.OwnBindAx.ROa3.Na.R.a|-' [F518]='T.OwnBindAx.ROa4.Na.R.a|-' [F519]='T.OwnBindAx.ROa1.Na.R.a|-'
  [F520]='T.OwnBindAx.ROa2.Na.R.a|-' [F521]='T.OwnBindAx.ROa3.Na.R.a|-' [F522]='T.OwnBindAx.ROa4.Na.R.a|-' [F524]='T.OwnBindAx.ROa1.Na.R.a|-' [F525]='T.OwnBindAx.ROa2.Na.R.a|-' [F526]='T.OwnBindAx.ROa3.Na.R.a|-'
  [F527]='T.OwnBindAx.ROa4.Na.R.a|-'
  [F441]='-|-' [F442]='-|-' [F443]='-|-' [F444]='-|-' [F445]='-|-' [F446]='-|-'
  [F447]='-|-' [F448]='-|-' [F449]='-|-' [F450]='-|-' [F451]='-|-' [F452]='-|-'
  [F453]='-|-' [F454]='-|-' [F455]='-|-' [F456]='-|-' [F457]='-|-' [F458]='-|-'
  [F459]='-|-' [F460]='-|-' [F485]='T.OwnBindAx.RGaa1.C.a|-' [F486]='T.OwnBindAx.RGaa2.C.a|-' [F487]='T.OwnBindAx.RGaa3.C.a|-' [F488]='T.OwnBindAx.RGaa4.C.a|-'
  [F489]='T.OwnBindAx.RHba1.R.a|-' [F490]='T.OwnBindAx.RHba2.R.a|-' [F491]='T.OwnBindAx.RHba3.R.a|-' [F492]='T.OwnBindAx.RHba4.R.a|-' [F493]='T.OwnBindAx.RGya1.C.a|-' [F494]='T.OwnBindAx.RGya2.C.a|-'
  [F495]='T.OwnBindAx.RGya3.C.a|-' [F496]='T.OwnBindAx.RGya4.C.a|-' [F497]='T.OwnBindAx.RGna1.C.a|-' [F498]='T.OwnBindAx.RGna2.C.a|-' [F499]='T.OwnBindAx.RGna3.C.a|-' [F500]='T.OwnBindAx.RGna4.C.a|-'
  [F501]='T.OwnBindAx.RGja1.C.a|-' [F502]='T.OwnBindAx.RGja2.C.a|-' [F503]='T.OwnBindAx.RGja3.C.a|-' [F504]='T.OwnBindAx.RGja4.C.a|-'
  [F101]='-|-' [F102]='T.PMani.Ru.p|-' [F103]='T.PMani.Rs.p|-' [F104]='-|-'
  [F108]='-|-' [F109]='-|-' [F110]='-|-' [F130]='-|-' [F131]='-|-' [F132]='-|-'
  [F159]='-|-' [F201]='-|-'
  [F69]='T.Hide.Ci.Sub.ax|-' [F83]='T.Below.Ci.Sub3.Sub1.ax|-'
  [F128]='-|-' [F129]='-|-' [F134]='-|-'
  [F200]='T.S3_0017700.M3.M1.Sub0.x0,T.S3_0017700.M3.Sub3.p2|-'
  [F655]='-|-' [F656]='-|-' [F657]='-|-' [F658]='-|-'
  [F659]='-|-' [F660]='-|-' [F661]='T.CopyParam.Z.p|-' [F662]='-|-'
  [F663]='-|-' [F666]='-|-' [F669]='T.AscFun.Rgfi.a|-'
  [F679]='-|-' [F680]='-|-' [F681]='-|-'
  [F682]='-|-' [F683]='-|-' [F684]='-|-'
  [F685]='T.SealOutR.Outer.D.Sub.In.y|-' [F686]='T.CopyHid.RK.qa|-' [F687]='-|-'
  [F688]='-|-' [F689]='-|-'
  [F690]='T.DeclMan.ax|-' [F691]='T.DeclMan.ax|-' [F692]='T.DeclMan.ax|-'
  [F693]='T.DeclMan.Pa.K.c|-' [F694]='T.DeclMan.ax|-' [F695]='-|-' [F696]='-|-'
  [F697]='T.DeclMan.ax|-' [F698]='T.DeclMan.ax|-' [F700]='T.DeclMan.a|-'
  [F701]='T.DeclMan.a|-' [F702]='-|-' [F703]='T.DeclMan.ax|-' [F704]='T.DeclMan.ax|-'
  [F706]='T.DeclMan.ax|-' [F346]='T.CopyForm.Rdf.a|-' [F707]='T.ManApp.F1.ax|-'
  [F709]='T.ManApp.F3a.ax|-' [F710]='T.ManApp.F3b.ax|-' [F711]='T.ManApp.F3c.ax|-'
  [F714]='T.ManApp.F2d.ax|-' [F715]='T.ManApp.R2F2.ax|-' [F716]='T.ManApp.R2F4.ax|-'
  [F717]='T.ManApp.R3F1.ax|-' [F718]='T.ManApp.R3F1b.ax|-' [F719]='T.ManApp.R3F2.ax|-'
  [F720]='T.ManApp.R3F2b.ax|-' [F721]='T.ManApp.R3F3.a|-'
  [F722]='T.ManApp.R4F1.R.Sub.N.M.ax|-' [F723]='T.ManApp.R4F1b.R.Sub.N.N2.ax|-'
  [F724]='T.ManApp.R4F2.a|-' [F727]='T.ManApp.R4F6.ax|-' [F728]='T.ManApp.R4F5.R.Sub.ax|-'
  [F729]='T.AxisMan.Iu.ax|-' [F730]='T.AxisMan.It.ax|-' [F731]='T.AxisMan.Ia.ax|-'
  [F732]='T.AxisMan.Iy.ax|-' [F733]='-|-' [F734]='T.AxisMan.R3d.a|-'
  [F735]='T.AxisMan.B1m.ax|-' [F736]='T.AxisMan.B2m.ax|-' [F737]='T.AxisMan.R3m.ax|-'
  [F738]='T.AxisMan.R2m.ax|-' [F739]='T.AxisMan.RNm.ax|-' [F740]='T.AxisMan.R1m.ax|-'
  [F741]='T.AxisMan.Rk.ax|-' [F742]='T.AxisMan.RNd2.ax|-' [F743]='T.AxisMan.IdP.ax|-'
  [F744]='T.AxisMan.IdN.ax|-' [F745]='T.AxisMan.IdAl.ax,T.AxisMan.IdAl.ax2|-'
  [F746]='T.AxisMan.Ro.ax|-' [F747]='T.AxisMan.LI.ax,T.AxisMan.LI.ax2|-'
  [F748]='T.AxisMan.IdTwice.ax2|-'
  [F749]='T.CopyLink.qax|-' [F750]='T.CopyLink.qax|-' [F751]='T.CopyLink.gax|-'
  [F752]='T.CopyLink.gax|-' [F753]='T.DeclId.yax|-'
  [F755]='T.A10.Typed.ax2|-' [F756]='T.A10.Untyped.ax2|-' [F757]='T.PRcBr.ax3|-'
  [F805]='T.GapW.RF.ax|-' [F806]='T.GapW.RF.ax|-' [F807]='T.GapW.RH.ax|-'
  [F808]='T.GapW.RH.ax|-' [F809]='-|-' [F810]='-|-'
  [F811]='T.TextRoute.P2a.D.Sub.ax|-' [F813]='T.TextRoute.P2b.Na.Sub.oa|-'
  [F815]='T.TextRoute.P2c.Na.Sub.oa|-' [F817]='T.TextRoute.P2e.Na.Sub.oa|-'
  [F821]='T.TextRoute.P4.App.P.a|-' [F823]='T.ManChain.ax|-' [F824]='T.ManChain.ax|-'
  [U3]='T.Rep.M15.a|-' [U4]='T.Al.C.Sub.ax|unsafe-fixpoint:T.Al.C.Sub.loop' [U5]='-|-'
  [U6]='T.Al.C6.x|-' [U7]='-|-' [U8]='T.Al.E.x|-' [U9]='-|-')
pa_required() { [[ $1 == F* ]] && [ -z "${pa_pin[$1]:-}" ]; }

# pa_bar <id> <axioms> <flags> <answer> <what>: why <what>'s sets name less
# than the Print Assumptions <answer>, "<axioms>|<flags>", or nothing. The
# report may name an axiom under another path than Print Assumptions does,
# through an alias, so each name of the answer needs only a name of the sets
# with its last label (and, for a flag, its kind). F51, F162 and F376 are
# the omissions the header describes, kept on purpose.
pa_bar() {
  local x labels= missing=
  case $1 in F51|F162|F376) return ;; esac
  for x in ${2//,/ }; do [ "$x" = - ] || labels="$labels ${x##*.} "; done
  for x in ${3//,/ }; do [ "$x" = - ] || labels="$labels ${x%%:*}:${x##*.} "; done
  for x in $(tr ',|' '  ' <<< "$4"); do
    case $x in
      -) ;;
      *:*) [[ $labels == *" ${x%%:*}:${x##*.} "* ]] || missing="$missing $x" ;;
      *) [[ $labels == *" ${x##*.} "* ]] || missing="$missing $x" ;;
    esac
  done
  [ -z "$missing" ] || echo "Print Assumptions names$missing, which $5 does not"
}

# The walk line a row also needs, with -d statement-report-walk: the module
# and its "<answer>|<steps>" as walk_answers gives them, or - where no walk
# line may name that module. F140: the functor Da.G, a path of two names
# after the library, costs 3 steps, and Fh, the functor its alias in Da's
# type names, 2 more.
declare -A walk_pin=([F140]='T.PAlFun.Ra functor body|5'
  [F275]='T.CopyForm.Rci no body|3' [F276]='T.CopyForm.Ric no body|3'
  [F277]='T.CopyForm.Rpc no body|3' [F270]='T.CopyForm.Rn.Inner -'
  [F356]='T.CopyForm.A0 no body|3'
  [F670]='T.AscText.Rg no body|8' [F671]='T.AscText.Rg2 no body|8'
  [F596]='T.O3_0626147.M3 module T.O3_0626147.M2.Sub1.Sub0|0'
  [F597]='T.O3_0235075.M3 module T.O3_0235075.M2.Sub1|0'
  [F598]='T.O3_0626247.M3 module T.O3_0626247.M2.Sub1.Sub0|4'
  [F630]='T.D0_0001441.M3 module T.D0_0001441.R.D.Sub|2'
  [F637]='T.DeclAppPrefix.X module T.DeclAppPrefix.DA.Sub.InF|0'
  [F638]='T.DeclAppPrefix.XB module T.DeclAppPrefix.DB.Sub.InF|0'
  [F639]='T.DeclAppImpl.M module T.DeclAppImpl.R.D.Sub.In|4'
  [F641]='T.DeclAppImpl.M2 module T.DeclAppImpl.R2.D2.Sub2.Da.Sub.In|6'
  [F642]='T.DeclAppImpl.M0 module T.DeclAppImpl.D0.Sub.In|0'
  [F643]='T.DeclAppImpl.MU0 module T.DeclAppImpl.D0.Sub.In|0'
  [F644]='T.DeclAppPrefix.C module T.DeclAppPrefix.B.Z|12'
  [F647]='T.DeclImplApp.M2 module T.DeclImplApp.D2.E.Sub0|4'
  [F648]='T.DeclImplApp.M2 module T.DeclImplApp.D2.E.Sub0|4'
  [F649]='T.DeclImplApp.M module T.DeclImplApp.D.Sub|4'
  [F650]='T.DeclImplApp.M module T.DeclImplApp.D.Sub|4')

# The lines of -d statement-report-walk each begin with dbg_prefix, each
# matched there and nowhere else in the line.
dbg_prefix='Debug: [statement-report-walk] '

# prefix_count <out> <prefix>: how many lines of the file <out> begin with
# <prefix>; 0 where there is no such file.
prefix_count() {
  [ -f "$1" ] || { echo 0; return; }
  awk -v p="$2" 'index($0, p) == 1 { n++ } END { print n + 0 }' "$1"
}

# The application line a row also needs, with -d statement-report-walk,
# whole: the copy decision of the first copy on the chain the walk follows,
# or of the functor whose body it reads where none is, and its reason.
app_prefix="${dbg_prefix}application "
declare -A app_pin=(
  [F269]='T.CopyForm.Rs: a copy: the functor T.CopyForm.Os.Sub.FF, below T.CopyForm.Os.Sub, is read in the type of T.CopyForm.Os, a sealed owner (a module ascribed a type)'
  [F270]='T.CopyForm.Rn: a copy: the functor T.CopyForm.On.Sub.FF, below T.CopyForm.On.Sub, is read in the type of T.CopyForm.On, a sealed owner (a module ascribed a type)'
  [F271]='T.CopyForm.Rh.C: a copy: the functor T.CopyForm.Oi.Sub.FF, below T.CopyForm.Oi.Sub, is read in the type of T.CopyForm.Oi, a sealed owner (a module ascribed a type)'
  [F272]='T.CopyForm.Ru: not a copy: the functor T.CopyForm.Ou.Sub.FF, below T.CopyForm.Ou.Sub, a structure with no type of its own, is read in the environment'
  [F273]='T.CopyForm.Rp: not a copy: the functor T.CopyForm.Ps.FF is declared directly in T.CopyForm.Ps, a sealed owner (a module ascribed a type), read in the environment'
  [F274]='T.CopyForm.Oh.R: not a copy: the functor T.CopyForm.Oh.Hid.FF, below T.CopyForm.Oh.Hid, a structure with no type of its own, is read in the implementation of T.CopyForm.Oh that the walk read'
  [F278]='T.CopyForm.Rgo: a copy: the functor T.CopyForm.RGO.Og.Sub.FF, below T.CopyForm.RGO.Og.Sub, is read in the type of T.CopyForm.RGO.Og, a sealed owner (a module ascribed a type)'
  [F280]='T.CopyForm.Rgs: not a copy: the functor T.CopyForm.RGS.Sub.FF, below T.CopyForm.RGS.Sub, a structure with no type of its own, is read in the implementation of T.CopyForm.RGS that the walk read'
  [F285]='T.CopyForm.Rd: a copy: the functor T.CopyForm.Od.Sub.FF, below T.CopyForm.Od.Sub, is read in the type of T.CopyForm.Od, a sealed owner (a module ascribed a type)'
  [F286]='T.CopyForm.Sgr: a copy: the functor T.CopyForm.Rgr.G is read in the type of T.CopyForm.Rgr, an application of a copy'
  [F287]='T.CopyForm.Sgu: not a copy: the functor T.CopyForm.Rgu.G, below T.CopyForm.Rgu, an application that is not ascribed, is read in the implementation of T.CopyForm.Rgu that the walk read'
  [F288]='T.CopyForm.Ra: not a copy: the functor T.CopyForm.Oa.Sub.FF is declared directly in T.CopyForm.Oa.Sub, an alias or identity application of T.CopyForm.M0, a sealed owner (a module ascribed a type), read in the environment'
  [F289]='T.CopyForm.Rdu: not a copy: the functor T.CopyForm.Odu.Sub.FF is declared directly in T.CopyForm.Odu.Sub, a sealed owner (a module ascribed a type), read in the environment'
  [F290]='T.CopyForm.Sgn: a copy: the functor T.CopyForm.Rgn.Inner.G, below T.CopyForm.Rgn.Inner, is read in the type of T.CopyForm.Rgn, an application of a copy'
  [F291]='T.CopyForm.Sgnu: not a copy: the functor T.CopyForm.Rgnu.Inner.G, below T.CopyForm.Rgnu.Inner, a structure with no type of its own, is read in the implementation of T.CopyForm.Rgnu that the walk read'
  [F292]='T.CopyForm.Rw: a copy: the functor T.CopyForm.Ow.Sub.Sub2.FF, below T.CopyForm.Ow.Sub.Sub2, is read in the type of T.CopyForm.Ow, a sealed owner (a module ascribed a type)'
  [F293]='T.CopyForm.Rhp: not a copy: the functor T.CopyForm.RHP.Ps.FF is declared directly in T.CopyForm.RHP.Ps, a sealed owner (a module ascribed a type), read in the implementation of T.CopyForm.RHP that the walk read'
  [F294]='T.CopyForm.Rhu: not a copy: the functor T.CopyForm.RHU.Odu.Sub.FF is declared directly in T.CopyForm.RHU.Odu.Sub, a sealed owner (a module ascribed a type), read in the implementation of T.CopyForm.RHU that the walk read'
  [F295]='T.CopyForm.Rge: not a copy: the functor T.CopyForm.RGE.Sub.FF, below T.CopyForm.RGE.Sub, a structure with no type of its own, is read in the implementation of T.CopyForm.RGE that the walk read'
  [F296]='T.CopyForm.Rhps: a copy: the functor T.CopyForm.RHP_S.Ps.FF, below T.CopyForm.RHP_S.Ps, is read in the type of T.CopyForm.RHP_S, a sealed owner (an ascribed application)'
  [F297]='T.CopyForm.Rhpa: not a copy: the functor T.CopyForm.RHPA.Ps.FF is declared directly in T.CopyForm.RHPA.Ps, a sealed owner (a module ascribed a type), read in the implementation of T.CopyForm.RHPA that the walk read'
  [F298]='T.CopyForm.Ohh2.R: a copy: the functor T.CopyForm.Ohh2.N.FF is read in the type of T.CopyForm.Ohh2.N, an alias or identity application of T.CopyForm.Ohh2.Hid.Sub, read in the type of T.CopyForm.Ohh2.Hid, a sealed owner (a module ascribed a type)'
  [F299]='T.CopyForm.Rhho.C: a copy: the functor T.CopyForm.Rhho.Hid.Sub.FF, below T.CopyForm.Rhho.Hid.Sub, is read in the type of T.CopyForm.Rhho.Hid, a sealed owner (a module ascribed a type)'
  [F300]='T.CopyForm.Sgi: a copy: the functor T.CopyForm.Rgi.In.G, below T.CopyForm.Rgi.In, is read in the type of T.CopyForm.Rgi, an alias or identity application of T.CopyForm.Rgb, an application of a copy'
  [F301]='T.CopyForm.Sgr2: a copy: the functor T.CopyForm.Rgr2.G is read in the type of T.CopyForm.Rgr2, an alias or identity application of T.CopyForm.Rgr, an application of a copy'
  [F302]='T.CopyForm.Sgiu: not a copy: the functor T.CopyForm.Rgiu.In.G, below T.CopyForm.Rgiu.In, a structure with no type of its own, is read in the implementation of T.CopyForm.Rgiu that the walk read'
  [F303]='T.CopyForm.Srs: not a copy: the functor T.CopyForm.RS.G is declared directly in T.CopyForm.RS, a sealed owner (an ascribed application), read in the environment'
  [F304]='T.CopyForm.Ohd2.Hid.R: a copy: the functor T.CopyForm.Ohd2.Hid.N.FF is read in the type of T.CopyForm.Ohd2.Hid.N, an alias or identity application of T.CopyForm.Ohd2.Hid.Hid2.Sub, read in the type of T.CopyForm.Ohd2.Hid.Hid2, a sealed owner (a module ascribed a type)'
  [F305]='T.CopyForm.Rhhd2.Hid.R: a copy: the functor T.CopyForm.Rhhd2.Hid.N.FF is read in the type of T.CopyForm.Rhhd2.Hid.N, an alias or identity application of T.CopyForm.Rhhd2.Hid.Hid2.Sub, read in the type of T.CopyForm.Rhhd2.Hid.Hid2, a sealed owner (a module ascribed a type)'
  [F306]='T.CopyForm.Ohdf.Hid.R: not a copy: the functor T.CopyForm.Ohdf.Hid.Ps.FF is declared directly in T.CopyForm.Ohdf.Hid.Ps, a sealed owner (a module ascribed a type), read in the implementation of T.CopyForm.Ohdf.Hid that the walk read'
  [F307]='T.CopyForm.Rhhdf.Hid.R: not a copy: the functor T.CopyForm.Rhhdf.Hid.Ps.FF is declared directly in T.CopyForm.Rhhdf.Hid.Ps, a sealed owner (a module ascribed a type), read in the implementation of T.CopyForm.Rhhdf.Hid that the walk read'
  [F308]='T.CopyForm.Rp2: not a copy: the functor T.CopyForm.Ps.FF is declared directly in T.CopyForm.Ps, a sealed owner (a module ascribed a type), read in the environment'
  [F309]='T.CopyForm.Rbod: a copy: the functor T.CopyForm.Obod.Sub.FF, below T.CopyForm.Obod.Sub, is read in the type of T.CopyForm.Obod, a sealed owner (a module ascribed a type)'
  [F310]='T.CopyForm.Sis: a copy: the functor T.CopyForm.Ris.Inner.Sub2.FF, below T.CopyForm.Ris.Inner.Sub2, is read in the type of T.CopyForm.Ris.Inner, a sealed owner (a module ascribed a type)'
  [F311]='T.CopyForm.Ohs.R: a copy: the functor T.CopyForm.Ohs.Rg.Inner.Sub2.FF, below T.CopyForm.Ohs.Rg.Inner.Sub2, is read in the type of T.CopyForm.Ohs.Rg.Inner, a sealed owner (a module ascribed a type)'
  [F312]='T.CopyForm.Rgt: not a copy: the functor T.CopyForm.RGT.Sub.Inner.FF, below T.CopyForm.RGT.Sub.Inner, a structure with no type of its own, is read in the implementation of T.CopyForm.RGT that the walk read'
  [F313]='T.CopyForm.Rgd: not a copy: the functor T.CopyForm.RGD.D1.D2.D3.D4.D5.D6.D7.D8.D9.D10.D11.D12.D13.D14.D15.D16.D17.D18.D19.D20.D21.D22.D23.D24.D25.D26.D27.D28.D29.D30.D31.D32.D33.D34.D35.D36.D37.D38.D39.D40.FF, below T.CopyForm.RGD.D1.D2.D3.D4.D5.D6.D7.D8.D9.D10.D11.D12.D13.D14.D15.D16.D17.D18.D19.D20.D21.D22.D23.D24.D25.D26.D27.D28.D29.D30.D31.D32.D33.D34.D35.D36.D37.D38.D39.D40, a structure with no type of its own, is read in the implementation of T.CopyForm.RGD that the walk read'
  [F314]='T.CopyForm.Rtr: a copy: the functor T.CopyForm.Otr.Sub.FF, below T.CopyForm.Otr.Sub, is read in the type of T.CopyForm.Otr, a sealed owner (a module ascribed a type)'
  [F315]='T.CopyForm.Rgo2: a copy: the functor T.CopyForm.RGO2.O.Sub.FF, below T.CopyForm.RGO2.O.Sub, is read in the type of T.CopyForm.RGO2.O, a sealed owner (a module ascribed a type)'
  [F316]='T.CopyForm.Sars: not a copy: the functor T.CopyForm.RS.G is declared directly in T.CopyForm.RS, a sealed owner (an ascribed application), read in the environment'
  [F317]='T.CopyForm.Sasp: a copy: the functor T.CopyForm.RSP.Ps.FF, below T.CopyForm.RSP.Ps, is read in the type of T.CopyForm.RSP, a sealed owner (an ascribed application)'
  [F318]='T.CopyForm.Srsp: a copy: the functor T.CopyForm.RSP.Ps.FF, below T.CopyForm.RSP.Ps, is read in the type of T.CopyForm.RSP, a sealed owner (an ascribed application)'
  [F319]='T.CopyForm.Rge2: not a copy: the functor T.CopyForm.RGE2.Sub.Sub.FF, below T.CopyForm.RGE2.Sub.Sub, a structure with no type of its own, is read in the implementation of T.CopyForm.RGE2 that the walk read'
  [F320]='T.CopyForm.Sdd: a copy: the functor T.CopyForm.Rdd.G is read in the type of T.CopyForm.Rdd, an application of a functor whose body the walk does not read'
  [F321]='T.CopyForm.Rna: a copy: the functor T.CopyForm.Na2.Sub.FF, below T.CopyForm.Na2.Sub, is read in the type of T.CopyForm.Na2, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ou)'
  [F322]='T.CopyForm.Rnn: a copy: the functor T.CopyForm.Na2.Sub.FF, below T.CopyForm.Na2.Sub, is read in the type of T.CopyForm.Na2, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ou)'
  [F323]='T.CopyForm.Raid: a copy: the functor T.CopyForm.Aid.Sub.FF, below T.CopyForm.Aid.Sub, is read in the type of T.CopyForm.Aid, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ou)'
  [F324]='T.CopyForm.Rnau: not a copy: the functor T.CopyForm.Nau.FF is declared directly in T.CopyForm.Nau, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ou.Sub), read in the environment'
  [F325]='T.CopyForm.Rdx: a copy: the functor T.CopyForm.Dx.FF is read in the type of T.CopyForm.Dx, a declared module'
  [F326]='T.CopyForm.Sgx: a copy: the functor T.CopyForm.Os2.App.In.G, below T.CopyForm.Os2.App.In, is read in the type of T.CopyForm.Os2, a sealed owner (a module ascribed a type)'
  [F327]='T.CopyForm.Rde: a copy: the functor T.CopyForm.De.E.Sub.FF, below T.CopyForm.De.E.Sub, is read in the type of T.CopyForm.De, a declared module'
  [F328]='T.CopyForm.Sin: a copy: the functor T.CopyForm.Na2.Sub.FF, below T.CopyForm.Na2.Sub, is read in the type of T.CopyForm.Na2, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ou)'
  [F329]='T.CopyForm.Sia: a copy: the functor T.CopyForm.Aid.Sub.FF, below T.CopyForm.Aid.Sub, is read in the type of T.CopyForm.Aid, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ou)'
  [F330]='T.CopyForm.Sin2: a copy: the functor T.CopyForm.Na2.Sub.FF, below T.CopyForm.Na2.Sub, is read in the type of T.CopyForm.Na2, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ou)'
  [F331]='T.CopyForm.Rda: a copy: the functor T.CopyForm.Da.E.Sub.FF, below T.CopyForm.Da.E.Sub, is read in the type of T.CopyForm.Da, a declared module'
  [F332]='T.CopyForm.Rnb: a copy: the functor T.CopyForm.Na2.Sub.FF, below T.CopyForm.Na2.Sub, is read in the type of T.CopyForm.Na2, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ou)'
  [F333]='T.CopyForm.Rgf: not a copy: the functor T.CopyForm.Ou.Sub.FF, below T.CopyForm.Ou.Sub, a structure with no type of its own, is read in the environment'
  [F334]='T.CopyForm.Rga: a copy: the functor T.CopyForm.RGA.Na5.Sub.FF, below T.CopyForm.RGA.Na5.Sub, is read in the type of T.CopyForm.RGA.Na5, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ou)'
  [F335]='T.CopyForm.Rgb5: a copy: the functor T.CopyForm.RGA.Ab5.Sub.FF, below T.CopyForm.RGA.Ab5.Sub, is read in the type of T.CopyForm.RGA.Ab5, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ou)'
  [F336]='T.CopyForm.Ohn.R: a copy: the functor T.CopyForm.Ohn.Na6.Sub.FF, below T.CopyForm.Ohn.Na6.Sub, is read in the type of T.CopyForm.Ohn.Na6, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ou)'
  [F337]='T.CopyForm.Rn3: a copy: the functor T.CopyForm.Na3.Sub.FF, below T.CopyForm.Na3.Sub, is read in the type of T.CopyForm.Na3, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ou)'
  [F338]='T.CopyForm.Swn: a copy: the functor T.CopyForm.Wn.Na4.Sub.FF, below T.CopyForm.Wn.Na4.Sub, is read in the type of T.CopyForm.Wn.Na4, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ou)'
  [F339]='T.CopyForm.Sna: a copy: the functor T.CopyForm.Aidc.Sub.FF, below T.CopyForm.Aidc.Sub, is read in the type of T.CopyForm.Aidc, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ouc)'
  [F340]='T.CopyForm.Snn: a copy: the functor T.CopyForm.Na2c.Sub.FF, below T.CopyForm.Na2c.Sub, is read in the type of T.CopyForm.Na2c, a sealed owner (an ascribed alias or identity application of T.CopyForm.Ouc)'
  [F341]='T.CopyForm.Rgf2: not a copy: the functor T.CopyForm.Ou.Sub.FF, below T.CopyForm.Ou.Sub, a structure with no type of its own, is read in the environment'
  [F342]='T.CopyForm.Rguf: not a copy: the functor T.CopyForm.Ou.Sub.FF, below T.CopyForm.Ou.Sub, a structure with no type of its own, is read in the environment'
  [F343]='T.CopyForm.Rgpp: not a copy: the functor T.CopyForm.F2c, below T.CopyForm, a structure with no type of its own, is read in the environment'
  [F344]='T.CopyForm.Rgq: not a copy: the functor T.CopyForm.F2c, below T.CopyForm, a structure with no type of its own, is read in the environment'
  [F345]='T.CopyForm.Rhf: not a copy: the functor T.CopyForm.Ou.Sub.FF, below T.CopyForm.Ou.Sub, a structure with no type of its own, is read in the environment'
  [F346]='T.CopyForm.Rdf: a copy: the functor T.CopyForm.Df.Gf is an alias that the type of a declared module writes, which binds no implementation'
  [F347]='T.CopyForm.Rko: not a copy: the functor T.CopyForm.Ou.Sub.FF, below T.CopyForm.Ou.Sub, a structure with no type of its own, is read in the environment'
  [F348]='T.CopyForm.Rgu0: not a copy: the functor T.CopyForm.Ou.Sub.FF, below T.CopyForm.Ou.Sub, a structure with no type of its own, is read in the environment'
  [F349]='T.CopyForm.Rfa: a copy: the functor T.CopyForm.Ofa.Sub.FF, below T.CopyForm.Ofa.Sub, is read in the type of T.CopyForm.Ofa, a sealed owner (a module ascribed a type)'
  [F350]='T.CopyForm.Rfe: a copy: the functor T.CopyForm.Ofe.Sub.FF, below T.CopyForm.Ofe.Sub, is read in the type of T.CopyForm.Ofe, a sealed owner (a module ascribed a type)'
  [F351]='T.CopyForm.Rfp: a copy: the functor T.CopyForm.Ofp.Sub.FF, below T.CopyForm.Ofp.Sub, is read in the type of T.CopyForm.Ofp, a sealed owner (a module ascribed a type)'
  [F352]='T.CopyForm.Rfs: a copy: the functor T.CopyForm.Ofs.Sub.FF, below T.CopyForm.Ofs.Sub, is read in the type of T.CopyForm.Ofs, a sealed owner (a module ascribed a type)'
  [F353]='T.CopyForm.Rfni: a copy: the functor T.CopyForm.Oi.Sub.FF, below T.CopyForm.Oi.Sub, is read in the type of T.CopyForm.Oi, a sealed owner (a module ascribed a type)'
  [F354]='T.CopyForm.Rpsf: not a copy: the functor T.CopyForm.F0c, below T.CopyForm, a structure with no type of its own, is read in the environment'
  [F355]='T.CopyForm.A3: not a copy: the functor T.CopyForm.O3.Sub.Sub2.FF, below T.CopyForm.O3.Sub.Sub2, a structure with no type of its own, is read in the environment'
  [F357]='T.CopyForm.A5: a copy: the functor T.CopyForm.O5.Sub.FF, below T.CopyForm.O5.Sub, is read in the type of T.CopyForm.O5, a sealed owner (a module ascribed a type)'
  [F358]='T.CopyForm.Rdn: a copy: the functor T.CopyForm.Dn.G is an alias that the type of a declared module writes, which binds no implementation'
  [F359]='T.CopyForm.Rg0: a copy: the functor T.CopyForm.Og0.Sub.G, below T.CopyForm.Og0.Sub, is read in the type of T.CopyForm.Og0, a sealed owner (a module ascribed a type)'
  [F360]='T.CopyForm.Sl: a copy: the functor T.CopyForm.Rl.G is read in the type of T.CopyForm.Rl, an application of a copy'
  [F361]='T.CopyForm.Rwl: not a copy: the functor T.CopyForm.Nwl.Sub.FF, below T.CopyForm.Nwl.Sub, an alias or identity application of T.CopyForm.Ou.Sub, a structure with no type of its own, is read in the environment'
  [F362]='T.CopyForm.Rdwl: not a copy: the functor T.CopyForm.Ou.Sub.FF, below T.CopyForm.Ou.Sub, a structure with no type of its own, is read in the environment'
  [F363]='T.CopyForm.A8.Cb: a copy: the functor T.CopyForm.Bg8.O8.Sub.FF, below T.CopyForm.Bg8.O8.Sub, is read in the type of T.CopyForm.Bg8.O8, an alias or identity application of T.CopyForm.Big8.O8, a sealed owner (an ascribed application)'
  [F364]='T.CopyForm.R6: a copy: the functor T.CopyForm.Bg6.O6.Sub.FF, below T.CopyForm.Bg6.O6.Sub, is read in the type of T.CopyForm.Bg6.O6, an alias or identity application of T.CopyForm.Big6.O6, a sealed owner (an ascribed alias or identity application of T.CopyForm.Big6.Ou6)'
  [F365]='T.CopyForm.R7: a copy: the functor T.CopyForm.Bg7.O7.Sub.FF, below T.CopyForm.Bg7.O7.Sub, is read in the type of T.CopyForm.Bg7.O7, an alias or identity application of T.CopyForm.Big7.O7, a sealed owner (an ascribed alias or identity application of T.CopyForm.Big7.Ou7)'
  [F366]='T.CopyForm.R62: a copy: the functor T.CopyForm.Bg62.O6.Sub.FF, below T.CopyForm.Bg62.O6.Sub, is read in the type of T.CopyForm.Bg62.O6, an alias or identity application of T.CopyForm.Big6.O6, a sealed owner (an ascribed alias or identity application of T.CopyForm.Big6.Ou6)'
  [F367]='T.CopyForm.Ri6: a copy: the functor T.CopyForm.Bi6.O6.Sub.FF, below T.CopyForm.Bi6.O6.Sub, is read in the type of T.CopyForm.Bi6.O6, an alias or identity application of T.CopyForm.Big6.O6, a sealed owner (an ascribed alias or identity application of T.CopyForm.Big6.Ou6)'
  [F368]='T.CopyForm.Rx: a copy: the functor T.CopyForm.Ox.Sub.FF, below T.CopyForm.Ox.Sub, is read in the type of T.CopyForm.Ox, a sealed owner (a module ascribed a type)'
  [F369]='T.CopyForm.Rhn: not a copy: the functor T.CopyForm.RWn.Nh.Sub.FF, below T.CopyForm.RWn.Nh.Sub, an alias or identity application of T.CopyForm.Ou.Sub, a structure with no type of its own, is read in the environment'
  [F370]='T.CopyForm.Rho: not a copy: the functor T.CopyForm.RWo.Nho.Sub.FF, below T.CopyForm.RWo.Nho.Sub, an alias or identity application of T.CopyForm.RWo.Ouh.Sub, a structure with no type of its own, is read in the implementation of T.CopyForm.RWo.Nho.Sub that the walk read'
  [F371]='T.CopyForm.Rxw: a copy: the functor T.CopyForm.Owx.Sub.FF, below T.CopyForm.Owx.Sub, is read in the type of T.CopyForm.Owx, a sealed owner (a module ascribed a type)'
  [F372]='T.CopyForm.Rxwa: a copy: the functor T.CopyForm.Owxa.Sub.FF, below T.CopyForm.Owxa.Sub, is read in the type of T.CopyForm.Owxa, a sealed owner (a module ascribed a type)'
  [F373]='T.CopyForm.Rwma: not a copy: the functor T.CopyForm.Owm.Sub.FF, below T.CopyForm.Owm.Sub, an alias or identity application of T.CopyForm.Ouw.Sub, a structure with no type of its own, is read in the environment'
  [F374]='T.CopyForm.Rwmb: not a copy: the functor T.CopyForm.Owm.Sub.FF, below T.CopyForm.Owm.Sub, an alias or identity application of T.CopyForm.Ouw.Sub, a structure with no type of its own, is read in the environment'
  [F375]='T.CopyForm.Rwmi: not a copy: the functor T.CopyForm.Owm.Sub.FF, below T.CopyForm.Owm.Sub, an alias or identity application of T.CopyForm.Ouw.Sub, a structure with no type of its own, is read in the environment'
  [F422]='T.OwnView.KKo.R: a copy: the functor T.OwnView.Nh1.Sub.FF, below T.OwnView.Nh1.Sub, is read in the type of T.OwnView.Nh1, a sealed owner (a module ascribed a type)'
  [F440]='T.OwnViewAx.Npp.R: a copy: the functor T.OwnViewAx.Npp.Sub.FF, below T.OwnViewAx.Npp.Sub, is read in the type of T.OwnViewAx.Npp, a sealed owner (a module ascribed a type)'
  [F559]='T.MkHid.RR: not a copy: the functor T.MkHid.Na.Hid.FF, below T.MkHid.Na.Hid, an alias or identity application of T.MkHid.Ou.Sub, a structure with no type of its own, is read in the implementation of T.MkHid.Na.Hid that the walk read'
  [F560]='T.MkHid.RRb: not a copy: the functor T.MkHid.Nb.Hid.FF, below T.MkHid.Nb.Hid, a structure with no type of its own, is read in the implementation of T.MkHid.Nb that the walk read'
  [F663]='T.AscFun.SetNat: not a copy: the functor T.AscFun.FuncDict, below T.AscFun, a structure with no type of its own, is read in the environment'
  [F667]='T.AscFun.S: not a copy: the functor T.AscFun.Impl, below T.AscFun, a structure with no type of its own, is read in the environment'
  [F668]='T.AscFun.Sa: not a copy: the functor T.AscFun.Impla, below T.AscFun, a structure with no type of its own, is read in the environment'
  [F669]='T.AscFun.Rgfi: a copy: the functor T.AscFun.Oi.Sub.FF, below T.AscFun.Oi.Sub, is read in the type of T.AscFun.Oi, a sealed owner (a module ascribed a type)'
  [F714]='T.ManApp.F2d.R.Sub.N: a copy: the module T.ManApp.F2d.R.Sub.N is an application that the type of a declared module writes, which binds no implementation'
  [F715]='T.ManApp.R2F2.S: a copy: the functor T.ManApp.R2F2.R.K.N.G, below T.ManApp.R2F2.R.K.N, is read in the type of T.ManApp.R2F2.R, an application of a functor whose body the walk does not read'
  [F717]='T.ManApp.R3F1.S: a copy: the functor T.ManApp.R3F1.R.K.N.G, below T.ManApp.R3F1.R.K.N, is read in the type of T.ManApp.R3F1.R, an application of a functor whose body the walk does not read'
  [F729]='T.AxisMan.Iu.S: a copy: the functor T.AxisMan.Iu.D2.K.G, below T.AxisMan.Iu.D2.K, is read in the type of T.AxisMan.Iu.D2, a declared module'
  [F730]='T.AxisMan.It.S: a copy: the functor T.AxisMan.It.D.Sub.N.G, below T.AxisMan.It.D.Sub.N, is read in the type of T.AxisMan.It.D, a declared module'
  [F731]='T.AxisMan.Ia.R.Sub: a copy: the module T.AxisMan.Ia.R.Sub is an application that the type of a declared module writes, which binds no implementation'
  [F732]='T.AxisMan.Iy.D.Sub: read in its type: the module T.AxisMan.Iy.D.Sub is an application that the type of a declared module writes, which reaches no functor body the walk reads'
  [F733]='T.AxisMan.Iyc.D.Sub: read in its type: the module T.AxisMan.Iyc.D.Sub is an application that the type of a declared module writes, which reaches no functor body the walk reads'
  [F734]='T.AxisMan.R3d.S: a copy: the functor T.AxisMan.R3d.D.K.G, below T.AxisMan.R3d.D.K, is read in the type of T.AxisMan.R3d.D, a declared module')

# The r-same line a row also needs, with -d statement-report-walk: clear,
# or set by the module the run's first base line names (rsame_why).
declare -A rsame_pin=([F759]=set [F760]=set [F761]=set [F762]=clear [F823]=set [F824]=clear)

# rsame_lines <out> <statement>: what each r-same line of <statement> in the
# -d run <out> says after "r-same <statement>: ", one per line.
rsame_lines() {
  awk -v p="${dbg_prefix}r-same $2: " 'index($0, p) == 1 { print substr($0, length(p) + 1) }' "$1"
}

# first_base <out>: the module that the first "base <module>: reads a
# functor application" line of the -d run <out> names, or nothing.
first_base() {
  awk -v p="${dbg_prefix}base " 'index($0, p) == 1 && index($0, ": reads a functor application") {
      s = substr($0, length(p) + 1); print substr(s, 1, index(s, ": ") - 1); exit }' "$1"
}

# rsame_why <out> <statement> <clear|set>: why the -d run <out> does not
# print exactly one r-same line of <statement> that says clear, or, for set,
# "set by" the module of the run's first base line; nothing where it does.
rsame_why() {
  local got n base
  got=$(rsame_lines "$1" "$2")
  n=$(printf '%s' "$got" | grep -c '')
  if [ "$n" != 1 ]; then echo "$n r-same lines of $2, not one"
  elif [ "$3" = clear ]; then [ "$got" = clear ] || echo "the r-same line of $2 says $got, not clear"
  else
    base=$(first_base "$1")
    if [ -z "$base" ]; then echo "no base line names the module that sets the r-same flag of $2"
    elif [ "$got" != "set by $base" ]; then echo "the r-same line of $2 says $got, not set by $base"
    fi
  fi
}

# A log, indented, so that none of its lines reads as one of this test's.
show() { sed -n '1,60s/^/    | /p' "$1"; }

# A list of names, one per line, sorted and joined by commas, or - for none.
join_sorted() {
  local s
  s=$(LC_ALL=C sort | paste -sd, -)
  printf '%s\n' "${s:--}"
}

# A comma-separated list of the table, sorted as join_sorted sorts.
norm() {
  if [ "$1" = - ]; then echo -; else printf '%s\n' "${1//,/$'\n'}" | join_sorted; fi
}

# chk <out> <seconds> <rocqchk argument>...: rocqchk -silent within a time
# limit, with every line it prints in <out> (rocqchk prints its messages on
# the standard error, the report's lines included). Sets rc. $chk_env holds
# variable assignments for its environment.
chk_env=
chk() {
  local out=$1 t=$2
  shift 2
  rc=0
  # shellcheck disable=SC2086
  env $chk_env timeout "$t" "${BIN}rocqchk" -silent "$@" > "$out" 2>&1 || rc=$?
}

# block_of <out>: the report block of <out>, from its STATEMENT REPORT line
# to its END STATEMENT REPORT line, the lines that begin "Debug: " left out,
# into <out>.block. Fails, with blk_why, unless <out> has exactly one line
# of each, in that order.
block_of() {
  blk_why=
  awk '$0 == "END STATEMENT REPORT" && b == 0 { bad = 1 }
       $0 == "STATEMENT REPORT" { b++; if (b == 1) p = 1 }
       p && index($0, "Debug: ") != 1 { print }
       $0 == "END STATEMENT REPORT" { e++; p = 0 }
       END { if (b == 0) exit 1; if (e == 0) exit 2; if (bad || b > 1 || e > 1) exit 3 }' "$1" > "$1.block"
  case $? in
    0) return 0 ;;
    1) blk_why="no STATEMENT REPORT line" ;;
    2) blk_why="no END STATEMENT REPORT line: the report is cut" ;;
    *) blk_why="not exactly one STATEMENT REPORT line and one END STATEMENT REPORT line after it" ;;
  esac
  return 1
}

# The lines of the request <name> in a block: its statement, axiom and flag
# lines.
stmt_lines() { awk -v n="$2" '($1 == "statement" || $1 == "axiom" || $1 == "flag") && $2 == n' "$1"; }

# stmt_line_check <block> <name>: sets got_ax and got_fl to the sets the
# block gives the request <name>, and cs_why to the first of these checks
# that fails, or to nothing: the request has one statement line, that line
# has seven fields and says not-requested, and its counts equal the
# request's axiom and flag lines.
stmt_line_check() {
  local s v ac fc a f nf
  IFS='|' read -r s v ac fc a f nf < <(awk -v n="$2" '
      $1 == "statement" && $2 == n { s++; v = $5; ac = $6; fc = $7; nf = NF }
      $1 == "axiom" && $2 == n { a++ }
      $1 == "flag" && $2 == n { f++ }
      END { printf "%d|%s|%s|%s|%d|%d|%d\n", s, v, ac, fc, a, f, nf }' "$1")
  got_ax=$(awk -v n="$2" '$1 == "axiom" && $2 == n { print $3 }' "$1" | join_sorted)
  got_fl=$(awk -v n="$2" '$1 == "flag" && $2 == n { print $3 ":" $4 }' "$1" | join_sorted)
  cs_why=
  if [ "$s" != 1 ]; then cs_why="$s statement lines for $2"
  elif [ "$nf" != 7 ]; then cs_why="the statement line of $2 does not have seven fields"
  elif [ "$v" != not-requested ]; then cs_why="the statement line of $2 says $v, not not-requested"
  elif [ "$ac" != "$a" ] || [ "$fc" != "$f" ]; then
    cs_why="the statement line of $2 counts $ac axioms and $fc flags, and the report lists $a and $f"
  fi
}

# check_stmt <block> <name> <expected axioms> <expected flags>: the checks
# of stmt_line_check, then the request's sets against those expected. Sets
# got_ax and got_fl to the sets the block gives the request <name>, and
# cs_why to the first check that fails, or to nothing.
check_stmt() {
  stmt_line_check "$1" "$2"
  [ -z "$cs_why" ] || return 0
  if [ "$got_ax" != "$3" ]; then cs_why="the report names the axioms $got_ax, the table $3"
  elif [ "$got_fl" != "$4" ]; then cs_why="the report names the flags $got_fl, the table $4"
  fi
}

# The walk lines of -d statement-report-walk, as the walk prints them:
#   Debug: [statement-report-walk] walk <path>: <answer>, <n> steps
walk_prefix="${dbg_prefix}walk "

# walk_answers <out> <module path>: "<answer>|<n>" for each walk line of
# that path.
walk_answers() {
  awk -v p="$walk_prefix$2: " 'index($0, p) == 1 {
      s = substr($0, length(p) + 1)
      if (match(s, /, [0-9]+ steps$/)) print substr(s, 1, RSTART - 1) "|" substr(s, RSTART + 2, RLENGTH - 8)
      else print s "|?" }' "$1"
}

# walk_stops <out>: the text of each walk line whose answer is a stop.
walk_stops() {
  awk -v p="$walk_prefix" 'index($0, p) == 1 {
      s = substr($0, length(p) + 1); a = substr(s, index(s, ": ") + 2)
      if (index(a, "stop: ") == 1 && match(a, /, [0-9]+ steps$/)) print substr(a, 7, RSTART - 7) }' "$1"
}

# The digest a config names, as misc/compare.sh's make_config takes it.
sha_of() {
  local s
  s=$("${BIN}rocqchk" -sha256 "$1" 2> /dev/null) || return 1
  [[ $s =~ ^[0-9a-f]{64}$ ]] || return 1
  echo "$s"
}

# The library every compiled file of the default load path rests on, which
# a -compare config declares pre-checked, as misc/compare.sh's does.
prelude_vo() {
  local where p
  where=$("${BIN}rocq" -where 2> /dev/null) || return 1
  for p in "$where/theories/Corelib/Init/Prelude.vo" "$where/theories/Init/Prelude.vo"; do
    if [ -f "$p" ]; then echo "$p"; return 0; fi
  done
  return 1
}

# config <theorems> <permitted axioms> <pre-checked libraries> <challenge
# files>: a -compare config on the standard output, each argument the
# inside of its JSON list, with no tolerated flag and no rewrite rule.
config() {
  printf '{"theorems": [%s],\n "permitted_axioms": [%s],\n "tolerated_flags": [],\n "rewrite_rules": false,\n "prechecked": [%s],\n "challenge_files": [%s]}\n' \
    "$1" "$2" "$3" "$4"
}

# verdict_line <verdict file> <theorem>: "<verdict>\t<reason>\t<axioms>\t<flags>"
# of the theorem's one record, the lists sorted and joined by commas, - for
# an empty field. Fails when python3 is missing, the file does not parse, or
# the theorem has not exactly one record.
verdict_line() {
  command -v python3 > /dev/null || return 2
  python3 - "$1" "$2" <<'PY'
import json, sys
try:
    doc = json.load(open(sys.argv[1]))
    recs = [t for t in doc["theorems"] if t["name"] == sys.argv[2]]
    if len(recs) != 1:
        sys.exit(4)
    t = recs[0]
    ax = ",".join(sorted(t["axioms"])) or "-"
    fl = ",".join(sorted(f["kind"] + ":" + f["object"] for f in t["flags"])) or "-"
    reason = " ".join(t["reason"].split()) or "-"
    print("\t".join([t["verdict"], reason, ax, fl]))
except (OSError, ValueError, KeyError, TypeError):
    sys.exit(3)
PY
}

# Every record of a verdict file, one per line: name, verdict, reason, axioms.
verdicts_all() {
  command -v python3 > /dev/null || { echo "(no python3)"; return; }
  python3 - "$1" <<'PY'
import json, sys
try:
    for t in json.load(open(sys.argv[1]))["theorems"]:
        print(t["name"], t["verdict"], "(" + " ".join(t["reason"].split()) + ")", t["axioms"])
except (OSError, ValueError, KeyError, TypeError):
    print("(the verdict file does not parse)")
PY
}

# ------------------------------------------------------- Print Assumptions

# pa_parse <v file> <coqc output> <dir>: for each Print Assumptions command
# of the .v file, in order, the next block of the output, written to
# <dir>/<statement>: "kind axioms" or "kind closed", then one line "axiom
# <name>" or "flag <kind>:<object>" per item, or "unknown <item>" for an item
# this reader does not know. An item is a line and its indented
# continuations. A line that begins "File " or "Warning:", or any other line
# outside a block, ends the block. The flag sentences are those of
# printing/printer.ml's pr_axiom. <dir>/.count and <dir>/.want get the
# number of blocks and of commands.
pa_parse() {
  mkdir -p "$3"
  sed -n 's/^Print Assumptions \([A-Za-z0-9_.]*\)\.$/\1/p' "$1" > "$3/.names"
  awk -v dir="$3" '
    BEGIN {
      sent["is assumed to be positive."] = "assumed-positive"
      sent["is assumed to be guarded."] = "unsafe-fixpoint"
      sent["relies on an unsafe hierarchy."] = "type-in-type"
      sent["relies on unchecked sort eliminations."] = "unchecked-eliminations"
      sent["relies on definitional UIP."] = "uip"
      sent["relies on indices not mattering."] = "indices-not-mattering"
      while ((getline l < (dir "/.names")) > 0) nm[++n] = l
    }
    function emit(item,   s, k) {
      if (item == "") return
      k = index(item, " : ")
      if (k > 1 && index(substr(item, 1, k - 1), " ") == 0) {
        print "axiom " substr(item, 1, k - 1) > file
        return
      }
      for (s in sent)
        if (length(item) > length(s) + 1 && substr(item, length(item) - length(s)) == " " s) {
          print "flag " sent[s] ":" substr(item, 1, length(item) - length(s) - 1) > file
          return
        }
      print "unknown " item > file
    }
    function start(kind) {
      emit(cur); cur = ""
      if (file != "") close(file)
      k++
      file = dir "/" (k <= n ? nm[k] : ".extra")
      print "kind " kind > file
    }
    $0 == "Axioms:" { start("axioms"); mode = "in"; next }
    $0 == "Closed under the global context" { start("closed"); mode = "out"; next }
    mode == "in" && /^[ \t]/ { sub(/^[ \t]+/, ""); cur = cur " " $0; next }
    mode == "in" && $0 != "" && !/^(File |Warning:)/ { emit(cur); cur = $0; next }
    { emit(cur); cur = ""; mode = "out" }
    END {
      emit(cur)
      if (file != "") close(file)
      print k + 0 > (dir "/.count")
      print n + 0 > (dir "/.want")
    }' "$2"
}

declare -A broken pa_bad

# pa_lookup <statement>: sets pa_kind, pa_ax and pa_fl from its Print
# Assumptions block, or pa_why.
pa_lookup() {
  local l n file
  l=${1#T.}; l=${l%%.*}; n=${1#T."$l".}
  file=$w/pa/$l/$n
  pa_why=; pa_kind=-; pa_ax=-; pa_fl=-
  if [ -n "${broken[$l]:-}" ]; then pa_why=${broken[$l]}
  elif [ -n "${pa_bad[$l]:-}" ]; then pa_why=${pa_bad[$l]}
  elif ! [ -f "$file" ]; then pa_why="coqc printed no Print Assumptions block for $1"
  elif grep -q '^unknown ' "$file"; then pa_why="Print Assumptions printed an item this test cannot read for $1"
  else
    pa_kind=$(sed -n 's/^kind //p' "$file")
    pa_ax=$(sed -n 's/^axiom //p' "$file" | join_sorted)
    pa_fl=$(sed -n 's/^flag //p' "$file" | join_sorted)
  fi
}

# pa_check <axioms> <flags> <what>: why the Print Assumptions block that
# pa_lookup read does not give those sets, <what>'s, or nothing.
pa_check() {
  if [ -n "$pa_why" ]; then echo "$pa_why"
  elif [ "$pa_ax" != "$1" ] || [ "$pa_fl" != "$2" ]; then
    echo "Print Assumptions names $pa_ax | $pa_fl, $3 $1 | $2"
  elif [ "$1|$2" = '-|-' ] && [ "$pa_kind" != closed ]; then
    echo "Print Assumptions does not say Closed under the global context"
  elif [ "$1|$2" != '-|-' ] && [ "$pa_kind" != axioms ]; then
    echo "Print Assumptions says Closed under the global context"
  fi
}

# ------------------------------------------------------- the libraries

# The libraries of $flibs, each compiled once, under the root T, with the
# output of its Print Assumptions commands read.
for n in $flibs; do
  if ! [ -s "$F/$n.v" ]; then
    broken[$n]="the fixture $F/$n.v is missing or empty"
    continue
  fi
  cp "$F/$n.v" "$lib/"
  if ! $coqc -Q "$lib" T "$lib/$n.v" > "$w/pa/$n.out" 2>&1; then
    broken[$n]="coqc refused $F/$n.v"
    echo "    coqc refused $F/$n.v:"
    show "$w/pa/$n.out"
    continue
  fi
  pa_parse "$lib/$n.v" "$w/pa/$n.out" "$w/pa/$n"
  if [ "$(cat "$w/pa/$n/.count" 2> /dev/null)" != "$(cat "$w/pa/$n/.want" 2> /dev/null)" ]; then
    pa_bad[$n]="coqc did not print one Print Assumptions block for each command of $F/$n.v"
    show "$w/pa/$n.out"
  fi
done

# F1 alone, the reference of the S rows' F1 lines.
f1_ref=
f1_why=
printf 'F1 T.Rep.f1 -\n' > "$w/req/F1-alone"
if [ -n "${broken[Rep]:-}" ]; then
  f1_why=${broken[Rep]}
else
  chk "$w/out/F1-alone" 60 -j 1 -statement-report "$w/req/F1-alone" -Q "$lib" T -norec T.Rep
  if [ "$rc" != 0 ]; then f1_why="F1 alone: rocqchk exited with $rc"
  elif ! block_of "$w/out/F1-alone"; then f1_why="F1 alone: $blk_why"
  else
    f1_ref=$(stmt_lines "$w/out/F1-alone.block" F1)
    [ -n "$f1_ref" ] || f1_why="F1 alone: the report has no line for F1"
  fi
fi

# The forged libraries of the S rows: <copy> <library> <forge shape>
# <statement> <the parameter the walk stops at>. S1 to S8, S12 and S43 are copies
# of Stops.v, in which the empty functor G0 gets one sealed field with a body,
# so that RG has a field to state, and the statements below; S9 is a copy of
# Loop.v, in which the empty functor G gets the same; S10, S11 and S13 are
# copies of this test's Cyc.v and S14 of its Forged.v, forged by its
# forge.ml. The -o refusal of
# each forged copy must be its shape's stop, as in
# rocqchk_walk_stop_summary.sh and rocqchk_functor_loop_summary.sh, so that
# a change to the copy that changes the shape fails the row. For S10 and
# S11 that is the step bound, since the walk of the -o summary reads the
# identity applications round their cycle until it reaches that bound; the
# report's walk stops at the cycle itself.
forged='S1 Stops alias-cycle T.Stops.s1 T.Stops.Self.p
S2 Stops alias-two-cycle T.Stops.s2 T.Stops.Ping.p
S3 Stops implementation-cycle T.Stops.s3 T.Stops.Up.C.p
S4 Stops functor-implementation T.Stops.s4 T.Stops.NotF.p
S5 Stops with-functor T.Stops.s5 T.Stops.RW.ax
S6 Stops expression-arguments T.Stops.s6 T.Stops.RE.ax
S7 Stops path-chain T.Stops.s7 T.Stops.RC.ax
S8 Stops argument-chain T.Stops.s8 T.Stops.RG.q
S9 Loop functor-loop T.Loop.s9 T.Loop.R.Grow.q
S10 Cyc self-identity T.Cyc.s10 T.Cyc.R.p
S11 Cyc identity-cycle T.Cyc.s11 T.Cyc.Ping.p
S12 Stops argument-growth T.Stops.s6 T.Stops.RE.ax
S13 Cyc declared-alias-cycle T.Cyc.s13 T.Cyc.Rd.p
S14 Forged module-alias-delta T.Forged.s T.Forged.R.q
S43 Stops implementation-cycle T.Stops.s43 T.Stops.Up.C.p
S62 SealStop seal-stop T.SealStop.s62 T.SealStop.Na.Sub.c'

declare -A flib fshape fstmt fparam stop_fixed stop_re o_stop_re o_accepts
L=T.Stops
stop_fixed[S1]="the alias $L.Self := $L.Self, whose target it is already reading: the aliases form a cycle"
stop_fixed[S2]="the alias $L.Pong := $L.Ping, whose target it is already reading: the aliases form a cycle"
stop_fixed[S3]="the module $L.Up, whose implementation it needs while it reads it: the implementations form a cycle"
stop_fixed[S43]=${stop_fixed[S3]}
stop_fixed[S4]="the module $L.NotF, which is not a functor but is implemented by a functor or by a 'with' constraint"
stop_fixed[S5]="the application $L.RW, whose functor is a 'with' constraint"
stop_fixed[S6]="the application $L.RE := $L.Gexpr $L.A, whose arguments do not fit the parameters that the expression defining its functor binds"
steps_bound=', which would take it past 100000 steps, the most it takes for one summary'
stop_re[S7]="the application T\.Stops\.RC := T\.Stops\.Chain(\.M)+\.G T\.Stops\.Chain(\.M)+$steps_bound"
stop_re[S8]="the application T\.Stops\.RG := T\.Stops\.G( T\.Stops\.A){8} \.\.\. \([0-9]+ more\)$steps_bound"
stop_re[S12]="the application T\.Stops\.RE := T\.Stops\.Gexpr T\.Stops\.A(\.Sub)+$steps_bound"
stop_fixed[S9]="the application T.Loop.R.Grow := T.Loop.F T.Loop.A T.Loop.R.Loc, whose arguments do not fit the functor's parameters"
cycle_why='which an application reaches while it reads it: the implementations form a cycle'
stop_fixed[S10]="the module T.Cyc.R, $cycle_why"
stop_fixed[S11]="the module T.Cyc.Ping, $cycle_why"
stop_fixed[S13]="the alias T.Cyc.D.E := T.Cyc.D.E, whose target it is already reading: the aliases form a cycle"
o_stop_re[S10]="the application T\.Cyc\.R := T\.Cyc\.(Id T\.Cyc\.)?R$steps_bound"
o_stop_re[S11]="the application T\.Cyc\.(Ping|Pong) := T\.Cyc\.(Id T\.Cyc\.)?(Ping|Pong)$steps_bound"
# S13's cycle is an alias in a declared module's type; -o does not read a
# module the walk does not find from such a type, so it does not follow the
# alias into the cycle and prints a summary, where the statement report's
# walk follows it and stops.
o_accepts[S13]=1
# S14's forged resolver is followed only by the copy decision, which -o does
# not make; the statement report's resolution of R meets R again there.
stop_fixed[S14]="the module T.Forged.R, whose resolution it is already reading: the resolutions form a cycle"
o_accepts[S14]=1
stop_fixed[S62]="the module T.SealStop.Rs, $cycle_why"
o_stop_re[S62]="the application T\.SealStop\.Rs := T\.SealStop\.(Id T\.SealStop\.)?Rs$steps_bound"

sealed_field='Module Type SQ. Parameter q : unit. End SQ.'
mkdir "$w/Stops" "$w/Loop" "$w/Cyc" "$w/Forged" "$w/SealStop"
stops_why=
if ! [ -s misc/rocqchk-walk-stop/Stops.v ]; then
  stops_why="misc/rocqchk-walk-stop/Stops.v is missing or empty"
elif ! awk -v sq="$sealed_field" '
    $0 == "Module G0 (X : S) (Y : S). End G0." {
      print sq; print "Module G0 (X : S) (Y : S) : SQ. Definition q := tt. End G0."; n++; next }
    { print }
    END { exit n != 1 }' misc/rocqchk-walk-stop/Stops.v > "$w/Stops/Stops.v"; then
  stops_why="misc/rocqchk-walk-stop/Stops.v does not declare G0 once as this test expects"
else
  cat >> "$w/Stops/Stops.v" <<'EOF'

(* The statements of rows S1 to S8 and S43 of
   misc/statement_report_functor.sh; S12 states s6 too. W is S43's second
   name that leads into Up's cycle. *)
Definition s1 := Self.p.
Definition s2 := Ping.p.
Definition s3 := Up.C.p.
Definition s4 := NotF.p.
Definition s5 := RW.ax.
Definition s6 := RE.ax.
Definition s7 := RC.ax.
Definition s8 := RG.q.
Module W : HasC := Up.
Definition s43 : unit := (fun _ : unit => W.C.p) Up.C.p.
EOF
  $coqc -noinit -Q "$w/Stops" T "$w/Stops/Stops.v" > "$w/Stops/coqc.out" 2>&1 \
    || { stops_why="coqc refused the copy of Stops.v"; show "$w/Stops/coqc.out"; }
fi
loop_why=
if ! [ -s misc/rocqchk-functor-loop/Loop.v ]; then
  loop_why="misc/rocqchk-functor-loop/Loop.v is missing or empty"
elif ! awk -v sq="$sealed_field" '
    $0 == "Module G (X : S). End G." {
      print sq; print "Module G (X : S) : SQ. Definition q := tt. End G."; n++; next }
    { print }
    END { exit n != 1 }' misc/rocqchk-functor-loop/Loop.v > "$w/Loop/Loop.v"; then
  loop_why="misc/rocqchk-functor-loop/Loop.v does not declare G once as this test expects"
else
  printf '\n(* The statement of row S9 of misc/statement_report_functor.sh. *)\nDefinition s9 := R.Grow.q.\n' >> "$w/Loop/Loop.v"
  $coqc -noinit -Q "$w/Loop" T "$w/Loop/Loop.v" > "$w/Loop/coqc.out" 2>&1 \
    || { loop_why="coqc refused the copy of Loop.v"; show "$w/Loop/coqc.out"; }
fi
cyc_why=
if ! [ -s "$F/Cyc.v" ]; then
  cyc_why="the fixture $F/Cyc.v is missing or empty"
else
  cp "$F/Cyc.v" "$w/Cyc/"
  $coqc -noinit -Q "$w/Cyc" T "$w/Cyc/Cyc.v" > "$w/Cyc/coqc.out" 2>&1 \
    || { cyc_why="coqc refused $F/Cyc.v"; show "$w/Cyc/coqc.out"; }
fi
forged_why=
if ! [ -s "$F/Forged.v" ]; then
  forged_why="the fixture $F/Forged.v is missing or empty"
else
  cp "$F/Forged.v" "$w/Forged/"
  $coqc -Q "$w/Forged" T "$w/Forged/Forged.v" > "$w/Forged/coqc.out" 2>&1 \
    || { forged_why="coqc refused $F/Forged.v"; show "$w/Forged/coqc.out"; }
fi
sealstop_why=
if ! [ -s "$F/SealStop.v" ]; then
  sealstop_why="the fixture $F/SealStop.v is missing or empty"
else
  cp "$F/SealStop.v" "$w/SealStop/"
  $coqc -noinit -Q "$w/SealStop" T "$w/SealStop/SealStop.v" > "$w/SealStop/coqc.out" 2>&1 \
    || { sealstop_why="coqc refused $F/SealStop.v"; show "$w/SealStop/coqc.out"; }
fi

while read -r c lb shape st param; do
  flib[$c]=$lb; fshape[$c]=$shape; fstmt[$c]=$st; fparam[$c]=$param
  d=$w/$c
  mkdir "$d"
  case $lb in
    Stops) why=$stops_why; forge=misc/rocqchk-walk-stop/forge.ml; fargs=("$shape") ;;
    Loop) why=$loop_why; forge=misc/rocqchk-functor-loop/forge.ml; fargs=() ;;
    Forged) why=$forged_why; forge=$F/forge.ml; fargs=("$shape") ;;
    SealStop) why=$sealstop_why; forge=$F/forge.ml; fargs=("$shape") ;;
    *) why=$cyc_why; forge=$F/forge.ml; fargs=("$shape") ;;
  esac
  if [ -n "$why" ]; then broken[$c]=$why; continue; fi
  cp "$w/$lb/$lb.vo" "$d/"
  if ! ocaml "$forge" "${fargs[@]}" "$d/$lb.vo" > "$d/forge.out" 2>&1; then
    broken[$c]="$forge $shape failed"
    show "$d/forge.out"
    continue
  fi
  if [ -n "${o_accepts[$c]:-}" ]; then
    rco=0
    timeout 120 "$BIN"rocqchk -silent -o -Q "$d" T -admit "T.$lb" > "$w/out/$c.o-refusal" 2>&1 || rco=$?
    if [ "$rco" != 0 ] || ! grep -q 'CONTEXT SUMMARY' "$w/out/$c.o-refusal"; then
      broken[$c]="rocqchk -o did not accept the forged copy ($shape)"
    fi
  elif ! got=$(refusal "$w/out/$c.o-refusal" -Q "$d" T -admit "T.$lb"); then
    broken[$c]="rocqchk -o did not refuse the forged copy ($shape)"
  else
    re=${o_stop_re[$c]:-${stop_re[$c]:-}}
    if [ -n "$re" ]; then
      printf '%s\n' "$got" | grep -qxE -- "the walk of the module implementations stopped at $re\." \
        || broken[$c]="rocqchk -o refused the forged copy ($shape) with another stop"
    elif [ "$got" != "the walk of the module implementations stopped at ${stop_fixed[$c]}." ]; then
      broken[$c]="rocqchk -o refused the forged copy ($shape) with another stop"
    fi
    [ -z "${broken[$c]:-}" ] || printf '    | %s\n' "$got"
  fi
  [ -n "${broken[Rep]:-}" ] || cp "$lib/Rep.vo" "$d/"
done <<< "$forged"

# forged_lib <c> <fixture> <forge> <shape> [ok|init]: the library of rows
# that a forge rewrites: <fixture> copied as $w/<c>/<c>.v, compiled with
# -noinit as T.<c> (after a generated T.Ok, a library that defines one
# constant, with ok; with the init library, whose tactics its opaque proofs
# need, with init), then rewritten by the forge script <forge> with <shape>,
# or left as coqc wrote it where <shape> is -. A failure is kept as
# cycle_why[<c>], which each of the library's rows fails with.
forged_lib() {
  local c=$1 fixture=$2 forge=$3 shape=$4 opt=${5:-} v noinit=-noinit libs
  [ "$opt" != init ] || noinit=
  mkdir "$w/$c"
  if ! [ -s "$fixture" ]; then
    cycle_why[$c]="the fixture $fixture is missing or empty"
    return
  fi
  cp "$fixture" "$w/$c/$c.v"
  libs=("$w/$c/$c.v")
  if [ "$opt" = ok ]; then
    printf '%s\n' 'Inductive unit : Set := tt.' 'Definition ok := tt.' > "$w/$c/Ok.v"
    libs=("$w/$c/Ok.v" "${libs[@]}")
  fi
  : > "$w/$c/coqc.out"
  for v in "${libs[@]}"; do
    if ! $coqc $noinit -Q "$w/$c" T "$v" >> "$w/$c/coqc.out" 2>&1; then
      cycle_why[$c]="coqc refused $v"; show "$w/$c/coqc.out"
      return
    fi
  done
  if [ "$shape" != - ] && ! ocaml "$forge" "$shape" "$w/$c/$c.vo" > "$w/$c/forge.out" 2>&1; then
    cycle_why[$c]="$forge $shape failed"; show "$w/$c/forge.out"
  fi
}

# The libraries of rows S15 to S42, S44 to S61, Q1, W2, W2b, V7 and K1 to
# K3: Two.v, Three.v, Held.v, Follow.v, Growth.v, Typed.v, Resolve.v,
# Outer.v, Back.v, W2.v and C7.v, each forged by this test's forge.ml
# (shapes two, three, held, follow, growth, typed, resolve, outer, back, w2
# and c7), admitted beside T.Ok, checked with -norec. Growth is also one of
# D1's libraries, its statement s_ax and its parameter B.A.ax, as flib,
# fstmt and fparam give them for the S libraries. The libraries of rows K5
# to K7: Decl6.v as T.Decl6, T.Decl6w and T.Decl6wk, the latter two forged
# by this test's forge.ml (shapes decl6w and decl6wk). The library of row
# K8: CacheSeen.v, forged by this test's forge.ml (shape cacheseen); of row
# K8b: CacheSeen.v as T.CacheSeenA (shape cacheseen_acyclic). The library of
# row V8: ChainStop.v, forged by misc/rocqchk-walk-stop/forge.ml (shape
# alias-two-cycle). The libraries of rows V17 and V18: CopyArity.v and
# CopyArityParam.v, forged by this test's forge.ml (shapes copyarity and
# copyarity_param).
declare -A cycle_why
for c in Two Three Held Follow Growth Typed Resolve Outer Back W2 C7; do
  forged_lib "$c" "$F/$c.v" "$F/forge.ml" "${c,,}" ok
done
flib[Growth]=Growth; fstmt[Growth]=T.Growth.s_ax; fparam[Growth]=T.Growth.B.A.ax
[ -z "${cycle_why[Growth]:-}" ] || broken[Growth]=${cycle_why[Growth]}
forged_lib Decl6 "$F/Decl6.v" "$F/forge.ml" -
forged_lib Decl6w "$F/Decl6.v" "$F/forge.ml" decl6w
forged_lib Decl6wk "$F/Decl6.v" "$F/forge.ml" decl6wk
forged_lib CacheSeen "$F/CacheSeen.v" "$F/forge.ml" cacheseen
forged_lib CacheSeenA "$F/CacheSeen.v" "$F/forge.ml" cacheseen_acyclic
forged_lib ChainStop "$F/ChainStop.v" misc/rocqchk-walk-stop/forge.ml alias-two-cycle
forged_lib Active "$F/Active.v" "$F/forge.ml" active
forged_lib ActiveSealed "$F/ActiveSealed.v" "$F/forge.ml" active
forged_lib IdCycle "$F/IdCycle.v" "$F/forge.ml" idcycle
forged_lib CopyArity "$F/CopyArity.v" "$F/forge.ml" copyarity
forged_lib CopyArityParam "$F/CopyArityParam.v" "$F/forge.ml" copyarity_param
forged_lib MemoLeCycle "$F/MemoLeCycle.v" "$F/forge.ml" memo-le-cycle
forged_lib G_cyc_11 "$F/G_cyc_11.v" "$F/forge.ml" memo-le-cycle
forged_lib G_cyc_12 "$F/G_cyc_12.v" "$F/forge.ml" memo-le-cycle
forged_lib G_cyc_21 "$F/G_cyc_21.v" "$F/forge.ml" memo-le-cycle
forged_lib G_cyc_22 "$F/G_cyc_22.v" "$F/forge.ml" memo-le-cycle
forged_lib MemoSeen "$F/MemoSeen.v" "$F/forge.ml" memo-seen
forged_lib MemoTaintLe "$F/MemoTaintLe.v" "$F/forge.ml" memo-taint-le
forged_lib MemoTaintTi "$F/MemoTaintTi.v" "$F/forge.ml" c7
forged_lib NoneStack "$F/NoneStack.v" "$F/forge.ml" none-stack
forged_lib MemoCycT "$F/MemoCycT.v" "$F/forge.ml" memo-le-cycle
forged_lib MemoCycU "$F/MemoCycU.v" "$F/forge.ml" memo-le-cycle
forged_lib IdChain66 "$F/IdChain66.v" "$F/forge.ml" - init
forged_lib DupImpl "$F/DupImpl.v" "$F/forge.ml" dup-label init
forged_lib SealCyc "$F/SealCyc.v" "$F/forge.ml" self-identity
forged_lib SealFb "$F/SealFb.v" "$F/forge.ml" declared-no-g
forged_lib SealStopIn "$F/SealStopIn.v" "$F/forge.ml" seal-stop
forged_lib SealFbO "$F/SealFbO.v" "$F/forge.ml" declared-no-g init
forged_lib SealStopId "$F/SealStopId.v" "$F/forge.ml" seal-stop
forged_lib RefText "$F/RefText.v" "$F/forge.ml" refused-parent

# Statement-table inputs: the source shape of rows Y1 to Y6, forged by
# this test's two shape. Each library has its own directory and checked T.Ok.
deep_table_source() {
  local depth=$1 i
  echo 'Inductive unit : Set := tt.'
  echo 'Module Type FT. Parameter p : unit. End FT.'
  echo 'Module Type ST. Parameter q : unit. End ST.'
  echo 'Module Z : FT. Definition p := tt. End Z.'
  echo 'Module Tm. Definition p := tt. End Tm.'
  printf 'Module Ou.'
  for ((i = 2; i <= depth; i++)); do printf ' Module a%d.' "$i"; done
  printf ' Definition x := tt.'
  for ((i = depth; i >= 2; i--)); do printf ' End a%d.' "$i"; done
  echo ' End Ou.'
  echo 'Module M. Module Id2 (X : FT) : FT := X. End M.'
  echo 'Module N. Module FF (Y : FT). Definition q := tt. Module a1 := Ou. End FF. End N.'
  echo 'Module P := M.Id2 Tm.'
  echo 'Module Q := N.FF Z.'
  echo 'Definition sp := P.p.'
  echo 'Definition sq := Q.q.'
  printf 'Definition sd := Q.a1'
  for ((i = 2; i <= depth; i++)); do printf '.a%d' "$i"; done
  echo '.x.'
  echo 'Definition c := tt.'
}
for depth in 8 12 16 20 24; do
  deep_table_source "$depth" > "$w/Deep$depth.v"
  forged_lib "Deep$depth" "$w/Deep$depth.v" "$F/forge.ml" two ok
done
# The chain of row S63.
chain_source() {
  local i
  echo 'Inductive unit : Set := tt.'
  echo 'Module Type FT. Parameter p : unit. End FT.'
  echo 'Module Type ST. Parameter q : unit. End ST.'
  echo 'Module Z : FT. Definition p := tt. End Z.'
  for ((i = 1; i <= $1; i++)); do
    echo "Module X$i. Module FF (Y : FT) : ST. Definition q := tt. End FF. End X$i."
  done
  for ((i = 1; i <= $1; i++)); do echo "Module R$i := X$i.FF Z."; done
  echo 'Definition s := R1.q.'
  echo 'Definition c := tt.'
}
chain_source 10000 > "$w/Chain.v"
forged_lib Chain "$w/Chain.v" "$F/forge.ml" chain ok
forged_lib TableContext "$F/TableContext.v" "$F/forge.ml" decl6wk
forged_lib TableDiagnostic "$F/TableDiagnostic.v" "$F/forge.ml" cacheseen_acyclic
forged_lib TableReplay "$F/TableReplay.v" "$F/forge.ml" c7
forged_lib TableActive "$F/TableActive.v" "$F/forge.ml" active
forged_lib TableHeld "$F/TableHeld.v" "$F/forge.ml" three_held
forged_lib TableReject "$F/TableReject.v" "$F/forge.ml" table_reject

# The B rows' libraries, which coqc writes with -noinit. B1 to B3: the
# chain generator of rocqchk_application_bound_summary.sh, F0 to F<n> each
# applying the one before in its module N and R := F<n> A, with a field q
# through the chain, so that R.q reaches F0's axiom at R.N...N (n times N).
# B4 to B6: G0 holds the axiom, each G<i> (X : E) : E := G<i-1> X, and
# R := G<n> A; the walk of R costs 1 + 1 steps for each functor it resolves
# (rocqchk_application_bound_summary.sh: one, and one per name after the
# library), so 2(n + 1), and one more when one link is declared in a module
# M and named M.G1. B4: n = 49998 with that link, 99999 steps; B5: n = 49999,
# 100000; B6: n = 49999 with that link, 100001. The test reads the count from
# the walk line, and does not rest on this sum.
chain() {
  echo 'Inductive False : Prop := .'
  echo 'Inductive unit : Set := tt.'
  echo 'Module Type E. Parameter q : unit. End E.'
  echo 'Module A : E. Definition q := tt. End A.'
  echo 'Module F0 (X : E) : E. Axiom hidden : unit. Definition q := hidden. End F0.'
  seq 1 "$1" | awk '{ print "Module F" $1 " (X : E) : E. Module N := F" ($1 - 1) " X. Definition q := N.q. End F" $1 "." }'
  echo "Module R := F$1 A."
  echo 'Definition b := R.q.'
}
gchain() { # <n> <1: G1 is declared in a module M>
  echo 'Inductive unit : Set := tt.'
  echo 'Module Type E. Parameter q : unit. End E.'
  echo 'Module A : E. Definition q := tt. End A.'
  echo 'Module G0 (X : E) : E. Axiom hidden : unit. Definition q := hidden. End G0.'
  if [ "$2" = 1 ]; then
    echo 'Module M. Module G1 (X : E) : E := G0 X. End M.'
    echo 'Module G2 (X : E) : E := M.G1 X.'
    seq 3 "$1" | awk '{ print "Module G" $1 " (X : E) : E := G" ($1 - 1) " X." }'
  else
    seq 1 "$1" | awk '{ print "Module G" $1 " (X : E) : E := G" ($1 - 1) " X." }'
  fi
  echo "Module R := G$1 A."
  echo 'Definition b := R.q.'
}
for b in 'B1 chain 62' 'B2 chain 63' 'B3 chain 64' 'B4 gchain 49998 1' 'B5 gchain 49999 0' 'B6 gchain 49999 1'; do
  set -- $b
  c=$1; shift
  mkdir "$w/$c"
  "$@" > "$w/$c/$c.v"
  flib[$c]=$c; fstmt[$c]=T.$c.b
  $coqc -noinit -Q "$w/$c" T "$w/$c/$c.v" > "$w/$c/coqc.out" 2>&1 \
    || { broken[$c]="coqc refused the generated $c.v"; show "$w/$c/coqc.out"; }
done
n64=$(printf '.N%.0s' $(seq 64))
fparam[B3]=T.B3.R$n64.q
fparam[B6]=T.B6.R.q
b3_stop="the application T.B3.R$n64 := T.B3.F0 T.B3.A, which is read inside 64 nested applications, the most it reads"
b6_stop_re="stop: the application T\.B6\.R := T\.B6\.(M\.)?G[0-9]+ T\.B6\.A$steps_bound\|[0-9]+"

# C35's library: B5's chain, n = 9100, with each G<i> declared in the
# module M1.M2.M3.M4.M5.M6.M7.M8.M9, so that each costs 1 + 10 steps, and
# the sealed alias Rq : E := R. The walk of R stops at the step bound, and
# the earlier reading of Rq, which reads R's application, gives up past
# that bound too (checker/check_closure.ml): its 9091st read takes it to
# 100001 steps. C39 adds Rq39, a sealed alias of R whose type EP gives q a
# type that rests on the axiom ax0.
c35() {
  local i
  echo 'Inductive unit : Set := tt.'
  echo 'Module Type E. Parameter q : unit. End E.'
  echo 'Module A : E. Definition q := tt. End A.'
  for i in $(seq 1 9); do echo "Module M$i."; done
  echo 'Module G0 (X : E) : E. Axiom hidden : unit. Definition q := hidden. End G0.'
  seq 1 9100 | awk '{ print "Module G" $1 " (X : E) : E := G" ($1 - 1) " X." }'
  for i in $(seq 9 -1 1); do echo "End M$i."; done
  echo 'Module R := M1.M2.M3.M4.M5.M6.M7.M8.M9.G9100 A.'
  echo 'Module Rq : E := R.'
  echo 'Definition b := Rq.q.'
  echo 'Axiom ax0 : unit.'
  echo 'Module Type EP. Parameter q : (fun _ : unit => unit) ax0. End EP.'
  echo 'Module Rq39 : EP := R.'
  echo 'Definition b39 : unit := Rq39.q.'
}
# C37's library: G0 (X : E) : E := B0, B0 holding the axiom hidden, and
# 316 functors G<i> (X : E) : E := G<i-1> X at the library's top, applied
# to A, a structure 315 modules deep. The earlier reading of R costs 2
# steps for each of its 317 reads, 634 in all, and reads through to B0;
# charged the argument's path, 317 each, they would come to 100489.
c37() {
  echo 'Inductive unit : Set := tt.'
  echo 'Module Type E. Parameter q : unit. End E.'
  echo 'Module B0 : E. Axiom hidden : unit. Definition q := hidden. End B0.'
  seq 1 315 | awk '{ printf "Module N%d. ", $1 } END { print "" }'
  echo 'Module A : E. Definition q := tt. End A.'
  seq 315 -1 1 | awk '{ printf "End N%d. ", $1 } END { print "" }'
  echo 'Module G0 (X : E) : E := B0.'
  seq 1 316 | awk '{ print "Module G" $1 " (X : E) : E := G" ($1 - 1) " X." }'
  echo "Module R := G316 $(seq 1 315 | awk '{ printf "N%d.", $1 }')A."
  echo 'Definition b := R.q.'
}
# C38's library: two chains joined by an identity functor, R := F158 A1 and
# A1 := H158 B0, each F<i> (X : E) : E := F<i-1> X, F0 (X : E) := X, and the
# H chain the same, all declared 315 modules deep, so that each read costs
# 317 steps: 159 reads, 50403 steps, for each chain, which the count of the
# earlier reading restarts at A1, a read that takes no arguments.
c38() {
  local d
  d=$(seq 1 315 | awk '{ printf "N%d.", $1 }')
  echo 'Inductive unit : Set := tt.'
  echo 'Module Type E. Parameter q : unit. End E.'
  echo 'Module B0 : E. Axiom hidden : unit. Definition q := hidden. End B0.'
  seq 1 315 | awk '{ printf "Module N%d. ", $1 } END { print "" }'
  echo 'Module F0 (X : E) := X.'
  seq 1 158 | awk '{ print "Module F" $1 " (X : E) : E := F" ($1 - 1) " X." }'
  echo 'Module H0 (X : E) := X.'
  seq 1 158 | awk '{ print "Module H" $1 " (X : E) : E := H" ($1 - 1) " X." }'
  seq 315 -1 1 | awk '{ printf "End N%d. ", $1 } END { print "" }'
  echo "Module A1 := ${d}H158 B0."
  echo "Module R := ${d}F158 A1."
  echo 'Definition b := R.q.'
}
# C97's library: C35's chain, n = 9100, in M1.M2.M3.M4.M5.M6.M7.M8.M9,
# with G0 to G2000 declared in its module P0, G0 (X : E) : E := B0 as in
# C37, B0 holding the axiom hidden, and G2001 applying P.G2000 through the
# alias P := P0. The earlier reading of Rq reads R's application: G9100 to
# G2001, 7100 reads of 11 steps, 78100, then the reads of P.G2000 down, 12
# steps each, the 1826th of which takes it to 100012, so it gives up before
# G0, as on C35. The first read of P.G2000 computes P's fields, a
# computation of its own whose one read takes no arguments and counts from
# 0; the reads around it go on from 78100 once it ends
# ([Earlier.reading_fields] gives the count back), and were they to go on
# from 0, the 2001 reads of P's would come to 24012 and read through G0 to
# B0, whose axiom the verdict would then name.
c97() {
  local i
  echo 'Inductive unit : Set := tt.'
  echo 'Module Type E. Parameter q : unit. End E.'
  echo 'Module A : E. Definition q := tt. End A.'
  echo 'Module B0 : E. Axiom hidden : unit. Definition q := hidden. End B0.'
  for i in $(seq 1 9); do echo "Module M$i."; done
  echo 'Module P0.'
  echo 'Module G0 (X : E) : E := B0.'
  seq 1 2000 | awk '{ print "Module G" $1 " (X : E) : E := G" ($1 - 1) " X." }'
  echo 'End P0.'
  echo 'Module P := P0.'
  echo 'Module G2001 (X : E) : E := P.G2000 X.'
  seq 2002 9100 | awk '{ print "Module G" $1 " (X : E) : E := G" ($1 - 1) " X." }'
  for i in $(seq 9 -1 1); do echo "End M$i."; done
  echo 'Module R := M1.M2.M3.M4.M5.M6.M7.M8.M9.G9100 A.'
  echo 'Module Rq : E := R.'
  echo 'Definition b := Rq.q.'
}
for l in C35 C37 C38 C97; do
  mkdir "$w/$l"
  "${l,,}" > "$w/$l/$l.v"
  $coqc -noinit -Q "$w/$l" T "$w/$l/$l.v" > "$w/$l/coqc.out" 2>&1 \
    || { broken[$l]="coqc refused the generated $l.v"; show "$w/$l/coqc.out"; }
done
# The axiom each row that cb_row runs permits.
declare -A cb_permit=([C31]=T.B5.R.q [C32]=T.B4.R.q [C35]=T.C35.Rq.q [C37]=T.C37.R.q
  [C38]=T.C38.R.q [C39]=T.C35.Rq39.q [C97]=T.C97.Rq.q)

# E2's library, with FTh's body forged.
mkdir "$w/E2"
if ! [ -s "$F/Emp.v" ] || ! [ -s "$F/forge.ml" ]; then
  broken[E2]="the fixture $F/Emp.v or $F/forge.ml is missing or empty"
else
  cp "$F/Emp.v" "$w/E2/"
  if ! $coqc -Q "$w/E2" T "$w/E2/Emp.v" > "$w/E2/coqc.out" 2>&1; then
    broken[E2]="coqc refused $F/Emp.v"; show "$w/E2/coqc.out"
  elif ! ocaml "$F/forge.ml" empty-body "$w/E2/Emp.vo" > "$w/E2/forge.out" 2>&1; then
    broken[E2]="$F/forge.ml failed"; show "$w/E2/forge.out"
  fi
fi

# X1's library: each F<i> applies F<i-1> twice, so R.q's closure holds 2^40
# distinct applications, each read within the bounds.
mkdir "$w/X1"
{
  echo 'Module Type E. Parameter q : nat. End E.'
  echo 'Module A : E. Definition q := 0. End A.'
  echo 'Module F0 (X : E) : E. Axiom hidden : nat. Definition q := hidden. End F0.'
  seq 1 40 | awk '{ p = $1 - 1; print "Module F" $1 " (X : E) : E. Module N0 := F" p " X. Module N1 := F" p " X. Definition q := N0.q + N1.q. End F" $1 "." }'
  echo 'Module R := F40 A.'
  echo 'Definition x := R.q.'
} > "$w/X1/X1.v"
$coqc -Q "$w/X1" T "$w/X1/X1.v" > "$w/X1/coqc.out" 2>&1 \
  || { broken[X1]="coqc refused the generated X1.v"; show "$w/X1/coqc.out"; }

# ------------------------------------------------------- -compare on the F and U4 to U9 rows

# One challenge tree and one answer tree, both bound to T: the libraries of
# $cflibs, compiled once, and Thm.v, with one theorem thm_<id> : nat per row
# that compared names, Admitted in the challenge and proved by the row's
# statement in the answer. A nat theorem reaches no eq, so its closure is
# the statement's. Run 1 checks every library; run 2 pre-checks T.Lib, for
# F33. Each run's config names every theorem of Thm.v: a nat declaration
# that the answer proves and the config does not name is a changed
# declaration (checker/check_compare.ml), which fails every theorem of the
# run. $cflibs is $flibs but DupLabel, a library whose module types list
# one label twice, an object and a module: the comparator finds a
# signature's field by label alone (checker/check_compare.ml,
# dispatch://BET-2179,
# eq_structure's List.assoc_opt l b2), so it would refuse that library and
# every theorem of the run with it.
cflibs=" $flibs "
cflibs=${cflibs// DupLabel / }
declare -A cmp_run_why
cmp_broken=
cmp_setup() {
  local l id j c=$w/cmp/challenge a=$w/cmp/answer prelude psha pre lsha= s files files2 thms=
  local all=() nolib=()
  for l in $cflibs; do
    if [ -n "${broken[$l]:-}" ]; then cmp_broken="no -compare run: ${broken[$l]}"; return; fi
    all+=("T.$l")
    [ "$l" = Lib ] || nolib+=("T.$l")
  done
  command -v python3 > /dev/null || { cmp_broken="no python3 to read the -compare verdict file"; return; }
  mkdir -p "$c" "$a"
  cp "$lib"/*.vo "$c/"
  cp "$lib"/*.vo "$a/"
  rm -f "$c/DupLabel.vo" "$a/DupLabel.vo"
  echo "Require ${nolib[*]}." > "$c/Thm.v"
  cp "$c/Thm.v" "$a/Thm.v"
  for id in "${order[@]}"; do
    compared "$id" || continue
    printf 'Lemma thm_%s : nat.\nAdmitted.\n' "$id" >> "$c/Thm.v"
    printf 'Lemma thm_%s : nat.\nProof. exact %s. Qed.\n' "$id" "${t_stmt[$id]}" >> "$a/Thm.v"
    thms="${thms:+$thms, }{\"name\": \"T.Thm.thm_$id\"}"
  done
  if ! $coqc -Q "$c" T "$c/Thm.v" > "$w/cmp/challenge.out" 2>&1; then
    cmp_broken="coqc refused the challenge's Thm.v"; show "$w/cmp/challenge.out"; return
  fi
  if ! $coqc -Q "$a" T "$a/Thm.v" > "$w/cmp/answer.out" 2>&1; then
    cmp_broken="coqc refused the answer's Thm.v"; show "$w/cmp/answer.out"; return
  fi
  prelude=$(prelude_vo) || { cmp_broken="no Prelude.vo under rocq -where"; return; }
  psha=$(sha_of "$prelude") || { cmp_broken="rocqchk -sha256 gave no digest"; return; }
  pre="{\"library\": \"Corelib.Init.Prelude\", \"sha256\": \"$psha\"}"
  files=; files2=
  for l in $cflibs Thm; do
    s=$(sha_of "$c/$l.vo") || { cmp_broken="rocqchk -sha256 gave no digest"; return; }
    files="${files:+$files, }{\"path\": \"$l.vo\", \"sha256\": \"$s\"}"
    if [ "$l" = Lib ]; then lsha=$s; else files2="${files2:+$files2, }{\"path\": \"$l.vo\", \"sha256\": \"$s\"}"; fi
  done
  config "$thms" '' "$pre" "$files" > "$w/cmp/cfg1.json"
  config "$thms" '' "$pre, {\"library\": \"T.Lib\", \"sha256\": \"$lsha\"}" "$files2" > "$w/cmp/cfg2.json"
  [ -n "$thms" ] || { cmp_broken="the table has no row for -compare"; return; }
  for j in 1 2; do
    chk "$w/cmp/run1.j$j" 60 -j "$j" -Q "$a" T -compare "$w/cmp/cfg1.json" -challenge "$c" \
      -compare-out "$w/cmp/v1.j$j.json" "${all[@]}" T.Thm
    if [ "$rc" != 0 ]; then
      cmp_run_why[1.$j]="rocqchk -compare (T.Lib checked) at -j $j exited with $rc"
      show "$w/cmp/run1.j$j"
    fi
    chk "$w/cmp/run2.j$j" 60 -j "$j" -Q "$a" T -compare "$w/cmp/cfg2.json" -challenge "$c" \
      -compare-out "$w/cmp/v2.j$j.json" "${nolib[@]}" T.Thm
    if [ "$rc" != 0 ]; then
      cmp_run_why[2.$j]="rocqchk -compare (T.Lib pre-checked) at -j $j exited with $rc"
      show "$w/cmp/run2.j$j"
    fi
  done
}
cmp_setup

# cmp_lookup <id> <width>: sets cmp_v, cmp_reason, cmp_ax and cmp_fl from
# the verdict of thm_<id>, or cmp_why.
cmp_lookup() {
  local run=1 file line
  [ "$1" != F33 ] || run=2
  file=$w/cmp/v$run.j$2.json
  cmp_why=; cmp_v=-; cmp_reason=-; cmp_ax=-; cmp_fl=-
  if [ -n "$cmp_broken" ]; then cmp_why=$cmp_broken
  elif [ -n "${cmp_run_why[$run.$2]:-}" ]; then cmp_why=${cmp_run_why[$run.$2]}
  elif ! [ -s "$file" ]; then cmp_why="rocqchk -compare at -j $2 wrote no verdict file"
  elif ! line=$(verdict_line "$file" "T.Thm.thm_$1"); then
    cmp_why="the -compare verdict file at -j $2 has no single record of T.Thm.thm_$1"
  else
    IFS=$'\t' read -r cmp_v cmp_reason cmp_ax cmp_fl <<< "$line"
  fi
}

# cmp_reason_of <axioms> <flags>: the reason -compare gives with no permitted
# axiom and no tolerated flag (checker/check_compare.ml, run): the first
# axiom by name, else the first flag; - when both are -.
cmp_reason_of() {
  local first
  if [ "$1" != - ]; then echo "the axiom ${1%%,*} is not permitted"
  elif [ "$2" != - ]; then first=${2%%,*}; echo "the relaxed typing flag ${first%%:*} on ${first#*:} is not tolerated"
  else echo -
  fi
}

# ------------------------------------------------------- the rows

# report_at <id> <width> <expected axioms> <expected flags> <rocqchk
# argument>...: rocqchk -j <width> with those arguments, under timeout 60,
# into $w/out/<id>.j<width>, which it sets out to, and the row's report
# checks at that width. Sets r to the first check that fails, the exit
# status, then the block (block_of) and the request's lines in it
# (check_stmt), or to nothing; and got_ax and got_fl to the sets the block
# gives the request, - when there is no block. Returns 1 when the output
# has no single block.
report_at() {
  local id=$1 j=$2 eax=$3 efl=$4
  shift 4
  out=$w/out/$id.j$j
  chk "$out" 60 -j "$j" "$@"
  r=; got_ax=-; got_fl=-
  [ "$rc" = 0 ] || r="rocqchk exited with $rc"
  if block_of "$out"; then
    check_stmt "$out.block" "$id" "$eax" "$efl"
    r=${r:-$cs_why}
  else
    r=${r:-$blk_why}
    return 1
  fi
}

# end_row <id> <why>: the row passes when <why> is empty and its blocks at
# -j 1 and -j 2 are the same, byte for byte; else it fails with <why>, or
# with that difference.
end_row() {
  local why=$2
  if [ -z "$why" ] && ! cmp -s "$w/out/$1.j1.block" "$w/out/$1.j2.block"; then
    why="the blocks at -j 1 and -j 2 differ"
  fi
  if [ -z "$why" ]; then pass_row "$1"; else fail_row "$1" "$why"; fi
}

# report_row <id>: an F row, U3 to U9 or E1.
report_row() {
  local id=$1 spec=${t_lib[$1]} stmt=${t_stmt[$1]} eax efl libs l j r why= out pa_r= pa_note= cmp_note
  local rargs=() dargs=() wpath= wwant= wgot wnote
  if [ -n "${walk_pin[$id]:-}" ]; then
    wpath=${walk_pin[$id]%% *}; wwant=${walk_pin[$id]#* }; dargs=(-d statement-report-walk)
  fi
  [ -z "${app_pin[$id]:-}${rsame_pin[$id]:-}" ] || dargs=(-d statement-report-walk)
  eax=$(norm "${t_ax[$id]}"); efl=$(norm "${t_fl[$id]}")
  case $spec in
    Use) libs='Lib Use'; rargs=(-Q "$lib" T T.Use) ;;
    Use/norec) libs='Lib Use'; rargs=(-Q "$lib" T -norec T.Lib -norec T.Use) ;;
    Use/admit) libs='Lib Use'; rargs=(-Q "$lib" T -admit T.Lib -norec T.Use) ;;
    *)
      case " $flibs " in
        *" $spec "*) libs=$spec; rargs=(-Q "$lib" T -norec "T.$spec") ;;
        *) fail_row "$id" "the table names no library this test builds: $spec"; return ;;
      esac ;;
  esac
  for l in $libs; do
    if [ -n "${broken[$l]:-}" ]; then fail_row "$id" "${broken[$l]}"; return; fi
  done
  printf '%s %s -\n' "$id" "$stmt" > "$w/req/$id"
  if [ "$id" != E1 ]; then
    pa_lookup "$stmt"
    pa_r=$(pa_check "$eax" "$efl" "the table")
    pa_note="; print-assumptions $pa_ax | $pa_fl (${pa_r:-equal to the table})"
    if ! pa_required "$id"; then
      if [ -z "${pa_pin[$id]:-}" ]; then pa_r="no answer of Print Assumptions is pinned for $id"
      else pa_r=$(pa_check "$(norm "${pa_pin[$id]%|*}")" "$(norm "${pa_pin[$id]#*|}")" "the pinned answer")
        [ -n "$pa_r" ] || pa_r=$(pa_bar "$id" "$eax" "$efl" "${pa_pin[$id]}" "the table")
      fi
    fi
    [ -z "$pa_r" ] || why=$pa_r
  fi
  for j in 1 2; do
    chk_env=
    [ "$id" != E1 ] || chk_env=COQ_TEST_SUITE_STATEMENT_REPORT_UNREADABLE=T.Rep.FThOZ.q
    report_at "$id" "$j" "$eax" "$efl" "${dargs[@]}" -statement-report "$w/req/$id" "${rargs[@]}"
    chk_env=
    if [ "$id" = E1 ] && ! grep -qF 'Statement report: the opaque body of T.Rep.FThOZ.q could not be read' "$out"; then
      r=${r:-"no warning names the opaque body of T.Rep.FThOZ.q"}
    fi
    cmp_note=
    if [ "$id" = F32 ]; then cmp_note="; compare none (-norec has no -compare form)"
    elif [ "$id" = F645 ] || [ "$id" = F646 ]; then cmp_note="; compare none (no -compare run reads DupLabel.v)"
    elif compared "$id"; then
      cmp_lookup "$id" "$j"
      if [ -n "$cmp_why" ]; then r=${r:-$cmp_why}
      elif [ "$cmp_ax" != "$got_ax" ] || [ "$cmp_fl" != "$got_fl" ]; then
        r=${r:-"-compare records $cmp_ax | $cmp_fl, the report $got_ax | $got_fl"}
      elif { [ "$got_ax|$got_fl" = '-|-' ] && [ "$cmp_v" != pass ]; } || { [ "$got_ax|$got_fl" != '-|-' ] && [ "$cmp_v" != fail ]; }; then
        r=${r:-"-compare says $cmp_v for $cmp_ax | $cmp_fl"}
      elif [ "$cmp_reason" != "$(cmp_reason_of "$got_ax" "$got_fl")" ]; then
        r=${r:-"-compare gives the reason: $cmp_reason"}
      fi
      cmp_note="; compare $cmp_v $cmp_ax | $cmp_fl"
    fi
    wnote=
    if [ -n "$wpath" ]; then
      wgot=$(walk_answers "$out" "$wpath" | LC_ALL=C sort -u | paste -sd ';' -)
      wgot=${wgot:--}
      [ "$wgot" = "$wwant" ] || r=${r:-"the walk line of $wpath gives $wgot, not $wwant"}
      wnote="; walk $wpath $wgot"
    fi
    if [ -n "${app_pin[$id]:-}" ]; then
      grep -qxF -- "$app_prefix${app_pin[$id]}" "$out" \
        || r=${r:-"no application line reads: ${app_pin[$id]}"}
      wnote="$wnote; application line ${app_pin[$id]%%:*}"
    fi
    if [ -n "${rsame_pin[$id]:-}" ]; then
      wgot=$(rsame_why "$out" "$stmt" "${rsame_pin[$id]}")
      [ -z "$wgot" ] || r=${r:-$wgot}
      wnote="$wnote; r-same $(rsame_lines "$out" "$stmt" | paste -sd ';' -); base $(first_base "$out")"
    fi
    if [ -z "$r" ] && [ -z "$pa_r" ]; then v=pass; else v=fail; fi
    echo "names $id -j$j: $v; exit $rc; report $got_ax | $got_fl$pa_note$cmp_note$wnote"
    [ -z "$r" ] || { why="${why:+$why; }-j $j: $r"; show "$out"; }
  done
  end_row "$id" "$why"
}

# s_row <id>: a forged library's statement beside F1's.
s_row() {
  local id=$1 c=${t_lib[$1]} stmt=${t_stmt[$1]} eax efl j r why= out stops f1
  eax=$(norm "${t_ax[$id]}"); efl=$(norm "${t_fl[$id]}")
  if [ -z "${flib[$c]:-}" ] || [ "${flib[$c]}" = "$c" ]; then fail_row "$id" "no forged library $c"; return; fi
  if [ -n "${broken[$c]:-}" ]; then fail_row "$id" "${broken[$c]}"; return; fi
  if [ -n "$f1_why" ]; then fail_row "$id" "$f1_why"; return; fi
  printf '%s %s -\nF1 T.Rep.f1 -\n' "$id" "$stmt" > "$w/req/$id"
  for j in 1 2; do
    if report_at "$id" "$j" "$eax" "$efl" -d statement-report-walk -statement-report "$w/req/$id" \
        -Q "$w/$c" T -admit "T.${flib[$c]}" -norec T.Rep; then
      f1=$(stmt_lines "$out.block" F1)
      [ "$f1" = "$f1_ref" ] || r=${r:-"F1's lines differ from those of F1 alone"}
    fi
    stops=$(walk_stops "$out")
    if [ -n "${stop_re[$c]:-}" ]; then
      printf '%s\n' "$stops" | grep -qxE -- "${stop_re[$c]}" || r=${r:-"no walk line stops at the step bound as ${fshape[$c]} does"}
    else
      printf '%s\n' "$stops" | grep -qxF -- "${stop_fixed[$c]}" || r=${r:-"no walk line stops at: ${stop_fixed[$c]}"}
    fi
    if [ -z "$r" ]; then v=pass; else v=fail; fi
    # A stop text longer than 3000 characters, such as S12's, whose
    # argument is a path of tens of thousands of labels, is cut here.
    echo "names $id -j$j: $v; exit $rc; report $got_ax | $got_fl; walk stops $(printf '%s\n' "$stops" |
      awk 'length($0) > 3000 { $0 = substr($0, 1, 3000) "... (" length($0) " characters)" } 1' | paste -sd ';' -)"
    [ -z "$r" ] || { why="${why:+$why; }-j $j: $r"; show "$out"; }
  done
  end_row "$id" "$why"
}

# requests <id> <library>: the row's statements in one request file,
# $w/req/<id>, in table order, a repeated statement's request named
# <statement><k>. Sets req_names to the request names, req_stmts to the
# statement of each, and req_first to the statements, each once.
requests() {
  local s n
  local -A seen=()
  req_names=(); req_stmts=(); req_first=()
  : > "$w/req/$1"
  for s in ${t_stmt[$1]//,/ }; do
    seen[$s]=$(( ${seen[$s]:-0} + 1 ))
    n=$s
    if [ "${seen[$s]}" = 1 ]; then req_first+=("$s"); else n=$s${seen[$s]}; fi
    printf '%s T.%s.%s -\n' "$n" "$2" "$s" >> "$w/req/$1"
    req_names+=("$n"); req_stmts+=("$s")
  done
}

# run_mode <out> <run> <rocqchk argument>...: one of the four runs of a
# request file, j1 and j2 at -j 1 and -j 2 under -d statement-report-walk,
# n1 at -j 1 without it, o at -j 2 with -o, each under timeout 60. Sets rc,
# and label to the run's name.
run_mode() {
  local out=$1 run=$2
  shift 2
  case $run in
    j1) label=-j1; chk "$out" 60 -j 1 -d statement-report-walk "$@" ;;
    j2) label=-j2; chk "$out" 60 -j 2 -d statement-report-walk "$@" ;;
    n1) label='-j1 without -d'; chk "$out" 60 -j 1 "$@" ;;
    o) label='-j2 -o'; chk "$out" 60 -j 2 -o "$@" ;;
  esac
}

# block_check <id> <run> <out> [<lines>]: the one report block of <out>,
# each request's sets those expected_ax and expected_fl give (one set for
# every request, or one for each), each request's lines those the function
# <lines>, if named, gives for the request and its statement, and the block
# the same as the -j1 run's. Sets got to the sets each request gets, and r,
# unless it is set, to the first check that fails.
block_check() {
  local id=$1 run=$2 out=$3 lines=${4:-} i n eax efl want
  got=
  if ! block_of "$out"; then r=${r:-$blk_why}; return; fi
  for i in "${!req_names[@]}"; do
    n=${req_names[$i]}
    eax=${expected_ax[0]}; [ "${#expected_ax[@]}" = 1 ] || eax=${expected_ax[$i]}
    efl=${expected_fl[0]}; [ "${#expected_fl[@]}" = 1 ] || efl=${expected_fl[$i]}
    check_stmt "$out.block" "$n" "$(norm "$eax")" "$(norm "$efl")"
    r=${r:-$cs_why}
    if [ -n "$lines" ]; then
      want=$("$lines" "$n" "${req_stmts[$i]}")
      [ "$(stmt_lines "$out.block" "$n")" = "$want" ] \
        || r=${r:-"the lines of $n are not: $(printf '%s\n' "$want" | paste -sd ';' -)"}
    fi
    got="${got:+$got; }$n $got_ax | $got_fl"
  done
  [ "$run" = j1 ] || cmp -s "$w/out/$id.j1.block" "$out.block" \
    || r=${r:-"the blocks at -j1 and $label differ"}
}

# t_row <id>: the row's statements in one request file (requests). Axiom
# sets are either shared or separated by semicolons, one per request. The
# four runs of run_mode.
cycle_stop_re='the module T\.(Two|Three|Held|Follow)\.[A-Z], whose resolution it is already reading: the resolutions form a cycle'
t_row() {
  local id=$1 c=${t_lib[$1]} why= r run out stops got v label
  local -a expected_ax expected_fl=("${t_fl[$1]}")
  IFS=';' read -r -a expected_ax <<< "${t_ax[$id]}"
  case $c in Two|Three|Held|Follow) ;; *) fail_row "$id" "no cycle library $c"; return ;; esac
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  requests "$id" "$c"
  if [ "${#expected_ax[@]}" != 1 ] && [ "${#expected_ax[@]}" != "${#req_names[@]}" ]; then
    fail_row "$id" "expected one axiom set or one for each of the ${#req_names[@]} requests"; return
  fi
  local ta=(-statement-report "$w/req/$id" -Q "$w/$c" T -admit "T.$c" -norec T.Ok)
  for run in j1 j2 n1 o; do
    r=; stops=; out=$w/out/$id.$run
    run_mode "$out" "$run" "${ta[@]}"
    [ "$rc" = 0 ] || r="rocqchk exited with $rc"
    block_check "$id" "$run" "$out"
    case $run in
      j1|j2)
        stops=$(walk_stops "$out")
        if [ -z "$stops" ]; then r=${r:-"no walk line stops"}
        elif printf '%s\n' "$stops" | grep -qvxE -- "$cycle_stop_re"; then
          r=${r:-"a walk line stops elsewhere than at a module that a resolution asks while its own walk runs"}
        fi ;;
    esac
    if [ -z "$r" ]; then v=pass; else v=fail; fi
    echo "names $id $label: $v; exit $rc; report $got; walk stops $(printf '%s\n' "$stops" | paste -sd ';' -)"
    [ -z "$r" ] || { why="${why:+$why; }$label: $r"; show "$out"; }
  done
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# g_row <id>: the statements of the row in one request file (requests), of
# T.Growth (Growth.v, forged by this test's forge.ml, shape growth), of
# T.Typed (Typed.v, shape typed), of T.Resolve (Resolve.v, shape resolve),
# of T.Outer (Outer.v, shape outer), of T.Back (Back.v, shape back) or of
# T.W2 (W2.v, shape w2), admitted beside checked T.Ok. The table gives one
# axiom set and one flag set for each request, separated by semicolons.
# The runs: -o alone, under refusal's limit of 120 s, which for Growth and
# W2 refuses at the alias cycle of B.K.K.A and for Outer and Back at the
# step bound, each with exit 1, and for Typed and Resolve gives what
# o_alone_summary says; the four runs of run_mode, each under timeout 60
# and with one whole report block, in which each statement's sets are the
# table's and, for Growth and Back, its lines those growth_lines and
# back_lines give, the same whichever other statement comes first; under
# -d statement-report-walk, the "same module" lines that same_want gives
# for the row's statements, each once (same_lines), and where the row
# repeats one statement, that statement's count of them for each request;
# with -o, the exit status and the summary of -o alone; and -compare at
# -j 1 and -j 2 with nothing permitted, for each statement a fail with the
# reason cmp_reason_of gives, or a pass where the table gives no axiom and
# no flag, except Outer's closed s, whose closure meets a refusal of a path
# that holds one module twice: it fails with the reason that names it.
# cycle_stop <library>: the refusal of -o alone on T.Growth or T.W2.
cycle_stop() {
  echo "the walk of the module implementations stopped at the alias T.$1.B.K.K.A := T.$1.B.K.K.A, whose target it is already reading: the aliases form a cycle."
}
# The refusal of -o alone on T.Outer (Outer.v, shape outer) and on T.Back
# (Back.v, shape back): the walk follows B.R.C's links, one path longer at
# each, to the step bound; the path it stops at is about 1000 characters
# long, so only its two ends are compared.
outer_stop_head='the walk of the module implementations stopped at the application T.Outer.B.R.C := T.Outer.B.R.X.R.'
back_stop_head='the walk of the module implementations stopped at the application T.Back.B.R.X.R.C := T.Back.B.R.X.R.X.R.'
outer_stop_tail='.R.C, which would take it past 100000 steps, the most it takes for one summary.'
# growth_lines <request> <statement>: its lines in the report. Those of
# s_flag are those of the reading that does not enter functor
# applications, since s_flag reads no functor application.
growth_lines() {
  case $2 in
    s_flag) printf 'statement %s T.Growth.s_flag - not-requested 0 1\nflag %s unsafe-fixpoint T.Growth.B.A.loop\n' "$1" "$1" ;;
    s_ax) printf 'statement %s T.Growth.s_ax - not-requested 1 0\naxiom %s T.Growth.B.A.ax\n' "$1" "$1" ;;
  esac
}
# back_lines <request> <statement>: its lines in the report.
back_lines() {
  case $2 in
    s_ax) printf 'statement %s T.Back.s_ax - not-requested 2 0\naxiom %s T.Back.B.R.A.ax\naxiom %s T.Back.Placeholder.ax\n' "$1" "$1" "$1" ;;
    s_y) printf 'statement %s T.Back.s_y - not-requested 2 0\naxiom %s T.Back.Placeholder.ax\naxiom %s T.Back.Y.ax\n' "$1" "$1" "$1" ;;
    s_flag) printf 'statement %s T.Back.s_flag - not-requested 0 1\nflag %s unsafe-fixpoint T.Back.B.R.A.loop\n' "$1" "$1" ;;
  esac
}
# same_want <library> <statement>: the "same module" lines, without their
# first two words, that -d statement-report-walk prints for the statement:
# the refusals of a path that holds one module twice that its reading
# meets, one per line.
same_want() {
  case $1.$2 in
    Growth.s_flag) echo 'T.Growth.B.K.K: T.Growth.B.K' ;;
    Growth.s_ax) printf '%s\n' 'T.Growth.B.K.K: T.Growth.B.K' 'T.Growth.B.K: T.Growth.B' ;;
    W2.*) printf '%s\n' 'T.W2.B.K.K: T.W2.B.K' 'T.W2.B.K: T.W2.B' ;;
    Typed.*) echo 'T.Typed.R.B.K.K: T.Typed.R.B.K' ;;
    Resolve.*) echo 'T.Resolve.R.B.K.K: T.Resolve.R.B.K' ;;
    Outer.*) echo 'T.Outer.B.R.X.R: T.Outer.B.R' ;;
    Back.*) echo 'T.Back.B.R.X.R: T.Back.B.R' ;;
  esac
}
# o_alone_summary <log> <rocqchk argument>...: rocqchk -o alone on T.Typed
# or T.Resolve, under refusal's limit of 120 s. The summary lists an alias
# where its target is declared and reads none of F.B's aliases, so it never
# meets the forged links and prints its summary with exit 0. Sets rc, and
# o_why where that fails.
o_alone_summary() {
  local log=$1
  shift
  o_why=
  chk "$log" 120 -o "$@"
  if [ "$rc" != 0 ] || ! grep -q 'CONTEXT SUMMARY' "$log"; then
    o_why="rocqchk -o exited with $rc and printed no summary"
    return 1
  fi
}
g_row() {
  local id=$1 c=${t_lib[$1]} s why= r run out got v label i sames want sha oksha theorems= line reason cax cfl eax efl j
  local lines= n1 nk
  local -a expected_ax expected_fl
  IFS=';' read -r -a expected_ax <<< "${t_ax[$id]}"
  IFS=';' read -r -a expected_fl <<< "${t_fl[$id]}"
  case $c in
    Growth) lines=growth_lines ;;
    Back) lines=back_lines ;;
    Typed|Resolve|Outer|W2) ;;
    *) fail_row "$id" "no library $c"; return ;;
  esac
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  requests "$id" "$c"
  if [ "${#expected_ax[@]}" != "${#req_names[@]}" ] || [ "${#expected_fl[@]}" != "${#req_names[@]}" ]; then
    fail_row "$id" "expected one axiom set and one flag set for each of the ${#req_names[@]} requests"; return
  fi
  want=$(for s in "${req_first[@]}"; do same_want "$c" "$s"; done | LC_ALL=C sort -u | paste -sd ';' -)
  local oa=(-Q "$w/$c" T -admit "T.$c" -norec T.Ok)
  local o_rc=1
  case $c in
    Growth|W2)
      got=$(refusal "$w/out/$id.o-alone" "${oa[@]}") || got=
      [ "$got" = "$(cycle_stop "$c")" ] || why="-o alone: ${got:-no refusal}, not the refusal at the alias cycle" ;;
    Outer)
      got=$(refusal "$w/out/$id.o-alone" "${oa[@]}") || got=
      [[ $got == "$outer_stop_head"*"$outer_stop_tail" ]] \
        || why="-o alone: ${got:-no refusal}, not the refusal at the step bound on T.Outer.B.R.C" ;;
    Back)
      got=$(refusal "$w/out/$id.o-alone" "${oa[@]}") || got=
      [[ $got == "$back_stop_head"*"$outer_stop_tail" ]] \
        || why="-o alone: ${got:-no refusal}, not the refusal at the step bound on T.Back.B.R.X.R.C" ;;
    Typed|Resolve) o_alone_summary "$w/out/$id.o-alone" "${oa[@]}" || why="-o alone: $o_why"; o_rc=$rc ;;
  esac
  summary_of "$w/out/$id.o-alone" > "$w/out/$id.o-alone.sum"
  local ta=(-statement-report "$w/req/$id" "${oa[@]}")
  for run in j1 j2 n1 o; do
    r=; sames=; out=$w/out/$id.$run
    run_mode "$out" "$run" "${ta[@]}"
    if [ "$run" = o ]; then
      [ "$rc" = "$o_rc" ] || r="rocqchk exited with $rc, not with $o_rc as -o alone does"
      summary_of "$out" > "$out.sum"
      cmp -s "$w/out/$id.o-alone.sum" "$out.sum" || r=${r:-"the -o summary differs with -statement-report"}
    else
      [ "$rc" = 0 ] || r="rocqchk exited with $rc"
    fi
    block_check "$id" "$run" "$out" $lines
    case $run in
      j1|j2)
        sames=$(same_lines "$out")
        [ "$sames" = "$want" ] || r=${r:-"the refusals are ${sames:-none}, not ${want:-none}"} ;;
    esac
    if [ -z "$r" ]; then v=pass; else v=fail; fi
    echo "names $id $label: $v; exit $rc; report $got${sames:+; same module $sames}"
    [ -z "$r" ] || { why="${why:+$why; }$label: $r"; show "$out"; }
  done
  # A repeated statement: each request meets its refusals again, since no
  # cache keeps an answer that one decided.
  if [ "${#req_first[@]}" = 1 ] && [ "${#req_names[@]}" -gt 1 ]; then
    printf '%s T.%s.%s -\n' "${req_first[0]}" "$c" "${req_first[0]}" > "$w/req/$id.one"
    chk "$w/out/$id.one" 60 -j 1 -d statement-report-walk -statement-report "$w/req/$id.one" "${oa[@]}"
    n1=$(same_count "$w/out/$id.one"); nk=$(same_count "$w/out/$id.j1")
    echo "names $id -j1: same module lines: $n1 for one request, $nk for ${#req_names[@]}"
    [ "$n1" -gt 0 ] && [ "$nk" = $((n1 * ${#req_names[@]})) ] \
      || why="${why:+$why; }${#req_names[@]} requests print $nk same module lines, one prints $n1"
  fi
  if ! sha=$(sha_of "$w/$c/$c.vo") || ! oksha=$(sha_of "$w/$c/Ok.vo"); then
    fail_row "$id" "${why:+$why; }rocqchk -sha256 gave no digest"; return
  fi
  for s in "${req_first[@]}"; do theorems="${theorems:+$theorems,}{\"name\":\"T.$c.$s\"}"; done
  config "$theorems" "" "{\"library\":\"T.$c\",\"sha256\":\"$sha\"}" \
    "{\"path\":\"$c.vo\",\"sha256\":\"$sha\"},{\"path\":\"Ok.vo\",\"sha256\":\"$oksha\"}" > "$w/cfg/$id.json"
  for j in 1 2; do
    out=$w/out/$id.c$j
    chk "$out" 60 -j "$j" -compare "$w/cfg/$id.json" -challenge "$w/$c" -compare-out "$out.json" "${oa[@]}"
    r=
    [ "$rc" = 0 ] || r="rocqchk -compare exited with $rc"
    for i in "${!req_names[@]}"; do
      s=${req_stmts[$i]}
      eax=$(norm "${expected_ax[$i]}"); efl=$(norm "${expected_fl[$i]}")
      line=$(verdict_line "$out.json" "T.$c.$s") || line=
      IFS=$'\t' read -r v reason cax cfl <<< "$line"
      # Outer's s is closed, but its closure meets a refusal of a path
      # that holds one module twice, which fails it where nothing else does.
      local want=fail ereason
      ereason=$(cmp_reason_of "$eax" "$efl")
      [ "$eax" != - ] || [ "$efl" != - ] || want=pass
      if [ "$c.$want" = Outer.pass ]; then
        want=fail; ereason='the closure refused the module T.Outer.B.R.X.R, whose prefix T.Outer.B.R holds the same module'
      fi
      if [ "${v:-}" != "$want" ] || [ "${cax:-}" != "$eax" ] || [ "${cfl:-}" != "$efl" ]; then
        r=${r:-"$s: expected $want with $eax | $efl, got ${v:-missing} with ${cax:-missing} | ${cfl:-missing}"}
      elif [ "${reason:-}" != "$ereason" ]; then
        r=${r:-"$s: -compare gives the reason: ${reason:-missing}"}
      fi
      echo "names $id -j$j compare $s: ${v:-missing} ${cax:-missing} | ${cfl:-missing}; ${reason:-missing}"
    done
    [ -z "$r" ] || { why="${why:+$why; }-j $j compare: $r"; show "$out"; }
  done
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# b_row <id>: a bound.
b_row() {
  local id=$1 c=${t_lib[$1]} stmt=${t_stmt[$1]} eax efl j r why= out walk
  eax=$(norm "${t_ax[$id]}"); efl=$(norm "${t_fl[$id]}")
  case $c in B[1-6]) ;; *) fail_row "$id" "no bound library $c"; return ;; esac
  if [ -n "${broken[$c]:-}" ]; then fail_row "$id" "${broken[$c]}"; return; fi
  printf '%s %s -\n' "$id" "$stmt" > "$w/req/$id"
  for j in 1 2; do
    report_at "$id" "$j" "$eax" "$efl" -d statement-report-walk -statement-report "$w/req/$id" -Q "$w/$c" T -norec "T.$c"
    walk=$(walk_answers "$out" "T.$c.R" | LC_ALL=C sort -u)
    case $c in
      B3) walk_stops "$out" | grep -qxF -- "$b3_stop" \
            || r=${r:-"no walk line stops at the depth bound at T.B3.R$n64"} ;;
      B4) [ "$walk" = 'functor body|99999' ] || r=${r:-"the walk line of T.B4.R does not read a functor body in 99999 steps"} ;;
      B5) [ "$walk" = 'functor body|100000' ] || r=${r:-"the walk line of T.B5.R does not read a functor body in 100000 steps"} ;;
      B6) [ -n "$walk" ] && ! printf '%s\n' "$walk" | grep -qvxE -- "$b6_stop_re" \
            || r=${r:-"the walk line of T.B6.R does not stop at the step bound"} ;;
    esac
    if [ -z "$r" ]; then v=pass; else v=fail; fi
    echo "names $id -j$j: $v; exit $rc; report $got_ax | $got_fl; walk T.$c.R $(printf '%s\n' "$walk" | paste -sd ';' -)"
    [ -z "$r" ] || { why="${why:+$why; }-j $j: $r"; show "$out"; }
  done
  end_row "$id" "$why"
}

# e2_row: the forged empty functor body.
e2_row() {
  local id=E2 stmt=${t_stmt[E2]} eax efl j r why= out walk
  eax=$(norm "${t_ax[$id]}"); efl=$(norm "${t_fl[$id]}")
  if [ -n "${broken[E2]:-}" ]; then fail_row E2 "${broken[E2]}"; return; fi
  printf '%s %s -\n' "$id" "$stmt" > "$w/req/$id"
  for j in 1 2; do
    report_at "$id" "$j" "$eax" "$efl" -d statement-report-walk -statement-report "$w/req/$id" -Q "$w/E2" T -admit T.Emp
    walk=$(walk_answers "$out" T.Emp.FThZ | LC_ALL=C sort -u)
    [ -n "$walk" ] && ! printf '%s\n' "$walk" | grep -qvx 'functor body|[0-9]*' \
      || r=${r:-"the walk line of T.Emp.FThZ does not read a functor body"}
    if [ -z "$r" ]; then v=pass; else v=fail; fi
    echo "names $id -j$j: $v; exit $rc; report $got_ax | $got_fl; walk T.Emp.FThZ $(printf '%s\n' "$walk" | paste -sd ';' -)"
    [ -z "$r" ] || { why="${why:+$why; }-j $j: $r"; show "$out"; }
  done
  end_row "$id" "$why"
}

# e3_row: -compare on an opaque body it cannot read, which the closure
# that does not enter functor applications reaches first.
e3_row() {
  local id=E3 d=$w/E3 eax j r why= n line v reason ax s t files= prelude psha
  eax=$(norm "${t_ax[$id]}")
  if ! [ -s misc/statement_report_unreadable/Opaque.v ]; then
    fail_row E3 "misc/statement_report_unreadable/Opaque.v is missing or empty"; return
  fi
  mkdir -p "$d/c" "$d/a"
  { cat misc/statement_report_unreadable/Opaque.v; echo 'Axiom other : nat.'; } > "$d/c/Unr.v"
  printf 'Require T.Unr.\nLemma thm : nat.\nAdmitted.\n' > "$d/c/Thm.v"
  printf 'Require T.Unr.\nLemma thm : nat.\nProof. exact T.Unr.model. Qed.\n' > "$d/a/Thm.v"
  if ! { $coqc -Q "$d/c" T "$d/c/Unr.v" && cp "$d/c/Unr.vo" "$d/a/" && $coqc -Q "$d/c" T "$d/c/Thm.v" \
         && $coqc -Q "$d/a" T "$d/a/Thm.v"; } > "$d/coqc.out" 2>&1; then
    show "$d/coqc.out"; fail_row E3 "coqc refused E3's files"; return
  fi
  command -v python3 > /dev/null || { fail_row E3 "no python3 to read the -compare verdict file"; return; }
  prelude=$(prelude_vo) || { fail_row E3 "no Prelude.vo under rocq -where"; return; }
  psha=$(sha_of "$prelude") || { fail_row E3 "rocqchk -sha256 gave no digest"; return; }
  for t in Unr Thm; do
    s=$(sha_of "$d/c/$t.vo") || { fail_row E3 "rocqchk -sha256 gave no digest"; return; }
    files="${files:+$files, }{\"path\": \"$t.vo\", \"sha256\": \"$s\"}"
  done
  config "{\"name\": \"${t_stmt[$id]}\"}" '"T.Unr.other"' \
    "{\"library\": \"Corelib.Init.Prelude\", \"sha256\": \"$psha\"}" "$files" > "$w/cfg/E3.json"
  for j in 1 2; do
    chk_env=COQ_TEST_SUITE_STATEMENT_REPORT_UNREADABLE=T.Unr.secret
    chk "$w/out/E3.j$j" 60 -j "$j" -Q "$d/a" T -compare "$w/cfg/E3.json" -challenge "$d/c" \
      -compare-out "$w/out/E3.j$j.json" T.Unr T.Thm
    chk_env=
    n=$(grep -c 'Statement report: the opaque body of T.Unr.secret could not be read' "$w/out/E3.j$j")
    r=; v=-; reason=-; ax=-
    [ "$rc" = 0 ] || r="rocqchk -compare exited with $rc"
    if line=$(verdict_line "$w/out/E3.j$j.json" "${t_stmt[$id]}"); then
      IFS=$'\t' read -r v reason ax _ <<< "$line"
    else
      r=${r:-"the -compare verdict file at -j $j has no single record of ${t_stmt[$id]}"}
    fi
    if [ "$v|$reason|$ax" != "fail|the axiom T.Unr.secret is not permitted|$eax" ]; then
      r=${r:-"-compare says $v ($reason) for $ax"}
    fi
    [ "$n" = 1 ] || r=${r:-"$n warnings name the opaque body of T.Unr.secret, not 1"}
    if [ -z "$r" ]; then s=pass; else s=fail; fi
    echo "names E3 -j$j: $s; exit $rc; warnings $n; compare $v ($reason) $ax"
    [ -z "$r" ] || { why="${why:+$why; }-j $j: $r"; show "$w/out/E3.j$j"; }
  done
  if [ -z "$why" ]; then pass_row E3; else fail_row E3 "$why"; fi
}

# cb_row <id>: rocqchk -compare at -j 1 on the row's library, its own
# challenge and pre-checked, its statement the theorem, with the axiom
# cb_permit gives permitted: the verdict records the table's axioms, and is
# pass when they are the permitted one alone, else fail naming the first
# other one. B5's and B4's libraries take about 30 s to read to their end,
# so the run gets 300 s, not the 60 s of the other rows, and a slower
# machine does not cut it.
cb_row() {
  local id=$1 c=${t_lib[$1]} stmt=${t_stmt[$1]} eax r= sha line v=- reason=- ax=- perm ev=pass er=- a
  eax=$(norm "${t_ax[$id]}"); perm=${cb_permit[$id]:-}
  if [ -n "${broken[$c]:-}" ]; then fail_row "$id" "${broken[$c]}"; return; fi
  if ! [ -s "$w/$c/$c.vo" ]; then fail_row "$id" "no library $c"; return; fi
  [ -n "$perm" ] || { fail_row "$id" "cb_permit gives no permitted axiom for $id"; return; }
  command -v python3 > /dev/null || { fail_row "$id" "no python3 to read the -compare verdict file"; return; }
  for a in ${eax//,/ }; do
    [ "$a" = "$perm" ] || { ev=fail; er="the axiom $a is not permitted"; break; }
  done
  sha=$(sha_of "$w/$c/$c.vo") || { fail_row "$id" "rocqchk -sha256 gave no digest"; return; }
  config "{\"name\": \"$stmt\"}" "\"$perm\"" "{\"library\": \"T.$c\", \"sha256\": \"$sha\"}" \
    "{\"path\": \"$c.vo\", \"sha256\": \"$sha\"}" > "$w/cfg/$id.json"
  chk "$w/out/$id" 300 -j 1 -compare "$w/cfg/$id.json" -challenge "$w/$c" \
    -compare-out "$w/out/$id.json" -Q "$w/$c" T -admit "T.$c"
  [ "$rc" = 0 ] || r="rocqchk -compare exited with $rc"
  if line=$(verdict_line "$w/out/$id.json" "$stmt"); then
    IFS=$'\t' read -r v reason ax _ <<< "$line"
    [ "$v|$reason|$ax" = "$ev|$er|$eax" ] || r=${r:-"-compare says $v ($reason) for $ax, with $perm permitted"}
  else
    r=${r:-"the -compare verdict file has no single record of $stmt"}
  fi
  echo "names $id -j1: ${r:+fail; }$c: $stmt $v ($reason) $ax"
  [ -z "$r" ] || show "$w/out/$id"
  if [ -z "$r" ]; then pass_row "$id"; else fail_row "$id" "$r"; fi
}

# x1_row: the exponential closure, under a time limit. Its lines are counted
# as they come, not kept.
x1_row() {
  local id=X1 j r why= b e n bad
  if [ -n "${broken[X1]:-}" ]; then fail_row X1 "${broken[X1]}"; return; fi
  printf 'X1 %s -\n' "${t_stmt[X1]}" > "$w/req/X1"
  for j in 1 2; do
    timeout 10 "${BIN}rocqchk" -silent -j "$j" -d statement-report-walk -statement-report "$w/req/X1" \
        -Q "$w/X1" T -norec T.X1 2>&1 |
      awk -v p="$walk_prefix" '
        $0 == "STATEMENT REPORT" { b++ }
        $0 == "END STATEMENT REPORT" { e++ }
        index($0, p) == 1 {
          n++
          if (index($0, ": stop: ")) bad++
          else if (!match($0, /, [0-9]+ steps$/) || substr($0, RSTART + 2, RLENGTH - 8) + 0 > 100000) bad++
        }
        END { printf "%d %d %d %d\n", b, e, n, bad }' > "$w/out/X1.j$j"
    rc=${PIPESTATUS[0]}
    read -r b e n bad < "$w/out/X1.j$j"
    r=
    case $rc in 124|137) ;; *) r="the run exited with $rc, not cut by the time limit" ;; esac
    [ "$b" = 1 ] || r=${r:-"$b STATEMENT REPORT lines"}
    [ "$e" = 0 ] || r=${r:-"the report has an END STATEMENT REPORT line"}
    [ "$n" -gt 0 ] || r=${r:-"no walk line"}
    [ "$bad" = 0 ] || r=${r:-"a walk line stops or takes more than 100000 steps"}
    if [ -z "$r" ]; then v=pass; else v=fail; fi
    echo "names X1 -j$j: $v; exit $rc; STATEMENT REPORT lines $b, END STATEMENT REPORT lines $e, walk lines $n, of which $bad stop or exceed 100000 steps"
    [ -z "$r" ] || why="${why:+$why; }-j $j: $r"
  done
  if [ -z "$why" ]; then pass_row X1; else fail_row X1 "$why"; fi
}

# The -o summary of a run: from its CONTEXT SUMMARY line, or from the line
# of a fatal error, to its end, the lines that begin "Debug: " left out.
summary_of() {
  awk 'index($0, "Debug: ") == 1 { next }
       $0 == "CONTEXT SUMMARY" || index($0, "Fatal Error") { p = 1 }
       p' "$1"
}

# d1_row: the same statement's lines in every run, and the -o summary with
# and without the report and the comparator. A missing table dependency
# fails D1 without skipping its independent library checks.
d1_row() {
  local why= l s ref d run lb stmt param sha cfg rc_o rc_r rc_c v
  for l in B4 B5 B6 Rep; do
    if [ -n "${broken[$l]:-}" ]; then fail_row D1 "${broken[$l]}"; return; fi
  done
  d=$w/D1
  mkdir -p "$d"
  cp "$w/B4/B4.vo" "$w/B5/B5.vo" "$w/B6/B6.vo" "$lib/Rep.vo" "$d/"
  local da=(-Q "$d" T -norec T.B4 -norec T.B5 -norec T.B6 -norec T.Rep)
  printf '%s\n' 'B4 T.B4.b -' 'B5 T.B5.b -' 'B6 T.B6.b -' 'F1 T.Rep.f1 -' 'F22 T.Rep.f26 -' > "$w/req/D1.fwd"
  awk '{ l[NR] = $0 } END { for (i = NR; i > 0; i--) print l[i] }' "$w/req/D1.fwd" > "$w/req/D1.rev"
  local runs=(fwd rev o f1o)
  chk "$w/out/D1.fwd" 60 -j 1 -statement-report "$w/req/D1.fwd" "${da[@]}"
  [ "$rc" = 0 ] || why="${why:+$why; }forward order at -j 1: rocqchk exited with $rc"
  chk "$w/out/D1.rev" 60 -j 2 -statement-report "$w/req/D1.rev" "${da[@]}"
  [ "$rc" = 0 ] || why="${why:+$why; }reverse order at -j 2: rocqchk exited with $rc"
  for s in B4 B5 B6 F1 F22; do
    grep "^$s " "$w/req/D1.fwd" > "$w/req/D1.alone.$s"
    chk "$w/out/D1.alone.$s" 60 -j 1 -statement-report "$w/req/D1.alone.$s" "${da[@]}"
    [ "$rc" = 0 ] || why="${why:+$why; }$s alone at -j 1: rocqchk exited with $rc"
    runs+=("alone.$s")
  done
  # With -o, the summary of the five libraries may be refused: the report
  # comes before it, and only the report's lines are read here.
  chk "$w/out/D1.o" 60 -j 2 -o -statement-report "$w/req/D1.fwd" "${da[@]}"
  chk "$w/out/D1.f1o" 60 -j 2 -o -statement-report "$w/req/F1-alone" -Q "$lib" T -norec T.Rep
  [ "$rc" = 0 ] || why="${why:+$why; }F1 alone with -o at -j 2: rocqchk exited with $rc"
  for run in "${runs[@]}"; do
    block_of "$w/out/D1.$run" || { why="${why:+$why; }run $run: $blk_why"; show "$w/out/D1.$run"; }
  done
  local runs_s differ
  for s in B4 B5 B6 F1 F22; do
    ref=$(stmt_lines "$w/out/D1.fwd.block" "$s")
    if [ "$(printf '%s\n' "$ref" | grep -c '^statement ')" != 1 ]; then
      why="${why:+$why; }$s has not one statement line in the forward run"
      echo "names D1 -j1: $s: no statement line in the forward run"
      continue
    fi
    runs_s="rev alone.$s o"
    [ "$s" != F1 ] || runs_s="$runs_s f1o"
    differ=
    for run in $runs_s; do
      [ "$(stmt_lines "$w/out/D1.$run.block" "$s")" = "$ref" ] || differ="${differ:+$differ, }$run"
    done
    if [ -n "$differ" ]; then
      why="${why:+$why; }$s's lines differ in the runs $differ"
      differ="they differ in the runs $differ"
    else
      differ="the same in the runs $runs_s"
    fi
    echo "names D1 -j1: $s: $(printf '%s\n' "$ref" | paste -sd ';' -); $differ"
  done
  local f1ax listed
  f1ax=$(awk '$1 == "axiom" && $2 == "F1" { print $3 }' "$w/out/D1.f1o.block")
  listed=$(section Axioms "$w/out/D1.f1o" | sed -n 's/^    //p')
  if [ -z "$f1ax" ]; then why="${why:+$why; }the report names no axiom on F1"; fi
  for s in $f1ax; do
    printf '%s\n' "$listed" | grep -qxF -- "$s" || why="${why:+$why; }the -o summary's Axioms section does not list F1's axiom $s"
  done
  echo "names D1 -j2: F1 alone with -o: the Axioms section lists $(printf '%s\n' "$listed" | paste -sd ';' -)"

  # The -o summary of each B and S library, with and without the report and
  # the comparator.
  for l in B1 B2 B3 B4 B5 B6 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 S12 S13 S14 Growth; do
    if [ -n "${broken[$l]:-}" ]; then why="${why:+$why; }$l: ${broken[$l]}"; continue; fi
    lb=${flib[$l]}; stmt=${fstmt[$l]}; param=${fparam[$l]:-}
    if ! sha=$(sha_of "$w/$l/$lb.vo"); then why="${why:+$why; }$l: rocqchk -sha256 gave no digest"; continue; fi
    for cfg in perm empty; do
      local p=
      [ "$cfg" = empty ] || [ -z "$param" ] || p="\"$param\""
      config "{\"name\": \"$stmt\"}" "$p" "{\"library\": \"T.$lb\", \"sha256\": \"$sha\"}" \
        "{\"path\": \"$lb.vo\", \"sha256\": \"$sha\"}" > "$w/cfg/$l.$cfg.json"
    done
    printf '%s %s -\n' "$l" "$stmt" > "$w/req/D1.$l"
    local oa=(-Q "$w/$l" T -admit "T.$lb")
    chk "$w/out/D1.$l.o" 60 -j 2 -o "${oa[@]}"; rc_o=$rc
    chk "$w/out/D1.$l.r" 60 -j 2 -o -statement-report "$w/req/D1.$l" "${oa[@]}"; rc_r=$rc
    # -compare with the parameter permitted reads B4-B6 to their end first
    # (about 30 s), so their runs get 300 s and a slower machine does not cut
    # them. The others keep 60 s: a forged S library that a checker without
    # the same-module rule never ends on grows its memory until the limit
    # stops it.
    local ct=60
    case $l in B4|B5|B6) ct=300 ;; esac
    chk "$w/out/D1.$l.c" "$ct" -j 2 -o -compare "$w/cfg/$l.perm.json" -challenge "$w/$l" \
      -compare-out "$w/out/D1.$l.c.json" "${oa[@]}"; rc_c=$rc
    for run in o r c; do summary_of "$w/out/D1.$l.$run" > "$w/out/D1.$l.$run.sum"; done
    local r=
    if ! [ -s "$w/out/D1.$l.o.sum" ]; then r="rocqchk -o printed no summary and no error"
    elif ! cmp -s "$w/out/D1.$l.o.sum" "$w/out/D1.$l.r.sum"; then r="the -o summary differs with -statement-report"
    elif ! cmp -s "$w/out/D1.$l.o.sum" "$w/out/D1.$l.c.sum"; then r="the -o summary differs with -compare"
    elif [ "$rc_o" != "$rc_r" ] || [ "$rc_o" != "$rc_c" ]; then
      r="the exit status is $rc_o with -o alone, $rc_r with -statement-report, $rc_c with -compare"
    fi
    # The verdicts with the parameter permitted and with none are read for
    # the forged S libraries (lb, the library forged, is not l). B1 to B6
    # and Growth are their own libraries: D1 checks only their summaries
    # and exit statuses, and S44 to S47 check Growth's verdicts. S7's
    # closure meets a refusal of a path that holds one module twice, so
    # with its parameter permitted it fails, naming that path.
    v=
    if [ "$lb" != "$l" ]; then
      local line= cr=
      line=$(verdict_line "$w/out/D1.$l.c.json" "$stmt") || line=
      IFS=$'\t' read -r v cr _ _ <<< "$line"
      if [ "$l" = S7 ]; then
        [ "${v:-}" = fail ] && [[ ${cr:-} == "the closure refused the module T.Stops."*", whose prefix T.Stops."*" holds the same module" ]] \
          || r=${r:-"the -compare verdict with $param permitted is ${v:-missing} (${cr:-missing}), not a fail with the refusal reason"}
        v="$v ($cr)"
      else
        [ "$v" = pass ] || r=${r:-"the -compare verdict with $param permitted is ${v:-missing}, not pass"}
      fi
      chk "$w/out/D1.$l.e" "$ct" -j 2 -o -compare "$w/cfg/$l.empty.json" -challenge "$w/$l" \
        -compare-out "$w/out/D1.$l.e.json" "${oa[@]}"
      line=$(verdict_line "$w/out/D1.$l.e.json" "$stmt") || line=
      local ev er
      IFS=$'\t' read -r ev er _ _ <<< "$line"
      if [ "${ev:-}" != fail ] || [[ ${er:-} != "the axiom $param is not permitted"* ]]; then
        r=${r:-"with no permitted axiom, the -compare verdict is ${ev:-missing}, not a fail naming $param as not permitted"}
      fi
      v="; compare ${v:-missing}, with none permitted ${ev:-missing}"
    fi
    echo "names D1 -j2: $l: -o exit $rc_o, with the report $rc_r, with -compare $rc_c$v; ${r:-the same summary}"
    if [ -n "$r" ]; then
      why="${why:+$why; }$l: $r"
      show "$w/out/D1.$l.o"
    fi
  done
  # All statements of the cycle libraries, in both orders, beside
  # checked T.Ok. Reuse their forged inputs and the config/summary readers
  # above; no mode is accepted on its exit status alone.
  local statements order theorems mode p oksha n line reason cax cfl eax ev out r
  for l in Two Three Held Follow; do
    if [ -n "${cycle_why[$l]:-}" ]; then why="${why:+$why; }$l: ${cycle_why[$l]}"; continue; fi
    case $l in
      Two) statements='sp sq' ;;
      Three) statements='sp sq sa so' ;;
      Held) statements='sp sq sw' ;;
      Follow) statements='sp sc sx' ;;
    esac
    param=
    if [ "$l" = Follow ]; then
      if [ -z "${t_ax[S35]+x}" ]; then
        why="${why:+$why; }$l: no table entry for S35's expected axioms"; continue
      fi
      param=${t_ax[S35]}
    fi
    if ! sha=$(sha_of "$w/$l/$l.vo") || ! oksha=$(sha_of "$w/$l/Ok.vo"); then
      why="${why:+$why; }$l: rocqchk -sha256 gave no digest"; continue
    fi
    local oa=(-Q "$w/$l" T -admit "T.$l" -norec T.Ok)
    chk "$w/out/D1.$l.o" 60 -j 2 -o "${oa[@]}"; rc_o=$rc
    summary_of "$w/out/D1.$l.o" > "$w/out/D1.$l.o.sum"
    if [ "$rc_o" != 0 ] || ! [ -s "$w/out/D1.$l.o.sum" ]; then
      why="${why:+$why; }$l: -o alone exited $rc_o or printed no summary"
      show "$w/out/D1.$l.o"; continue
    fi
    : > "$w/req/D1.$l.fwd"
    for s in $statements; do printf '%s T.%s.%s -\n' "$s" "$l" "$s" >> "$w/req/D1.$l.fwd"; done
    awk '{ a[NR] = $0 } END { for (i = NR; i > 0; i--) print a[i] }' \
      "$w/req/D1.$l.fwd" > "$w/req/D1.$l.rev"
    for order in fwd rev; do
      chk "$w/out/D1.$l.$order.r" 60 -j 2 -o -statement-report "$w/req/D1.$l.$order" "${oa[@]}"
      rc_r=$rc; r=
      summary_of "$w/out/D1.$l.$order.r" > "$w/out/D1.$l.$order.r.sum"
      cmp -s "$w/out/D1.$l.o.sum" "$w/out/D1.$l.$order.r.sum" \
        || r="the -o summary differs with -statement-report"
      [ "$rc_o" = "$rc_r" ] || r=${r:-"the report changes the -o exit from $rc_o to $rc_r"}
      if block_of "$w/out/D1.$l.$order.r"; then
        for s in $statements; do
          eax=-
          if [ "$l" = Follow ] && [ "$s" = sc ]; then eax=$param; fi
          check_stmt "$w/out/D1.$l.$order.r.block" "$s" "$eax" -
          r=${r:-$cs_why}
        done
      else r=${r:-$blk_why}; fi
      echo "names D1 -j2: $l $order report: -o exit $rc_o, report $rc_r; ${r:-the same summary and expected sets}"
      if [ -n "$r" ]; then
        why="${why:+$why; }$l $order report: $r"; show "$w/out/D1.$l.$order.r"
      fi
      theorems=
      while read -r n stmt _; do
        theorems="${theorems:+$theorems,}{\"name\":\"$stmt\"}"
      done < "$w/req/D1.$l.$order"
      local modes=(empty)
      [ "$l" != Follow ] || modes+=(perm perm-debug)
      for mode in "${modes[@]}"; do
        p=
        local debug_args=()
        case $mode in perm|perm-debug) p="\"$param\"" ;; esac
        [ "$mode" != perm-debug ] || debug_args=(-d statement-report-walk)
        cfg=$w/cfg/D1.$l.$order.$mode.json
        config "$theorems" "$p" "{\"library\":\"T.$l\",\"sha256\":\"$sha\"}" \
          "{\"path\":\"$l.vo\",\"sha256\":\"$sha\"},{\"path\":\"Ok.vo\",\"sha256\":\"$oksha\"}" > "$cfg"
        out=$w/out/D1.$l.$order.$mode
        chk "$out" 60 -j 2 -o "${debug_args[@]}" -compare "$cfg" -challenge "$w/$l" \
          -compare-out "$out.json" "${oa[@]}"
        rc_c=$rc; r=
        summary_of "$out" > "$out.sum"
        cmp -s "$w/out/D1.$l.o.sum" "$out.sum" || r="the -o summary differs with -compare"
        [ "$rc_o" = "$rc_c" ] || r=${r:-"the comparator changes the -o exit from $rc_o to $rc_c"}
        for s in $statements; do
          eax=-; ev=pass
          if [ "$l" = Follow ] && [ "$s" = sc ]; then
            eax=$param
            [ "$mode" != empty ] || ev=fail
          fi
          line=$(verdict_line "$out.json" "T.$l.$s") || line=
          IFS=$'\t' read -r v reason cax cfl <<< "$line"
          if [ "${v:-}" != "$ev" ] || [ "${cax:-}" != "$eax" ] || [ "${cfl:-}" != - ]; then
            r=${r:-"$s: expected $ev with $eax | -, got ${v:-missing} with ${cax:-missing} | ${cfl:-missing}"}
          elif [ "$ev" = pass ] && [ "${reason:-}" != - ]; then
            r=${r:-"$s: a passing comparison has reason ${reason:-missing}"}
          elif [ "$ev" = fail ] && [[ ${reason:-} != "the axiom $param is not permitted"* ]]; then
            r=${r:-"$s: the refusal does not name $param as not permitted: ${reason:-missing}"}
          fi
          echo "names D1 -j2: $l $order $mode $s: ${v:-missing} ${cax:-missing} | ${cfl:-missing}; ${reason:-missing}"
        done
        echo "names D1 -j2: $l $order compare $mode: -o exit $rc_o, compare $rc_c; ${r:-the same summary and expected sets}"
        if [ -n "$r" ]; then
          why="${why:+$why; }$l $order compare $mode: $r"; show "$out"
        fi
      done
    done
  done
  if [ -z "$why" ]; then pass_row D1; else fail_row D1 "$why"; fi
}

# ------------------------------------------------------- honest families

# The functions between this line and "end of the honest families" write
# and read the libraries of rows H1 to H7, V1, Q2, Q3, W1 and W5 to W8, honest
# libraries that coqc writes, in which no reading may refuse a module path
# for holding one module twice.

# same_lines <out>: each refusal that -d statement-report-walk printed,
# "same module <path>: <prefix>" without its first two words, once, sorted
# and joined by ";".
same_lines() {
  awk -v p="${dbg_prefix}same module " 'index($0, p) == 1 { print substr($0, length(p) + 1) }' "$1" \
    | LC_ALL=C sort -u | paste -sd ';' -
}

# same_count <out>: how many "same module" lines -d statement-report-walk
# printed.
same_count() { prefix_count "$1" "${dbg_prefix}same module "; }

# stop_counts <out>: the stops that -d statement-report-walk printed, by
# kind, "same <n> fields <n> cycle <n> held <n>": same, the refusals of a
# path that holds one module twice ("same module <path>: <prefix>");
# fields, the fields asked for again while they are computed ("fields
# again <path>: ..."); cycle, the walk lines of a resolution asked for again
# while it runs ("..., whose resolution it is already reading: the
# resolutions form a cycle, 0 steps"); held, the answers taken again that
# rest on such a stop ("held <path>: ..."). No reading of an honest library
# prints any of them (no_stops).
stop_counts() {
  awk -v dbg="$dbg_prefix" '
    index($0, dbg "same module ") == 1 { c["same"]++; next }
    index($0, dbg "fields again ") == 1 { c["fields"]++; next }
    index($0, dbg "held ") == 1 { c["held"]++; next }
    index($0, dbg "walk ") == 1 \
      && index($0, ", whose resolution it is already reading: the resolutions form a cycle, 0 steps") {
      c["cycle"]++; next
    }
    END { printf "same %d fields %d cycle %d held %d\n", c["same"], c["fields"], c["cycle"], c["held"] }' "$1"
}
no_stops='same 0 fields 0 cycle 0 held 0'

# nest <prefix> <n>: n_open, n_close and n_path for the modules <prefix>1 to
# <prefix><n>, each in the one before: " Module P1. Module P2.",
# " End P2. End P1." and "P1.P2.".
nest() {
  local i
  n_open=; n_close=; n_path=
  for ((i = 1; i <= $2; i++)); do
    n_open="$n_open Module $1$i."; n_close=" End $1$i.$n_close"; n_path="$n_path$1$i."
  done
}

# The depths of the instances of H1 to H4 and H7, and the head of their
# libraries: E and Z for the functors' parameters, OUT for a sealed functor
# whose body hides an instance.
fam_depths='1 2 8 40'
fam_head='Set Printing Fully Qualified.
Module Type E. End E.
Module Z. End Z.
Module Type OUT. Parameter y : Type. End OUT.'

# fam_form <form> <depth> <expression> <path> <type> <typed forms> <axiom>:
# one instance, the statement s<form><depth>, which reads <path>c below a
# module that <expression> implements: p, the module R<form><depth> :=
# <expression>; s, R<form><depth> : <type> := <expression>; h, a module
# R := <expression> in the body of G<depth> (W : E) : OUT, whose y reads
# R.<path>c, applied as R<form><depth> := G<depth> Z; i, a structure
# R<form><depth> that includes <expression>; a, an alias of an alias of
# <expression>. A form named in <typed forms> ascribes its module <type>
# too. Appends the statement to fam_stmts and the axiom the report names
# for it to fam_ax.
fam_form() {
  local f=$1 d=$2 e=$3 p=$4 t=$5 r=R$1$2 at=
  case " $6 " in *" $f "*) at=" : $t" ;; esac
  case $f in
    p) echo "Module $r := $e." ;;
    s) echo "Module $r : $t := $e." ;;
    h) echo "Module G$d (W : E) : OUT. Module R$at := $e. Definition y : Type := R.${p}c. End G$d."
       echo "Module $r := G$d Z." ;;
    i) echo "Module $r. Include $e. End $r." ;;
    a) echo "Module ${r}0$at := $e. Module ${r}1 := ${r}0. Module $r := ${r}1." ;;
  esac
  if [ "$f" = h ]; then echo "Definition s$f$d : Type := $r.y."
  else echo "Definition s$f$d : Type := $r.${p}c."; fi
  fam_stmts+=("s$f$d"); fam_ax+=("$7")
}

# H1: a stored functor-result copy whose alias reaches a module declared
# after the functor: K := X in F<d>'s body, d modules down, read in
# F<d> A with A declared after every F<d>.
fam_H1() {
  local d f
  echo "$fam_head"
  echo 'Module Type S. Parameter c : Type. End S.'
  for d in $fam_depths; do
    nest D "$d"
    echo "Module F$d (X : S).$n_open Module K := X.$n_close End F$d."
    echo "Module Type TF$d.$n_open Declare Module K : S.$n_close End TF$d."
  done
  echo 'Module A. Axiom ax : Type. Definition c : Type := ax. End A.'
  for d in $fam_depths; do
    nest D "$d"
    for f in p s h i a; do fam_form "$f" "$d" "F$d A" "${n_path}K." "TF$d" s T.H1.A.ax; done
  done
}

# H2: strengthening's synthesized alias: B := A<d>, whose type the reading
# strengthens into B, reads A<d>'s submodule d modules down.
fam_H2() {
  local d f
  echo "$fam_head"
  for d in $fam_depths; do
    nest D "$d"
    echo "Module A$d.$n_open Axiom ax : Type. Definition c : Type := ax.$n_close End A$d."
    echo "Module Type TA$d.$n_open Parameter c : Type.$n_close End TA$d."
    for f in p s h i a; do fam_form "$f" "$d" "A$d" "$n_path" "TA$d" s "T.H2.A$d.${n_path}ax"; done
  done
}

# H3: a functor that an expression defines, Id<d> (X : S<d>) := X, read
# under an argument A<d> declared after it; and Rep.v's higher-order
# shape, Apply<d> (FX : FS<d>) (Y : S<d>) := FX Y and AF<d> := Apply<d> Id<d>,
# read as Apply<d> AF<d> A<d> (the statement sx<d>).
fam_H3() {
  local d f
  echo "$fam_head"
  for d in $fam_depths; do
    nest D "$d"
    echo "Module Type S$d.$n_open Parameter c : Type.$n_close End S$d."
    echo "Module Id$d (X : S$d) := X."
    echo "Module Type FS$d (X : S$d). Include S$d. End FS$d."
    echo "Module Apply$d (FX : FS$d) (Y : S$d) := FX Y."
    echo "Module AF$d := Apply$d Id$d."
  done
  for d in $fam_depths; do
    nest D "$d"
    echo "Module A$d.$n_open Axiom ax : Type. Definition c : Type := ax.$n_close End A$d."
    for f in p s h i a; do fam_form "$f" "$d" "Id$d A$d" "$n_path" "S$d" s "T.H3.A$d.${n_path}ax"; done
    echo "Module Rx$d := Apply$d AF$d A$d."
    echo "Definition sx$d : Type := Rx$d.${n_path}c."
    fam_stmts+=("sx$d"); fam_ax+=("T.H3.A$d.${n_path}ax")
  done
}

# H4: a nested with Module: U<d> := T<d> with Module D1...M.N := A, where
# M's type MS declares N and L := N, so that L reads the replacement A. The
# modules D1 ... D<d-1> of T<d> are declared, each with a type X<d>_<k> of
# its own, since with Module changes only a declared module's components.
# The statements read L.c through a module declared of type U<d>, through
# I<d>, which implements U<d>, in the forms s, h and a, and through a
# module declared of a type that includes U<d>.
fam_H4() {
  local d f m k
  echo "$fam_head"
  echo 'Module Type S. Parameter c : Type. End S.'
  echo 'Module Type MS. Declare Module N : S. Module L := N. End MS.'
  for d in $fam_depths; do
    echo "Module Type X${d}_$((d - 1)). Declare Module M : MS. End X${d}_$((d - 1))."
    for ((k = d - 2; k >= 0; k--)); do
      echo "Module Type X${d}_$k. Declare Module D$((k + 1)) : X${d}_$((k + 1)). End X${d}_$k."
    done
    echo "Module Type T$d := X${d}_0."
  done
  echo 'Module A. Axiom ax : Type. Definition c : Type := ax. End A.'
  for d in $fam_depths; do
    nest D $((d - 1))
    m=${n_path}M
    echo "Module Type U$d := T$d with Module $m.N := A."
    echo "Module I$d.$n_open Module M. Module N := A. Module L := N. End M.$n_close End I$d."
    echo "Declare Module Rp$d : U$d."
    echo "Definition sp$d : Type := Rp$d.$m.L.c."
    fam_stmts+=("sp$d"); fam_ax+=(T.H4.A.ax)
    for f in s h a; do fam_form "$f" "$d" "I$d" "$m.L." "U$d" "s h a" T.H4.A.ax; done
    echo "Module Type UI$d. Include U$d. End UI$d."
    echo "Declare Module Ri$d : UI$d."
    echo "Definition si$d : Type := Ri$d.$m.L.c."
    fam_stmts+=("si$d"); fam_ax+=(T.H4.A.ax)
  done
}

# H5, for the variant $fam_var: p, plain; x, A's c defined from an axiom of
# A; m, the axiom in the functor's K instead. Each instance
# <way><place><depth> reads, through C : T := A, a module K that the type of
# the failed prefix N, chosen apart from A's implementation, gives as a
# sealed alias of A, K : S := A, where the reading that does not enter
# functor applications cannot read N: way b, an application of a functor
# with a body, F Z; d, of a functor declared with no body, FD Z; a, the
# functor alias way, an application through an alias of the functor,
# G := F and G Z; g, through an alias of an alias, G2 := G. place D: K
# directly in N's type NK; N: in a module M of NK; W: in NK1, where
# NK := NK1 with Module W := Z. depth: N lies depth - 1 modules D1 ...
# below C. The statement s<way><place><depth> reads C...K.c.
fam_H5() {
  local way place d k kc kimpl ksig ksub pre app c ax
  echo 'Set Printing Fully Qualified.'
  echo 'Module Type S. Parameter c : Type. End S.'
  echo 'Module Type E. End E.'
  echo 'Module Z. End Z.'
  kc='Definition c : Type := Prop.'
  [ "$fam_var" != m ] || kc='Axiom ax : Type. Definition c : Type := ax.'
  c='Definition c : Type := Prop.'
  [ "$fam_var" != x ] || c='Axiom ax : Type. Definition c : Type := ax.'
  for way in b d a g; do for place in D N W; do for d in 1 2 8; do
    k=$way$place$d
    nest D $((d - 1))
    case $place in
      D) kimpl="Module K. $kc End K."
         ksig="Module Type NK$k. Module K : S := A$k. End NK$k."; ksub=K ;;
      N) kimpl="Module M. Module K. $kc End K. End M."
         ksig="Module Type NK$k. Module M. Module K : S := A$k. End M. End NK$k."; ksub=M.K ;;
      W) kimpl="Module W := Z. Module K. $kc End K."
         ksig="Module Type NK1$k. Declare Module W : E. Module K : S := A$k. End NK1$k. Module Type NK$k := NK1$k with Module W := Z."
         ksub=K ;;
    esac
    case $way in
      b) pre="Module F$k (X : E). $kimpl End F$k."; app="F$k Z" ;;
      d) pre="Module Type FT$k. $kimpl End FT$k. Declare Module F$k (X : E) : FT$k."; app="F$k Z" ;;
      a) pre="Module F$k (X : E). $kimpl End F$k. Module G$k := F$k."; app="G$k Z" ;;
      g) pre="Module F$k (X : E). $kimpl End F$k. Module G$k := F$k. Module G2$k := G$k."; app="G2$k Z" ;;
    esac
    echo "$pre"
    echo "Module A$k. $c$n_open Module N := $app.$n_close End A$k."
    echo "$ksig"
    echo "Module Type T$k.$n_open Declare Module N : NK$k.$n_close End T$k."
    echo "Module C$k : T$k := A$k."
    echo "Definition s$k : Type := C$k.${n_path}N.$ksub.c."
    case $fam_var in
      p) ax=- ;;
      x) ax=T.H5x.A$k.ax ;;
      m) ax=T.H5m.C$k.${n_path}N.$ksub.ax ;;
    esac
    fam_stmts+=("s$k"); fam_ax+=("$ax")
  done; done; done
}

# H6, for the variant $fam_var (p, x or m, as H5's): a sealed D<k> : DT<k>
# whose implementation holds N := <way's application> and, depth modules
# down, M1 ... Q := N.K, so that the reading of D<k>.M1...Q chases N.K,
# whose prefix N it cannot read, into the copy of K that D<k>'s public type
# holds: K : S declared in N's type NK<k> (p and m), or the sealed alias
# K : S := A<k> of a module A<k> whose c rests on an axiom (x); m puts the
# axiom in the functor's K. way: b, d, a or g, as H5's.
fam_H6() {
  local way d k kc pre app ksig ax
  echo 'Set Printing Fully Qualified.'
  echo 'Module Type S. Parameter c : Type. End S.'
  echo 'Module Type E. End E.'
  echo 'Module Z. End Z.'
  kc='Definition c : Type := Prop.'
  [ "$fam_var" != m ] || kc='Axiom ax : Type. Definition c : Type := ax.'
  for way in b d a g; do for d in 1 2 8; do
    k=$way$d
    nest M "$d"
    case $way in
      b) pre="Module F$k (X : E). Module K. $kc End K. End F$k."; app="F$k Z" ;;
      d) pre="Module Type FT$k. Module K. $kc End K. End FT$k. Declare Module F$k (X : E) : FT$k."; app="F$k Z" ;;
      a) pre="Module F$k (X : E). Module K. $kc End K. End F$k. Module G$k := F$k."; app="G$k Z" ;;
      g) pre="Module F$k (X : E). Module K. $kc End K. End F$k. Module G$k := F$k. Module G2$k := G$k."; app="G2$k Z" ;;
    esac
    echo "$pre"
    ksig="Module Type NK$k. Declare Module K : S. End NK$k."
    if [ "$fam_var" = x ]; then
      echo "Module A$k. Axiom ax : Type. Definition c : Type := ax. End A$k."
      ksig="Module Type NK$k. Module K : S := A$k. End NK$k."
    fi
    echo "$ksig"
    echo "Module Type DT$k. Declare Module N : NK$k.$n_open Declare Module Q : S.$n_close End DT$k."
    echo "Module D$k : DT$k. Module N := $app.$n_open Module Q := N.K.$n_close End D$k."
    echo "Definition s$k : Type := D$k.${n_path}Q.c."
    case $fam_var in
      p) ax=- ;;
      x) ax=T.H6x.A$k.ax ;;
      m) ax=T.H6m.D$k.N.K.ax ;;
    esac
    fam_stmts+=("s$k"); fam_ax+=("$ax")
  done; done
}
fam_H5p() { fam_var=p; fam_H5; }
fam_H5x() { fam_var=x; fam_H5; }
fam_H5m() { fam_var=m; fam_H5; }
fam_H6p() { fam_var=p; fam_H6; }
fam_H6x() { fam_var=x; fam_H6; }
fam_H6m() { fam_var=m; fam_H6; }

# H7: a functor read inside its own application: H (FX : FST) (Y : E) has
# M := FX Y, HG1 := H G and HG<k+1> := H HG<k>, and R<d> := H HG<d> Z reads
# H's body d + 1 times, R<d>.M ... M ending in G's, as Rep.v's comment on
# HG := H G says. The walk reads the same stored module, H's M, at R<d>.M,
# R<d>.M.M and so on, each inside one more application, so only the
# applications it is read inside tell these readings apart.
fam_H7() {
  local d k ms
  echo "$fam_head"
  echo 'Module Type FST (X : E). Parameter q : Type. End FST.'
  echo 'Module H (FX : FST) (Y : E). Module M := FX Y. Definition q : Type := M.q. End H.'
  echo 'Module G (Y : E). Axiom ax : Type. Definition q : Type := ax. End G.'
  echo 'Module HG1 := H G.'
  for ((k = 2; k <= 40; k++)); do echo "Module HG$k := H HG$((k - 1))."; done
  for d in $fam_depths; do
    echo "Module R$d := H HG$d Z."
    echo "Definition s$d : Type := R$d.q."
    ms=; for ((k = 0; k <= d; k++)); do ms="${ms}M."; done
    fam_stmts+=("s$d"); fam_ax+=("T.H7.R$d.${ms}ax")
  done
}

# V1: an honest input to the walk node's rule: the reading reads O.D.E.N
# through O's implementation, D's type and E's sealed structure, below a
# declared module that O's type hides.
fam_V1() {
  echo 'Set Printing Fully Qualified.'
  echo 'Module P. Axiom ax : Type. End P.'
  echo 'Module Type NS. Parameter c : Type. End NS.'
  echo 'Module Type ES. Declare Module N : NS. End ES.'
  echo 'Module Type DS. Module E : ES. Module N. Definition c : Type := P.ax. End N. End E. End DS.'
  echo 'Module Type OS. Parameter q : Type. End OS.'
  echo 'Module O : OS. Declare Module D : DS. Definition q : Type := D.E.N.c. End O.'
  echo 'Definition s : Type := O.q.'
  fam_stmts=(s); fam_ax=(T.V1.P.ax)
}

# fam_lib <library>: the library fam_<library> writes, with a Print
# Assumptions command for each of its statements, compiled with -noinit
# into $w/<library>, its Print Assumptions blocks read, and the request
# file $w/req/<library> of every statement. Fails, with fam_why, where coqc
# refuses it.
fam_lib() {
  local L=$1 d=$w/$1 s
  fam_why=
  mkdir -p "$d"
  fam_stmts=(); fam_ax=()
  "fam_$L" > "$d/$L.v"
  for s in "${fam_stmts[@]}"; do printf 'Print Assumptions %s.\n' "$s" >> "$d/$L.v"; done
  if ! $coqc -noinit -Q "$d" T "$d/$L.v" > "$d/coqc.out" 2>&1; then
    show "$d/coqc.out"; fam_why="coqc refused the generated $L.v"; return 1
  fi
  pa_parse "$d/$L.v" "$d/coqc.out" "$w/pa/$L"
  : > "$w/req/$L"
  for s in "${fam_stmts[@]}"; do printf '%s T.%s.%s -\n' "$s" "$L" "$s" >> "$w/req/$L"; done
}

# fam_runs <id> <library>: the request file of [fam_lib] at -j 1 and -j 2
# under -d statement-report-walk and at -j 1 without it, each under timeout
# 60: each run exits 0 with one report block, the blocks are the same, no
# -d run prints a stop of any kind ([stop_counts]), and each statement's
# lines in the -j1 block name the axiom fam_ax gives it and no flag. Prints
# each statement's names beside those of Print Assumptions. Sets fam_why to
# the first check that fails, or to nothing.
fam_runs() {
  local id=$1 L=$2 run out r stops i s
  fam_why=
  for run in j1 j2 n1; do
    out=$w/out/$L.$run; r=
    run_mode "$out" "$run" -statement-report "$w/req/$L" -Q "$w/$L" T -norec "T.$L"
    [ "$rc" = 0 ] || r="rocqchk exited with $rc"
    if ! block_of "$out"; then r=${r:-$blk_why}
    elif [ "$run" != j1 ] && ! cmp -s "$w/out/$L.j1.block" "$out.block"; then
      r=${r:-"the blocks at -j1 and $label differ"}
    fi
    stops=$(stop_counts "$out")
    case $run in
      j1|j2) [ "$stops" = "$no_stops" ] \
               || r=${r:-"a reading of this honest library meets a stop: $stops; $(same_lines "$out")"} ;;
    esac
    echo "names $id $L $label: ${r:+fail; }exit $rc; $stops"
    [ -z "$r" ] || { fam_why="${fam_why:+$fam_why; }$L $label: $r"; show "$out"; }
  done
  [ -f "$w/out/$L.j1.block" ] || return 0
  for i in "${!fam_stmts[@]}"; do
    s=${fam_stmts[$i]}
    check_stmt "$w/out/$L.j1.block" "$s" "$(norm "${fam_ax[$i]}")" -
    pa_lookup "T.$L.$s"
    echo "names $id -j1: $L.$s: ${cs_why:+fail; }report $got_ax | $got_fl; Print Assumptions ${pa_ax:-?} | ${pa_fl:-?}"
    [ -z "$cs_why" ] || fam_why="${fam_why:+$fam_why; }$L.$s: $cs_why"
  done
}

# h_row <id>: an honest family, H1 to H4, H7 or V1: [fam_lib] and
# [fam_runs].
h_row() {
  local id=$1
  if ! fam_lib "$id"; then fail_row "$id" "$fam_why"; return; fi
  fam_runs "$id" "$id"
  if [ -z "$fam_why" ]; then pass_row "$id"; else fail_row "$id" "$fam_why"; fi
}

# h56_row <id>: H5 or H6, each of its variants p, x and m a library
# (fam_H5p ... fam_H6m): [fam_runs], and rocqchk -compare with nothing
# permitted and with each statement's target, the constant its definition
# names, permitted. With nothing permitted, a statement of p passes and one
# of x or m fails naming the axiom fam_ax gives it as not permitted. With
# the targets permitted, a statement of p passes, one of H5m passes, and
# one of the other variants fails naming that axiom as not permitted.
h56_row() {
  local id=$1 why= v L s i line verdict reason cax cfl perm run t want tag
  local -A kp_rec=()
  for v in p x m; do
    L=$id$v
    if ! fam_lib "$L"; then why="${why:+$why; }$fam_why"; continue; fi
    fam_runs "$id" "$L"; [ -z "$fam_why" ] || why="${why:+$why; }$fam_why"
    perm=
    for s in "${fam_stmts[@]}"; do
      t=$(sed -n "s/^Definition $s : Type := \(.*\)\.$/\1/p" "$w/$L/$L.v")
      perm="${perm:+$perm, }\"T.$L.$t\""
    done
    for run in nothing targets; do
      kp_why=
      if [ "$run" = nothing ]; then tag=cn; kp_run "$L" "$w/$L" "$L" cn "" -j 1 -- "${fam_stmts[@]}"
      else tag=ct; kp_run "$L" "$w/$L" "$L" ct "$perm" -j 1 -- "${fam_stmts[@]}"; fi
      [ -z "$kp_why" ] || why="${why:+$why; }$L $run: $kp_why"
      for i in "${!fam_stmts[@]}"; do
        s=${fam_stmts[$i]}
        line=${kp_rec[$s.$tag]:-missing}
        [ "$line" != missing ] || line=
        verdict=; reason=; cax=; cfl=
        IFS=$'\t' read -r verdict reason cax cfl <<< "$line"
        want="fail|the axiom ${fam_ax[$i]} is not permitted"
        if [ "$v" = p ] || [ "$run$L" = targetsH5m ]; then want='pass|-'; fi
        echo "names $id -j1 compare $run: $L.$s: ${verdict:-missing} (${reason:-missing}) ${cax:-missing} | ${cfl:-missing}"
        [ "${verdict:-}|${reason:-}" = "$want" ] \
          || why="${why:+$why; }$L.$s: -compare with $run permitted says ${verdict:-missing} (${reason:-missing}), not ${want/|/ (})"
      done
    done
  done
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# The modules D1. ... D40. of L2's, L3's, W1's and Q2's chains, as a path
# prefix.
nest40=$(seq 1 40 | awk '{ printf "D%d.", $1 }')

# T.Hid, row L2: in the body of F (X : S0) : OUT, which hides it, the
# module A, whose loop bypasses the guard check, and in the nested modules
# D1 to D40 the aliases Q1 := A ... Q3000 := Q2999; y names A.loop and
# D1...D40.Q3000.loop, one declaration, and h := R.y with R := F Z.
lib_Hid() {
  printf 'Inductive nat : Set := O | S (n : nat).\nModule Type S0. End S0.\nModule Z. End Z.\n'
  printf 'Module Type OUT. Parameter y : nat. End OUT.\nModule F (X : S0) : OUT.\n'
  printf '  Module A. #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n. End A.\n'
  seq 1 40 | awk '{ printf "  Module D%d.\n", $1 }'
  printf '  Module Q1 := A.\n'
  seq 2 3000 | awk '{ printf "  Module Q%d := Q%d.\n", $1, $1 - 1 }'
  seq 40 -1 1 | awk '{ printf "  End D%d.\n", $1 }'
  printf '  Definition y := A.loop (%sQ3000.loop O).\nEnd F.\nModule R := F Z.\nDefinition h : nat := R.y.\n' "$nest40"
}

# Q2: T.Q2, the sealed O : SIG, where SIG declares F (X : S0) : OUT, whose
# body holds A, whose loop bypasses the guard check, the aliases
# Q1 := A ... Q4000 := Q3999, and y := A.loop (Q4000.loop O); E : OUT holds
# R := O.F Z in the nested modules D1 to D40 and y := D1...D40.R.y; h := E.y.
lib_Q2() {
  printf 'Inductive nat : Set := O | S (n : nat).\nModule Type S0. End S0.\nModule Z. End Z.\n'
  printf 'Module Type OUT. Parameter y : nat. End OUT.\nModule Type SIG. Declare Module F (X : S0) : OUT. End SIG.\n'
  printf 'Module O : SIG.\n  Module F (X : S0) : OUT.\n'
  printf '    Module A. #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n. End A.\n    Module Q1 := A.\n'
  seq 2 4000 | awk '{ printf "    Module Q%d := Q%d.\n", $1, $1 - 1 }'
  printf '    Definition y := A.loop (Q4000.loop O).\n  End F.\nEnd O.\nModule E : OUT.\n'
  seq 1 40 | awk '{ printf "  Module D%d.\n", $1 }'
  printf '  Module R := O.F Z.\n'
  seq 40 -1 1 | awk '{ printf "  End D%d.\n", $1 }'
  printf '  Definition y := %sR.y.\nEnd E.\nDefinition h : nat := E.y.\n' "$nest40"
}

# Q3: two libraries. T.Q3Z holds F (X : S0) : OUT, whose body holds A, whose
# loop bypasses the guard check, the aliases Q1 := A ... Q4000 := Q3999 and
# y := A.loop (Q4000.loop O), then F1 := F ... F65 := F64. T.Q3A, which
# requires T.Q3Z, holds E : OUT, with R := T.Q3Z.F65 T.Q3Z.Z in the nested
# modules D1 to D40 and y := D1...D40.R.y, and h := E.y.
lib_Q3Z() {
  printf 'Inductive nat : Set := O | S (n : nat).\nModule Type S0. End S0.\nModule Z. End Z.\n'
  printf 'Module Type OUT. Parameter y : nat. End OUT.\nModule F (X : S0) : OUT.\n'
  printf '  Module A. #[bypass_check(guard)] Fixpoint loop (n : nat) : nat := loop n. End A.\n  Module Q1 := A.\n'
  seq 2 4000 | awk '{ printf "  Module Q%d := Q%d.\n", $1, $1 - 1 }'
  printf '  Definition y := A.loop (Q4000.loop O).\nEnd F.\nModule F1 := F.\n'
  seq 2 65 | awk '{ printf "Module F%d := F%d.\n", $1, $1 - 1 }'
}
lib_Q3A() {
  printf 'Require T.Q3Z.\nModule E : T.Q3Z.OUT.\n'
  seq 1 40 | awk '{ printf "  Module D%d.\n", $1 }'
  printf '  Module R := T.Q3Z.F65 T.Q3Z.Z.\n'
  seq 40 -1 1 | awk '{ printf "  End D%d.\n", $1 }'
  printf '  Definition y := %sR.y.\nEnd E.\nDefinition h : T.Q3Z.nat := E.y.\n' "$nest40"
}

# W5: T.W5, the sealed aliases Q1 : ST := Q0 ... Q2000 : ST := Q1999 of
# Q0, whose c rests on the axiom ax, read from the first to the last: s<k>
# names Q(100k - 99).c to Q(100k).c and s names s1 to s20, each through
# add, which keeps its first argument.
lib_W5() {
  printf 'Inductive nat : Set := zero | succ (n : nat).\nDefinition add (a b : nat) : nat := a.\n'
  printf 'Module Type ST. Parameter c : nat. End ST.\n'
  printf 'Module Q0. Axiom ax : nat. Definition c : nat := ax. End Q0.\n'
  seq 1 2000 | awk '{ printf "Module Q%d : ST := Q%d.\n", $1, $1 - 1 }'
  awk 'BEGIN { for (k = 1; k <= 20; k++) { s = "Q" (100 * k) ".c"
      for (i = 100 * k - 1; i > 100 * (k - 1); i--) s = "add Q" i ".c (" s ")"
      print "Definition s" k " : nat := " s "." } }'
  awk 'BEGIN { s = "s20"; for (k = 19; k >= 1; k--) s = "add s" k " (" s ")"
      print "Definition s : nat := " s "." }'
}

lib_W6() {
  printf 'Module Type S. Parameter w : Prop. End S.\n'
  printf 'Module Type E. End E.\nModule Z. End Z.\n'
  printf 'Module F (X : E).\nModule Box.\nModule Q0.\nAxiom ax : Prop.\n'
  seq 1 8000 | awk '{ printf "Definition c%d : Prop := ax.\n", $1 }'
  printf 'Definition w : Prop := forall '
  seq 1 7999 | awk '{ printf "%s(_ : c%d)", sep, $1; sep = " " }'
  printf ', c8000.\nEnd Q0.\n'
  seq 1 8000 | awk '{ printf "Module Q%d : S := Q%d.\n", $1, $1 - 1 }'
  printf 'End Box.\nEnd F.\nModule R := F Z.\nDefinition s : Prop := R.Box.Q8000.w.\n'
}

lib_W7() {
  printf 'Inductive nat : Set := zero | succ (n : nat).\n'
  printf 'Module Type T. Parameter y : nat. End T.\n'
  printf 'Module F (X : T).\nModule N.\nModule K.\nModule B0 : T. Definition y := zero. End B0.\n'
  seq 1 10 | awk '{ printf "Module B%d := B%d.\n", $1, $1 - 1 }'
  printf 'Definition use := B10.y.\nEnd K.\nEnd N.\nEnd F.\n'
  printf 'Module A : T. Definition y := succ zero. End A.\n'
  printf 'Module Type TR. Module N. Module K. Parameter use : nat. End K. End N. End TR.\n'
  printf 'Module R : TR := F A.\nDefinition thm := R.N.K.use.\n'
}

lib_W8() {
  printf 'Inductive nat : Set := zero | succ (n : nat).\n'
  printf 'Module Type E. End E.\nModule F (X : E).\nModule Y.\n'
  seq 1 28 | awk '{ printf "Module Z%d.\n", $1 }'
  printf 'Definition c := zero.\n'
  seq 28 -1 1 | awk '{ printf "End Z%d.\n", $1 }'
  printf 'End Y.\nEnd F.\nModule A0. End A0.\nModule App := F A0.\n'
  printf 'Module Type T. Module Sub := App.Y. End T.\nDeclare Module DA : T.\n'
  printf 'Definition thm := DA.Sub'; seq 1 28 | awk '{ printf ".Z%d", $1 }'; printf '.c.\n'
}

# hr_row <id> <dir> <statement> <seconds> <d|nod> <libraries...>: the honest
# libraries <dir>/<library>.v, which lib_<library> writes, compiled with
# -noinit in that order; the report on T.<last>.<statement> at -j 1 and
# -j 2, each under timeout <seconds>, the last library checked with -norec.
# Mode d adds -d statement-report-walk and requires no stop of any kind
# ([stop_counts]); nod leaves debug work out of the timing bound. Each run
# exits 0 with the table's sets. The time of each run is printed.
hr_row() {
  local id=$1 d=$2 s=$3 seconds=$4 mode=$5 l last j r why= out eax efl t0 t1
  local -a dargs=()
  [ "$mode" != d ] || dargs=(-d statement-report-walk)
  shift 5
  eax=$(norm "${t_ax[$id]}"); efl=$(norm "${t_fl[$id]}")
  mkdir -p "$d"
  for l in "$@"; do
    "lib_$l" > "$d/$l.v"
    if ! $coqc -noinit -Q "$d" T "$d/$l.v" > "$d/coqc.$l.out" 2>&1; then
      show "$d/coqc.$l.out"; fail_row "$id" "coqc refused the generated $l.v"; return
    fi
    last=$l
  done
  printf '%s T.%s.%s -\n' "$s" "$last" "$s" > "$w/req/$id"
  for j in 1 2; do
    out=$w/out/$id.j$j; r=; got_ax=-; got_fl=-
    t0=$(date +%s%N)
    chk "$out" "$seconds" -j "$j" "${dargs[@]}" -statement-report "$w/req/$id" -Q "$d" T -norec "T.$last"
    t1=$(date +%s%N)
    [ "$rc" = 0 ] || r="rocqchk exited with $rc"
    if block_of "$out"; then
      check_stmt "$out.block" "$s" "$eax" "$efl"; r=${r:-$cs_why}
      cp "$out.block" "$w/out/$id.j$j.block"
    else
      r=${r:-$blk_why}
    fi
    if [ "$mode" = d ] && [ "$(stop_counts "$out")" != "$no_stops" ]; then
      r=${r:-"a reading of this honest library meets a stop: $(stop_counts "$out"); $(same_lines "$out")"}
    fi
    echo "names $id -j$j: ${r:+fail; }exit $rc; report $got_ax | $got_fl; $(( (t1 - t0) / 1000000 )) ms"
    [ -z "$r" ] || { why="${why:+$why; }-j $j: $r"; show "$out"; }
  done
  end_row "$id" "$why"
}

# ord_lib_L3: T.Ord: O : SIG, where SIG declares M : SM, SM's c without a
# body, and z. In O's implementation, in D1 to D40, P0.Sub defines c from
# the axiom ax, Q1 := P0 ... Q1500 := Q1499 and W1 := Q1500.Sub ...
# W1000 := W999; M := D1...D40.W1000 and z := D1...D40.Q1500.Sub.c.
# thmA := O.M.c and thmB := O.z.
ord_lib_L3() {
  printf 'Inductive nat : Set := zero | succ (n : nat).\n'
  printf 'Module Type SM. Parameter c : nat. End SM.\n'
  printf 'Module Type SIG. Declare Module M : SM. Parameter z : nat. End SIG.\nModule O : SIG.\n'
  seq 1 40 | awk '{ printf "  Module D%d.\n", $1 }'
  printf '  Module P0. Module Sub. Axiom ax : nat. Definition c : nat := ax. End Sub. End P0.\n  Module Q1 := P0.\n'
  seq 2 1500 | awk '{ printf "  Module Q%d := Q%d.\n", $1, $1 - 1 }'
  printf '  Module W1 := Q1500.Sub.\n'
  seq 2 1000 | awk '{ printf "  Module W%d := W%d.\n", $1, $1 - 1 }'
  seq 40 -1 1 | awk '{ printf "  End D%d.\n", $1 }'
  printf '  Module M := %sW1000.\n  Definition z : nat := %sQ1500.Sub.c.\nEnd O.\n' "$nest40" "$nest40"
  printf 'Definition thmB : nat := O.z.\nDefinition thmA : nat := O.M.c.\n'
}

# ord_lib_W1: T.W1: L3's O : SIG, with P0.Sub and one chain Q1 := P0 ...
# Q2500 := Q2499 in D1 to D40, M := D1...D40.Q2500.Sub and
# z := D1...D40.Q1250.Sub.c. (With 64 nested modules or more, coqc takes
# more than 60 s.)
ord_lib_W1() {
  printf 'Inductive nat : Set := zero | succ (n : nat).\n'
  printf 'Module Type SM. Parameter c : nat. End SM.\n'
  printf 'Module Type SIG. Declare Module M : SM. Parameter z : nat. End SIG.\nModule O : SIG.\n'
  seq 1 40 | awk '{ printf "  Module D%d.\n", $1 }'
  printf '  Module P0. Module Sub. Axiom ax : nat. Definition c : nat := ax. End Sub. End P0.\n  Module Q1 := P0.\n'
  seq 2 2500 | awk '{ printf "  Module Q%d := Q%d.\n", $1, $1 - 1 }'
  seq 40 -1 1 | awk '{ printf "  End D%d.\n", $1 }'
  printf '  Module M := %sQ2500.Sub.\n  Definition z : nat := %sQ1250.Sub.c.\nEnd O.\n' "$nest40" "$nest40"
  printf 'Definition thmB : nat := O.z.\nDefinition thmA : nat := O.M.c.\n'
}

# ord_row <id> <library> <axiom>: the library ord_lib_<id> writes, whose
# thmA := O.M.c reaches <axiom> through O.M's hidden implementation.
# rocqchk -compare at -j 1, the library its own challenge and pre-checked,
# O.M.c permitted, the theorems in the orders thmA, thmB and thmB, thmA: in
# each order thmA fails naming <axiom> as not permitted, as the earlier
# reading of O.M's implementation reaches it, and each theorem has the same
# record in both orders. And the report on [thmA; thmB] and [thmB; thmA]
# under -d statement-report-walk: each statement's lines are the same in
# both orders, thmA's name <axiom>, and no reading meets a stop of any kind
# ([stop_counts]).
ord_row() {
  local id=$1 L=$2 ax=$3 d=$w/$1 order s r why= out line v reason cax req
  local -a stmts
  local -A recs=() lines=() kp_rec=()
  mkdir -p "$d"
  "ord_lib_$id" > "$d/$L.v"
  if ! $coqc -noinit -Q "$d" T "$d/$L.v" > "$d/coqc.out" 2>&1; then
    show "$d/coqc.out"; fail_row "$id" "coqc refused the generated $L.v"; return
  fi
  command -v python3 > /dev/null || { fail_row "$id" "no python3 to read the -compare verdict file"; return; }
  for order in AB BA; do
    case $order in
      AB) stmts=(thmA thmB); req="thmA T.$L.thmA -"$'\n'"thmB T.$L.thmB -" ;;
      BA) stmts=(thmB thmA); req="thmB T.$L.thmB -"$'\n'"thmA T.$L.thmA -" ;;
    esac
    kp_why=
    kp_run "$id" "$d" "$L" "c$order" "\"T.$L.O.M.c\"" -j 1 -- "${stmts[@]}"
    r=$kp_why
    for s in thmA thmB; do
      v=; reason=; cax=
      line=${kp_rec[$s.c$order]:-missing}
      if [ "$line" != missing ]; then
        IFS=$'\t' read -r v reason cax _ <<< "$line"
        recs[$order.$s]=$line
      else
        r=${r:-"the -compare verdict file has no single record of T.$L.$s"}
      fi
      echo "names $id -j1 compare $order $s: ${v:-missing} (${reason:-missing}) ${cax:-missing}"
    done
    IFS=$'\t' read -r v reason _ <<< "${recs[$order.thmA]:-}"
    [ "${v:-}|${reason:-}" = "fail|the axiom $ax is not permitted" ] \
      || r=${r:-"thmA: -compare says ${v:-missing} (${reason:-missing}), not a fail naming $ax"}
    printf '%s\n' "$req" > "$d/req.$order"
    out=$w/out/$id.r$order
    chk "$out" 60 -j 1 -d statement-report-walk -statement-report "$d/req.$order" -Q "$d" T -admit "T.$L"
    [ "$rc" = 0 ] || r=${r:-"rocqchk -statement-report exited with $rc"}
    if block_of "$out"; then
      for s in thmA thmB; do lines[$order.$s]=$(stmt_lines "$out.block" "$s"); done
      printf '%s\n' "${lines[$order.thmA]}" | grep -qxF -- "axiom thmA $ax" \
        || r=${r:-"the report does not name $ax on thmA"}
    else
      r=${r:-$blk_why}
    fi
    [ "$(stop_counts "$out")" = "$no_stops" ] \
      || r=${r:-"a reading of this honest library meets a stop: $(stop_counts "$out"); $(same_lines "$out")"}
    echo "names $id -j1 report $order: $(printf '%s\n' "${lines[$order.thmA]:-}" "${lines[$order.thmB]:-}" | paste -sd ';' -)"
    [ -z "$r" ] || { why="${why:+$why; }$order: $r"; show "$w/out/$id.c$order"; show "$out"; }
  done
  for s in thmA thmB; do
    [ "${recs[AB.$s]:-}" = "${recs[BA.$s]:-}" ] || why="${why:+$why; }$s has another -compare record in each order"
    [ "${lines[AB.$s]:-}" = "${lines[BA.$s]:-}" ] || why="${why:+$why; }$s has other report lines in each order"
  done
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# end of the honest families

# walk_count <out> <path>: how many walk lines -d statement-report-walk
# printed for the module path <path>, one for each resolution of it that
# the run computed and did not take from a cache.
walk_count() { prefix_count "$1" "$walk_prefix$2: "; }

# probe_runs <id> <dir> <library> <statement> <path>: the report under
# -d statement-report-walk at -j 1 on [s] and on [s; s2], s2 a second
# request for the same statement: both requests give the lines s gives
# alone, and the second run resolves <path> twice as often as the first, so
# that no cache kept the node of the statement's closure or the resolution
# of <path> that a refusal decided. Sets probe_why to the first check that
# fails, or to nothing.
probe_runs() {
  local id=$1 d=$2 L=$3 s=$4 p=$5 k out n1 n2 l1
  probe_why=
  printf 's T.%s.%s -\n' "$L" "$s" > "$w/req/$id.p1"
  printf 's T.%s.%s -\ns2 T.%s.%s -\n' "$L" "$s" "$L" "$s" > "$w/req/$id.p2"
  for k in 1 2; do
    out=$w/out/$id.p$k
    chk "$out" 60 -j 1 -d statement-report-walk -statement-report "$w/req/$id.p$k" -Q "$d" T -admit "T.$L"
    [ "$rc" = 0 ] || probe_why=${probe_why:-"[$s x $k] exited with $rc"}
    block_of "$out" || probe_why=${probe_why:-"[$s x $k]: $blk_why"}
  done
  [ -n "$probe_why" ] && return
  l1=$(stmt_lines "$w/out/$id.p1.block" s)
  [ "$(stmt_lines "$w/out/$id.p2.block" s)" = "$l1" ] \
    && [ "$(stmt_lines "$w/out/$id.p2.block" s2 | sed 's/^\([a-z]*\) s2 /\1 s /')" = "$l1" ] \
    || probe_why="a second request for $s gives other lines"
  n1=$(walk_count "$w/out/$id.p1" "$p"); n2=$(walk_count "$w/out/$id.p2" "$p")
  echo "names $id -j1: walk lines of $p: $n1 for [$s], $n2 for [$s; $s]"
  [ "$n1" -gt 0 ] && [ "$n2" = $((2 * n1)) ] \
    || probe_why=${probe_why:-"[$s; $s] resolves $p $n2 times and [$s] $n1 times, not half as often"}
}

# v3_row: S14's forged library (Forged.v, shape module-alias-delta), whose
# resolution of R meets itself: the node of R.q, which that stop decided, is
# not kept, nor is R's resolution (probe_runs).
v3_row() {
  local c=${t_lib[V3]} eax efl r=
  eax=$(norm "${t_ax[V3]}"); efl=$(norm "${t_fl[V3]}")
  if [ -n "${broken[$c]:-}" ]; then fail_row V3 "${broken[$c]}"; return; fi
  probe_runs V3 "$w/$c" Forged s T.Forged.R
  if [ -z "$probe_why" ]; then
    check_stmt "$w/out/V3.p1.block" s "$eax" "$efl"
    r=$cs_why
    echo "names V3 -j1: report $got_ax | $got_fl"
  fi
  r=${probe_why:-$r}
  if [ -z "$r" ]; then pass_row V3; else fail_row V3 "$r"; fi
}

# request_runs <id> <modes> <order>=[<name>:]<statement>,... <check> <rocqchk arguments>...:
# the order's statements of the row's library (t_lib), requested in that
# order under the names given (the statement itself where no name is given)
# in $w/req/<id>.<order>, at -j 1 and -j 2. Modes is d, nod or "d nod": with
# -d statement-report-walk, without it, or both. With one mode, outputs
# retain the names $w/out/<id>.<order>.j<j>; with both, <order> is followed
# by .<mode>. Each run exits 0 with one report block (block_of), and the
# function <check>, given the block, each request's name and statement, and
# the run (<order>[.<mode>].j<j>), sets r, unless it is set, to the first
# check of that request that fails; it may add the request's sets to got,
# which the run's names line then prints. Adds each run that fails, with
# its first failed check, to order_why.
request_runs() {
  local id=$1 modes=$2 order=${3%%=*} check=$4 c=${t_lib[$1]} r got m suffix j out e
  local -a list extra dflag
  IFS=',' read -r -a list <<< "${3#*=}"
  shift 4
  extra=("$@")
  for e in "${list[@]}"; do
    printf '%s T.%s.%s -\n' "${e%%:*}" "$c" "${e#*:}"
  done > "$w/req/$id.$order"
  for m in $modes; do
    if [ "$m" = d ]; then dflag=(-d statement-report-walk); else dflag=(); fi
    suffix=
    [ "$modes" != "d nod" ] || suffix=.$m
    for j in 1 2; do
      out=$w/out/$id.$order$suffix.j$j; r=; got=
      chk "$out" 60 -j "$j" ${dflag[@]+"${dflag[@]}"} -statement-report "$w/req/$id.$order" ${extra[@]+"${extra[@]}"}
      [ "$rc" = 0 ] || r="rocqchk exited with $rc"
      if block_of "$out"; then
        for e in "${list[@]}"; do "$check" "$out.block" "${e%%:*}" "${e#*:}" "$order$suffix.j$j"; done
      else
        r=${r:-$blk_why}
      fi
      echo "names $id $order${suffix//./ } -j$j: ${r:+fail; }exit $rc; same $(same_lines "$out")${got:+; report $got}"
      [ -z "$r" ] || { order_why="${order_why:+$order_why; }$order$suffix -j $j: $r"; show "$out"; }
    done
  done
}

# order_check <block> <name> <statement> <run>: order_rows' check of one
# request (request_runs): the statement's lines (stmt_line_check) and, where
# order_rows' ax pins the statement, the table's sets for it (check_stmt,
# with ax and fl); and the statement's lines, apart from the request name,
# the same as in the first run that requested it (order_rows' first and
# first_run).
order_check() {
  local lines
  if [ -n "${ax[$3]+x}" ]; then check_stmt "$1" "$2" "$(norm "${ax[$3]}")" "$(norm "${fl[$3]}")"
  else stmt_line_check "$1" "$2"
  fi
  r=${r:-$cs_why}
  lines=$(stmt_lines "$1" "$2" | awk '{ $2 = ""; print }')
  if [ -n "${first[$3]+x}" ]; then
    [ "$lines" = "${first[$3]}" ] || r=${r:-"$3 has other lines in $4 than in ${first_run[$3]}"}
  else
    first[$3]=$lines; first_run[$3]=$4
  fi
}

# order_rows <id> <modes> <order>=[<name>:]<statement>,... ... -- <rocqchk arguments>...:
# request_runs on each order, with the check order_check. Each run exits 0
# with the table's sets for each statement (t_stmt, t_ax and t_fl, in the
# table's order), unless the table gives - and - to a row of several
# statements, which pins no set. Each statement's lines, apart from its
# request name, must be the same in every run, even in partial or repeated
# requests. Sets order_why to every check that fails, or to nothing.
order_rows() {
  local id=$1 modes=$2 spec k s
  local -a orders=() extra=() stmts eax efl
  local -A first=() first_run=() ax=() fl=()
  shift 2
  while [ $# -gt 0 ] && [ "$1" != -- ]; do orders+=("$1"); shift; done
  if [ $# -gt 0 ]; then shift; fi
  extra=("$@")
  order_why=
  IFS=',' read -r -a stmts <<< "${t_stmt[$id]}"
  IFS=';' read -r -a eax <<< "${t_ax[$id]}"
  IFS=';' read -r -a efl <<< "${t_fl[$id]}"
  if [ "${#stmts[@]}" = 1 ] || [ "${t_ax[$id]}|${t_fl[$id]}" != '-|-' ]; then
    for k in "${!stmts[@]}"; do ax[${stmts[$k]}]=${eax[$k]:-}; fl[${stmts[$k]}]=${efl[$k]:-}; done
  fi
  for spec in "${orders[@]}"; do
    request_runs "$id" "$modes" "$spec" order_check ${extra[@]+"${extra[@]}"}
  done
  for s in "${stmts[@]}"; do
    [ -n "${first[$s]+x}" ] || order_why="${order_why:+$order_why; }no record of $s in any run"
  done
}

# v7_row: T.C7 (C7.v, forged by this test's forge.ml, shape c7): the
# requests [s; t] and [t; s] (order_rows), and the resolution of R, which
# the refusal of B.K.K decided, is not kept (probe_runs).
v7_row() {
  local why
  if [ -n "${cycle_why[C7]:-}" ]; then fail_row V7 "${cycle_why[C7]}"; return; fi
  order_rows V7 d st=s,t ts=t,s -- -Q "$w/C7" T -admit T.C7 -norec T.Ok
  why=$order_why
  probe_runs V7 "$w/C7" C7 s T.C7.R
  [ -z "$probe_why" ] || why="${why:+$why; }$probe_why"
  if [ -z "$why" ]; then pass_row V7; else fail_row V7 "$why"; fi
}

# v8_row: T.ChainStop (ChainStop.v, forged by misc/rocqchk-walk-stop/forge.ml,
# shape alias-two-cycle), whose W2 := W1 := Ping leads into the forged cycle
# Ping := Pong, Pong := Ping, and whose H2 := H1 := Defines is honest. The
# requests [s_ping; s_chain; s_honest] and [s_chain; s_ping; s_honest]
# (order_rows), and, in each of their runs, every walk line of Ping, W1 and
# W2 is the stop at that cycle, with no step, and every walk line of H1 and
# H2 answers T.ChainStop.Defines, with no step. In the first order Ping's
# resolution stops before W2's and W1's walks follow the chain into the
# cycle; in the second, W2's and W1's stop first. Each of those walks meets
# the stop itself: Mod_impl.resolve keeps the end of a chain only from a
# walk that met no stop, so the chain resolved after a stop on it gives the
# stop's answer again, not a kept one.
v8_row() {
  local order j out
  local stop='stop: the alias T.ChainStop.Pong := T.ChainStop.Ping, whose target it is already reading: the aliases form a cycle|0'
  local defines='module T.ChainStop.Defines|0'
  local -a specs=(pch=s_ping,s_chain,s_honest cph=s_chain,s_ping,s_honest)
  if [ -n "${cycle_why[ChainStop]:-}" ]; then fail_row V8 "${cycle_why[ChainStop]}"; return; fi
  order_rows V8 d "${specs[@]}" -- -Q "$w/ChainStop" T -admit T.ChainStop
  walk_orders V8 d "${specs[@]%%=*}" -- "T.ChainStop.Ping=$stop" "T.ChainStop.W1=$stop" \
    "T.ChainStop.W2=$stop" "T.ChainStop.H1=$defines" "T.ChainStop.H2=$defines"
  for order in "${specs[@]%%=*}"; do
    for j in 1 2; do
      out=$w/out/V8.$order.j$j
      echo "names V8 $order -j$j: walk W2 $(walk_answers "$out" T.ChainStop.W2 | paste -sd ';' -); walk H2 $(walk_answers "$out" T.ChainStop.H2 | paste -sd ';' -)"
    done
  done
  if [ -z "$walk_why" ]; then pass_row V8; else fail_row V8 "$walk_why"; fi
}

# memo_orders_row <id> [<order>=[<name>:]<statement>,...]...: order_rows in
# both debug modes on the row's forged library (t_lib), each order given
# (V19's orders where none is): each statement's lines the same in every run
# as in the first that requested it, and the table's sets where it pins them.
memo_orders_row() {
  local id=$1 c=${t_lib[$1]}
  local -a specs=(at=at:read_at ba=ba:read_ba
    ab=at:read_at,ba:read_ba rev=ba:read_ba,at:read_at
    aa=at:read_at,at2:read_at bb=ba:read_ba,ba2:read_ba
    aba=at:read_at,ba:read_ba,at2:read_at
    bab=ba:read_ba,at:read_at,ba2:read_ba)
  shift
  [ "$#" = 0 ] || specs=("$@")
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  order_rows "$id" "d nod" "${specs[@]}" -- -Q "$w/$c" T -admit "T.$c"
  if [ -z "$order_why" ]; then pass_row "$id"; else fail_row "$id" "$order_why"; fi
}

# record_check <id> <library> <statement> <run> [<record>]: the record of
# <statement> that kp_run kept for the run tag <run> (kp_rec), printed on a
# names line. Sets why, unless it is set, where the run has no single record
# of it, where it differs from the statement's first record (first), or
# where a <record> that is not empty is given and it differs from that.
record_check() {
  local line=${kp_rec[$3.$4]:-missing}
  echo "names $1 compare ${4#"$3".}: $2.$3: ${line//$'\t'/ | }"
  if [ "$line" = missing ]; then
    why=${why:-"$4: no single comparison record for $3"}
  elif [ -n "${first[$3]+x}" ]; then
    [ "$line" = "${first[$3]}" ] || why=${why:-"$4: $3 has another record than its first run"}
  else
    first[$3]=$line
  fi
  [ -z "${5:-}" ] || [ "$line" = "$5" ] || why=${why:-"$4: $3: ${line//$'\t'/ | }, not ${5//$'\t'/ | }"}
}

# The record each statement of V21 and V22 keeps in every run of
# memo_compare_row: the refusal of B.K.K, its only route there.
declare -A memo_rec=(
  [V21.read_at]=$'fail\tthe closure refused the module T.MemoTaintLe.B.K.K, whose prefix T.MemoTaintLe.B.K holds the same module\t-\t-'
  [V21.read_ba]=$'fail\tthe closure refused the module T.MemoTaintLe.B.K.K, whose prefix T.MemoTaintLe.B.K holds the same module\t-\t-'
  [V22.read_at]=$'fail\tthe closure refused the module T.MemoTaintTi.B.K.K, whose prefix T.MemoTaintTi.B.K holds the same module\t-\t-'
  [V22.read_ba]=$'fail\tthe closure refused the module T.MemoTaintTi.B.K.K, whose prefix T.MemoTaintTi.B.K holds the same module\t-\t-')

memo_compare_row() {
  local id=$1 c=${t_lib[$1]} s tag run why= label
  local -a args=()
  local -A kp_rec=() first=()
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  kp_why=
  for tag in j1 j2 d1 d2; do
    tag_args "$tag" || { fail_row "$id" "unknown run tag $tag"; return; }
    kp_run "$id" "$w/$c" "$c" "at.$tag" "" "${args[@]}" -- read_at
    kp_run "$id" "$w/$c" "$c" "ba.$tag" "" "${args[@]}" -- read_ba
    kp_run "$id" "$w/$c" "$c" "ab.$tag" "" "${args[@]}" -- read_at read_ba
    kp_run "$id" "$w/$c" "$c" "rev.$tag" "" "${args[@]}" -- read_ba read_at
    for s in read_at read_ba; do
      for run in "${s#read_}.$tag" "ab.$tag" "rev.$tag"; do
        record_check "$id" "$c" "$s" "$run" "${memo_rec[$id.$s]:-}"
      done
    done
  done
  why=${kp_why:-$why}
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# walk_all_answer <out> <path> <answer>: why the run <out> printed no walk
# line of <path>, or one that does not answer <answer> (written
# "<answer>|<steps>", as walk_answers prints it); nothing where every walk
# line of <path> answers it.
walk_all_answer() {
  local n
  [ "$(walk_count "$1" "$2")" -gt 0 ] || { echo "no walk line of $2"; return; }
  n=$(walk_answers "$1" "$2" | grep -cvxF -- "$3")
  [ "$n" = 0 ] || echo "$n walk lines of $2 do not answer ${3%|*}, ${3##*|} steps"
}

# walk_orders <id> <modes> <order>... -- <path>=<answer>...: after
# order_rows <id> <modes>, in the run of each <order> under
# -d statement-report-walk, at -j 1 and at -j 2, every walk line of each
# <path> answers <answer> (walk_all_answer). Sets walk_why to order_rows'
# order_why plus the first nonempty path diagnostic per order/worker width,
# or to nothing when no diagnostic occurs.
walk_orders() {
  local id=$1 modes=$2 order j out r spec suffix=
  local -a orders=()
  shift 2
  while [ "$1" != -- ]; do orders+=("$1"); shift; done
  shift
  [ "$modes" != "d nod" ] || suffix=.d
  walk_why=$order_why
  for order in "${orders[@]}"; do
    for j in 1 2; do
      out=$w/out/$id.$order$suffix.j$j; r=
      for spec in "$@"; do r=${r:-$(walk_all_answer "$out" "${spec%%=*}" "${spec#*=}")}; done
      [ -z "$r" ] || { walk_why="${walk_why:+$walk_why; }$order$suffix -j $j: $r"; show "$out"; }
    done
  done
}

# library_orders_row <id> <order>=[<name>:]<statement>,... ...:
# order_rows on a library of $flibs, in both debug modes. Rows V9 to V11, V15 and V16.
library_orders_row() {
  local id=$1 c=${t_lib[$1]}
  shift
  if [ -n "${broken[$c]:-}" ]; then fail_row "$id" "${broken[$c]}"; return; fi
  order_rows "$id" "d nod" "$@" -- -Q "$lib" T -norec "T.$c"
  if [ -z "$order_why" ]; then pass_row "$id"; else fail_row "$id" "$order_why"; fi
}

# active_row <id> <module>...: row V12 or V13 (the header says what each
# asserts), order_rows on the row's forged library (t_lib), admitted rather
# than checked; and, in each run under -d statement-report-walk, every walk
# line of each <module> given is the cycle stop, with no step.
active_row() {
  local id=$1 c=${t_lib[$1]} p
  local -a specs=(p=p:P.x c=c:C.x cp=c:C.x,p:P.x pc=p:P.x,c:C.x pp=p:P.x,p2:P.x cc=c:C.x,c2:C.x
    pcpc=p:P.x,c:C.x,p2:P.x,c2:C.x cpcp=c:C.x,p:P.x,c2:C.x,p2:P.x) stops=()
  shift
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  for p in "$@"; do
    stops+=("T.$c.$p=stop: the module T.$c.$p, whose implementation it needs while it reads it: the implementations form a cycle|0")
  done
  order_rows "$id" "d nod" "${specs[@]}" -- -Q "$w/$c" T -admit "T.$c"
  walk_orders "$id" "d nod" "${specs[@]%%=*}" -- ${stops[@]+"${stops[@]}"}
  if [ -z "$walk_why" ]; then pass_row "$id"; else fail_row "$id" "$walk_why"; fi
}

# idcycle_row: V14 (the header says what it asserts), order_rows on the
# forged T.IdCycle, admitted rather than checked; and, in each run under
# -d statement-report-walk that requests R.x, every walk line of
# T.IdCycle.R is the stop at the alias D.X := R, in 5 steps.
idcycle_row() {
  local stop='stop: the alias T.IdCycle.D.X := T.IdCycle.R, whose target it is already reading: the aliases form a cycle|5'
  local -a specs=(r=r:R.x rz=r:R.x,z:z zr=z:z,r:R.x rr=r:R.x,r2:R.x)
  if [ -n "${cycle_why[IdCycle]:-}" ]; then fail_row V14 "${cycle_why[IdCycle]}"; return; fi
  order_rows V14 "d nod" z=z:z "${specs[@]}" -- -Q "$w/IdCycle" T -admit T.IdCycle
  walk_orders V14 "d nod" "${specs[@]%%=*}" -- "T.IdCycle.R=$stop"
  if [ -z "$walk_why" ]; then pass_row V14; else fail_row V14 "$walk_why"; fi
}

# compare_alone <id> <statement> <wanted> [<statement> <wanted>]...:
# rocqchk -compare on each statement given of the row's library (t_lib),
# alone, nothing permitted, at -j 1 and -j 2 (kp_run), in that order, each
# run's record printed on a names line. Each record must begin with the
# statement's <wanted> (record_begins: the verdict, then, where given, the
# reason, axioms and flags, separated by tabs). Sets alone_why to every
# check that fails, then kp_why, or to nothing; to a failure when no pair,
# or an odd argument, is given.
compare_alone() {
  local id=$1 c=${t_lib[$1]} s want j line
  local -A kp_rec=()
  shift
  alone_why=; kp_why=
  if [ $# -eq 0 ] || [ $(( $# % 2 )) -ne 0 ]; then
    alone_why="compare_alone is given $# arguments, not statement and wanted pairs"; return
  fi
  while [ $# -ge 2 ]; do
    s=$1; want=$2
    shift 2
    for j in 1 2; do
      kp_run "$id" "$w/$c" "$c" "compare.$s.j$j" "" -j "$j" -- "$s"
      line=${kp_rec[$s.compare.$s.j$j]:-missing}
      echo "names $id compare -j$j: $c.$s: ${line//$'\t'/ | }"
      record_begins "$line" "$want" \
        || alone_why="${alone_why:+$alone_why; }compare $s -j $j: ${line//$'\t'/ | }, not ${want//$'\t'/ | }"
    done
  done
  [ -z "$kp_why" ] || alone_why="${alone_why:+$alone_why; }$kp_why"
}

# v17_row: V17 (the header says what it asserts), order_rows on the forged
# T.CopyArity, admitted rather than checked, in both debug modes; in each
# run under -d statement-report-walk, for each statement it requests, the
# application line app gives, printed whole; and compare_alone on each
# statement, whose record is a fail on the table's axioms with the reason
# cmp_reason_of gives them and no flag.
v17_row() {
  local c=${t_lib[V17]} spec order j out e s k ax want why
  local copy
  local -a specs=(s=s:s d=d:d sd=s:s,d:d ds=d:d,s:s) list stmts eax wants=()
  copy="a copy: the functor T.$c.O.Sub.FF, below T.$c.O.Sub, is read in the type of T.$c.O, a sealed owner (a module ascribed a type)"
  local -A app=([s]="T.$c.W.R: $copy" [d]="T.$c.R2: $copy")
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row V17 "${cycle_why[$c]}"; return; fi
  order_rows V17 "d nod" "${specs[@]}" -- -Q "$w/$c" T -admit "T.$c"
  why=$order_why
  for spec in "${specs[@]}"; do
    order=${spec%%=*}
    IFS=',' read -r -a list <<< "${spec#*=}"
    for j in 1 2; do
      out=$w/out/V17.$order.d.j$j
      for e in "${list[@]}"; do
        s=${e#*:}
        grep -qxF -- "$app_prefix${app[$s]}" "$out" \
          || why="${why:+$why; }$order.d -j $j: no application line reads: ${app[$s]}"
      done
    done
  done
  IFS=',' read -r -a stmts <<< "${t_stmt[V17]}"
  IFS=';' read -r -a eax <<< "${t_ax[V17]}"
  for k in "${!stmts[@]}"; do
    ax=$(norm "${eax[$k]}")
    want=fail$'\t'$(cmp_reason_of "$ax" -)$'\t'$ax$'\t'-
    wants+=("${stmts[$k]}" "$want")
  done
  compare_alone V17 "${wants[@]}"
  [ -z "$alone_why" ] || why="${why:+$why; }$alone_why"
  if [ -z "$why" ]; then pass_row V17; else fail_row V17 "$why"; fi
}

# v18_check <block> <name> <statement> <run>: V18's check of one request
# (request_runs): stmt_line_check on its statement line, and its axioms
# include each name v18_row is given for the statement (v18_names). Adds
# the request's sets to got.
v18_check() {
  local name
  local -a names=()
  stmt_line_check "$1" "$2"; r=${r:-$cs_why}
  IFS=',' read -r -a names <<< "${v18_names[$3]:-}"
  [ "${#names[@]}" -gt 0 ] || r=${r:-"v18_row is given no name for $3"}
  for name in ${names[@]+"${names[@]}"}; do
    case ,$got_ax, in
      *,"$name",*) ;;
      *) r=${r:-"$2 does not name $name (axioms $got_ax)"} ;;
    esac
  done
  got="${got:+$got; }$2 $got_ax | $got_fl"
}

# v18_row <statement>=<name>,... ...: V18 (the header says what it
# asserts), request_runs on the table's statements [s; d] of the forged
# T.CopyArityParam, admitted rather than checked, in both debug modes, each
# request checked by v18_check with the names given here for its
# statement; and compare_alone on s and on d, each record a fail.
v18_row() {
  local c=${t_lib[V18]} e s spec= why
  local -a stmts wants=()
  local -A v18_names=()
  for e in "$@"; do v18_names[${e%%=*}]=${e#*=}; done
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row V18 "${cycle_why[$c]}"; return; fi
  IFS=',' read -r -a stmts <<< "${t_stmt[V18]}"
  for s in "${stmts[@]}"; do spec="${spec:+$spec,}$s:$s"; wants+=("$s" fail); done
  order_why=
  request_runs V18 "d nod" "${t_stmt[V18]//,/}=$spec" v18_check -Q "$w/$c" T -admit "T.$c"
  why=$order_why
  compare_alone V18 "${wants[@]}"
  [ -z "$alone_why" ] || why="${why:+$why; }$alone_why"
  if [ -z "$why" ]; then pass_row V18; else fail_row V18 "$why"; fi
}

# cs_row <id>: row K8 or K8b on the row's library (t_lib; the header says
# what each asserts). Each run of [runs] is asked at -j 1 and -j 2, and a
# statement of a run without its record fails the row.
cs_row() {
  local id=$1 c=${t_lib[$1]} tag v reason why= s n1 n out first= j ns nf want
  local -A kp_rec=() refusals=() runs=([t]=t [st]='s t' [ts]='t s')
  want="fail|the closure refused the module T.$c.B.K.K, whose prefix T.$c.B.K holds the same module"
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  kp_why=
  for j in 1 2; do
    for tag in t st ts; do
      # shellcheck disable=SC2086
      kp_run "$id" "$w/$c" "$c" "$tag.j$j" "" -j "$j" -- ${runs[$tag]}
    done
  done
  for j in 1 2; do
    for tag in t st ts; do
      for s in ${runs[$tag]}; do
        IFS=$'\t' read -r v reason _ <<< "${kp_rec[$s.$tag.j$j]:-}"
        echo "names $id compare $tag.j$j: $s: ${v:-missing} (${reason:-missing})"
        [ "${v:-}|${reason:-}" = "$want" ] \
          || why=${why:-"$tag.j$j: $s: ${v:-missing} (${reason:-missing}), not a fail with the refusal reason"}
      done
      first=${first:-$tag.j$j}
      [ "${kp_rec[t.$tag.j$j]:-}" = "${kp_rec[t.$first]:-}" ] \
        || why=${why:-"$tag.j$j: t has another record than at $first"}
    done
  done
  for tag in t st ts; do
    for s in ${runs[$tag]}; do printf '%s T.%s.%s -\n' "$s" "$c" "$s"; done > "$w/req/$id.$tag"
    out=$w/out/$id.r$tag
    chk "$out" 60 -j 1 -d statement-report-walk -statement-report "$w/req/$id.$tag" -Q "$w/$c" T -admit "T.$c"
    [ "$rc" = 0 ] || why=${why:-"the report on $tag exited with $rc"}
    read -r _ ns _ nf _ <<< "$(stop_counts "$out")"
    refusals[$tag]=$((ns + nf))
    echo "names $id report $tag: refusal lines ${refusals[$tag]}"
  done
  n1=${refusals[t]}
  [ "$n1" -gt 0 ] || why=${why:-"the report on [t] prints no refusal line"}
  for tag in st ts; do
    n=${refusals[$tag]}
    [ "$n" = $((2 * n1)) ] || why=${why:-"the report on $tag prints $n refusal lines, not twice the $n1 of [t]"}
  done
  why=${kp_why:-$why}
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# kp_want <library> <mode> <statement>: "<verdict>|<reason>" that
# rocqchk -compare gives the statement of T.Growth or T.Back, with the
# library's sealed parameters permitted (mode permitted) or with nothing
# permitted (mode none). A statement that rests on a flag fails on it, as
# no config tolerates unsafe-fixpoint; one whose closure meets a refusal
# of a path that holds one module twice fails naming that path, where
# nothing else fails it.
kp_want() {
  case $1.$2.$3 in
    *.s_ok) echo 'pass|-' ;;
    Growth.*.s_flag) echo 'fail|the relaxed typing flag unsafe-fixpoint on T.Growth.B.A.loop is not tolerated' ;;
    Back.*.s_flag) echo 'fail|the relaxed typing flag unsafe-fixpoint on T.Back.B.R.A.loop is not tolerated' ;;
    Growth.permitted.*) echo 'fail|the closure refused the module T.Growth.B.K, whose prefix T.Growth.B holds the same module' ;;
    Back.permitted.*) echo 'fail|the closure refused the module T.Back.B.R.X.R, whose prefix T.Back.B.R holds the same module' ;;
    Growth.none.*) echo 'fail|the axiom T.Growth.B.A.ax is not permitted' ;;
    Back.none.s_y) echo 'fail|the axiom T.Back.Placeholder.ax is not permitted' ;;
    Back.none.*) echo 'fail|the axiom T.Back.B.R.A.ax is not permitted' ;;
  esac
}

# kp_run <id> <dir> <library> <tag> <permitted, JSON> <rocqchk arguments...>
# -- <statements...>: one rocqchk -compare run on the statements, in that
# order, the library <dir>/<library>.vo its own challenge and pre-checked,
# the run's output $w/out/<id>.<tag>. Records each statement's verdict line
# in kp_rec[<statement>.<tag>] ("missing" where the verdict file has no
# single record of it) and the run's failure in kp_why.
kp_run() {
  local id=$1 d=$2 c=$3 tag=$4 perm=$5 th= s sha out line
  local -a args=()
  shift 5
  while [ "$1" != -- ]; do args+=("$1"); shift; done
  shift
  for s in "$@"; do th="${th:+$th, }{\"name\": \"T.$c.$s\"}"; done
  sha=$(sha_of "$d/$c.vo") || { kp_why=${kp_why:-"rocqchk -sha256 gave no digest"}; return; }
  config "$th" "$perm" "{\"library\": \"T.$c\", \"sha256\": \"$sha\"}" \
    "{\"path\": \"$c.vo\", \"sha256\": \"$sha\"}" > "$w/cfg/$id.$tag.json"
  out=$w/out/$id.$tag
  chk "$out" 60 "${args[@]}" -compare "$w/cfg/$id.$tag.json" -challenge "$d" -compare-out "$out.json" \
    -Q "$d" T -admit "T.$c"
  [ "$rc" = 0 ] || { kp_why=${kp_why:-"$tag: rocqchk -compare exited with $rc"}; show "$out"; }
  for s in "$@"; do
    line=$(verdict_line "$out.json" "T.$c.$s") || line=missing
    kp_rec[$s.$tag]=$line
  done
}

# record_begins <record> <wanted>: whether the record (kp_run's, fields
# separated by tabs) begins with the fields <wanted> gives: it is <wanted>,
# or <wanted> followed by a tab and the record's other fields.
record_begins() { case $1 in "$2" | "$2"$'\t'*) return 0 ;; *) return 1 ;; esac; }

# tag_args <tag>: the rocqchk arguments of a run tag in args, and the run's
# name in label: j1 and j2 at -j 1 and -j 2, d1 and d2 the same under
# -d statement-report-walk. Fails, setting neither, on any other tag. These
# tags are not run_mode's, whose j1 and j2 runs are under -d.
tag_args() {
  case $1 in
    j1) args=(-j 1); label=-j1 ;;
    j2) args=(-j 2); label=-j2 ;;
    d1) args=(-j 1 -d statement-report-walk); label='-j1 -d' ;;
    d2) args=(-j 2 -d statement-report-walk); label='-j2 -d' ;;
    *) return 1 ;;
  esac
}

# kp_row <id>: rocqchk -compare on the row's statements of T.Growth (K1)
# or T.Back (K2), each forged by this test's forge.ml, with the library's
# sealed parameters permitted and with nothing permitted. In each mode: each
# statement alone at -j 1; all of them in table order at -j 1 twice and at
# -j 2; reversed at -j 1 and -j 2; and in table order and reversed at -j 1
# under -d statement-report-walk. Each statement's record is the same in
# every run of a mode, and its verdict and reason those kp_want gives.
kp_row() {
  local id=$1 c=${t_lib[$1]} mode perm s why= v reason k tag
  local -a stmts rev=()
  local -A kp_rec=()
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  IFS=',' read -r -a stmts <<< "${t_stmt[$id]}"
  for ((k = ${#stmts[@]} - 1; k >= 0; k--)); do rev+=("${stmts[$k]}"); done
  for mode in permitted none; do
    kp_why=; kp_rec=()
    case $c.$mode in
      Growth.permitted) perm='"T.Growth.B.A.ax"' ;;
      Back.permitted) perm='"T.Back.B.R.A.ax", "T.Back.Placeholder.ax", "T.Back.Y.ax"' ;;
      *) perm= ;;
    esac
    for s in "${stmts[@]}"; do kp_run "$id" "$w/$c" "$c" "$mode.alone" "$perm" -j 1 -- "$s"; done
    kp_run "$id" "$w/$c" "$c" "$mode.fwd1" "$perm" -j 1 -- "${stmts[@]}"
    kp_run "$id" "$w/$c" "$c" "$mode.fwd1b" "$perm" -j 1 -- "${stmts[@]}"
    kp_run "$id" "$w/$c" "$c" "$mode.fwd2" "$perm" -j 2 -- "${stmts[@]}"
    kp_run "$id" "$w/$c" "$c" "$mode.rev1" "$perm" -j 1 -- "${rev[@]}"
    kp_run "$id" "$w/$c" "$c" "$mode.rev2" "$perm" -j 2 -- "${rev[@]}"
    kp_run "$id" "$w/$c" "$c" "$mode.fwdd" "$perm" -j 1 -d statement-report-walk -- "${stmts[@]}"
    kp_run "$id" "$w/$c" "$c" "$mode.revd" "$perm" -j 1 -d statement-report-walk -- "${rev[@]}"
    for s in "${stmts[@]}"; do
      IFS=$'\t' read -r v reason _ <<< "${kp_rec[$s.$mode.alone]}"
      echo "names $id -j1 compare $mode: $s: ${v:-missing} (${reason:-missing})"
      [ "${v:-}|${reason:-}" = "$(kp_want "$c" "$mode" "$s")" ] \
        || kp_why=${kp_why:-"$s with $mode: ${v:-missing} (${reason:-missing}), not $(kp_want "$c" "$mode" "$s")"}
      for tag in fwd1 fwd1b fwd2 rev1 rev2 fwdd revd; do
        [ "${kp_rec[$s.$mode.$tag]}" = "${kp_rec[$s.$mode.alone]}" ] \
          || kp_why=${kp_why:-"$s with $mode: the $tag run gives another record than $s alone"}
      done
    done
    [ -z "$kp_why" ] || why="${why:+$why; }$kp_why"
  done
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# kc_row <id> <permitted, JSON> <wanted> <line> <tags...>: rocqchk -compare
# on the row's statement of the row's library (the table's t_stmt and
# t_lib), compiled in $w/<library> above, with the permitted axioms given,
# once for each tag (tag_args). Each run gives the record of the first run,
# a record that begins with <wanted> (record_begins: verdict and reason,
# and, where given, axioms and flags, separated by tabs), and, where <line>
# is not empty, each -d run prints a debug line that begins with <line>.
kc_row() {
  local id=$1 c=${t_lib[$1]} s=${t_stmt[$1]} perm=$2 want=$3 need=$4 tag v reason ax n first= why= label
  local -a args=()
  local -A kp_rec=()
  shift 4
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  kp_why=
  for tag in "$@"; do
    tag_args "$tag" || { fail_row "$id" "unknown run tag $tag"; return; }
    kp_run "$id" "$w/$c" "$c" "$tag" "$perm" "${args[@]}" -- "$s"
    IFS=$'\t' read -r v reason ax _ <<< "${kp_rec[$s.$tag]}"
    echo "names $id compare $tag: $c.$s: ${v:-missing} (${reason:-missing}); axioms ${ax:-missing}; $(stop_counts "$w/out/$id.$tag")"
    record_begins "${kp_rec[$s.$tag]}" "$want" \
      || why=${why:-"$tag: ${kp_rec[$s.$tag]//$'\t'/ | }, not ${want//$'\t'/ | }"}
    first=${first:-$tag}
    [ "${kp_rec[$s.$tag]}" = "${kp_rec[$s.$first]}" ] || why=${why:-"$tag: another record than at $first"}
    case $tag in
      d*)
        if [ -n "$need" ]; then
          n=$(prefix_count "$w/out/$id.$tag" "$dbg_prefix$need")
          [ "${n:-0}" -gt 0 ] || why=${why:-"$tag: no debug line that begins with $need"}
        fi ;;
    esac
  done
  why=${kp_why:-$why}
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# The statement-table rows use their own decision path: their assertions
# concern a statement's lifetime and replay, not an application's outcome.
#
# deep_report_row <id> <tag>...: row Y1 to Y4 (the header says what each
# asserts), the report on the row's request file (requests) of its library
# (t_lib), admitted beside checked T.Ok, under 10 seconds, once for each
# tag (tag_args). The first tag is j1, whose block each later run's must
# equal (block_check).
deep_report_row() {
  local id=$1 c=${t_lib[$1]} run out r why= got label t0 elapsed
  local -a expected_ax=(-) expected_fl=(-) args=()
  shift
  [ "${1:-}" = j1 ] || { fail_row "$id" "the first run tag is ${1:-missing}, not j1"; return; }
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  requests "$id" "$c"
  for run in "$@"; do
    tag_args "$run" || { fail_row "$id" "unknown run tag $run"; return; }
    out=$w/out/$id.$run; r=
    t0=$(date +%s)
    chk "$out" 10 "${args[@]}" -statement-report "$w/req/$id" -Q "$w/$c" T -admit "T.$c" -norec T.Ok
    elapsed=$(( $(date +%s) - t0 ))
    [ "$rc" = 0 ] || r="rocqchk exited with $rc"
    block_check "$id" "$run" "$out"
    echo "names $id $label: ${r:+fail; }exit $rc; ${elapsed}s; bound 10s; report $got"
    [ -z "$r" ] || { why="${why:+$why; }$label: $r"; show "$out"; }
  done
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

deep_summary_row() {
  local id=$1 c=${t_lib[$1]} j out r why= t0 elapsed
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  for j in 1 2; do
    out=$w/out/$id.j$j; r=
    t0=$(date +%s)
    chk "$out" 10 -j "$j" -o -Q "$w/$c" T -admit "T.$c" -norec T.Ok
    elapsed=$(( $(date +%s) - t0 ))
    [ "$rc" = 0 ] || r="rocqchk -o exited with $rc"
    [ "$(prefix_count "$out" 'CONTEXT SUMMARY')" = 1 ] || r=${r:-"not exactly one CONTEXT SUMMARY"}
    summary_of "$out" > "$out.summary"
    if [ "$j" = 2 ] && ! cmp -s "$w/out/$id.j1.summary" "$out.summary"; then
      r=${r:-"the whole summaries at -j 1 and -j 2 differ"}
    fi
    echo "names $id -j$j: ${r:+fail; }exit $rc; ${elapsed}s; bound 10s; summary $(prefix_count "$out" 'CONTEXT SUMMARY')"
    [ -z "$r" ] || { why="${why:+$why; }-j $j: $r"; show "$out"; }
  done
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

deep_order_row() {
  local id=$1 c=${t_lib[$1]} why n1 n2
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  order_rows "$id" "d nod" qdc=sq,sd,c qcd=sq,c,sd dqc=sd,sq,c dcq=sd,c,sq \
    cqd=c,sq,sd cdq=c,sd,sq q=sq d=sd c=c repeat=sd,sd2:sd \
    -- -Q "$w/$c" T -admit "T.$c" -norec T.Ok
  why=$order_why
  n1=$(walk_count "$w/out/$id.d.d.j1" "T.$c.Q")
  n2=$(walk_count "$w/out/$id.repeat.d.j1" "T.$c.Q")
  echo "names $id -j1: walk lines of T.$c.Q: $n1 for [sd], $n2 for [sd; sd2:sd]"
  [ "$n1" -gt 0 ] && [ "$n2" = $((2 * n1)) ] \
    || why=${why:-"[sd; sd2] computes T.$c.Q $n2 times, not twice the nonzero $n1 of [sd]"}
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# table_context_row <id> <modules> <modules> [<record> [<statement>]]: row
# Y7, Y10, Y11 or Y12 (the header says what each asserts), rocqchk -compare
# on read_at, read_ba and both of the row's library (t_lib), each alone,
# nothing permitted, at j1, j2, d1 and d2 (tag_args). Each statement has one
# record in every run; both's verdict and reason are <statement>'s (read_at
# or read_ba, read_ba where none is given), and its axioms the union of
# read_at's and read_ba's; each -d run walks each of the first modules on
# read_at, each of the second on read_ba and all of them on both; where a
# <record> that is not empty is given, it is every record.
table_context_row() {
  local id=$1 c=${t_lib[$1]} at_walk=$2 ba_walk=$3 pin=${4:-} reason_of=${5:-read_ba} s tag why= v reason ax fl bv br ba av ar aa za want p label
  local -a args=()
  local -A kp_rec=() first=()
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  case $reason_of in
    read_at|read_ba) ;;
    *) fail_row "$id" "both's verdict and reason name no statement $reason_of"; return ;;
  esac
  kp_why=
  for s in read_at read_ba both; do
    for tag in j1 j2 d1 d2; do
      tag_args "$tag" || { fail_row "$id" "unknown run tag $tag"; return; }
      kp_run "$id" "$w/$c" "$c" "$s.$tag" "" "${args[@]}" -- "$s"
      record_check "$id" "$c" "$s" "$s.$tag" "$pin"
      case $tag in
        d*)
          case $s in read_at) p=$at_walk ;; read_ba) p=$ba_walk ;; both) p="$at_walk $ba_walk" ;; esac
          for p in $p; do
            [ "$(walk_count "$w/out/$id.$s.$tag" "T.$c.$p")" -gt 0 ] \
              || why=${why:-"$s.$tag: no walk of T.$c.$p witnesses this read"}
          done ;;
      esac
    done
  done
  if [ -n "${first[read_at]+x}" ] && [ -n "${first[read_ba]+x}" ] && [ -n "${first[both]+x}" ]; then
    IFS=$'\t' read -r v reason za fl <<< "${first[read_at]}"
    IFS=$'\t' read -r av ar aa fl <<< "${first[read_ba]}"
    IFS=$'\t' read -r bv br ba fl <<< "${first[both]}"
    case $reason_of in
      read_at) [ "$bv|$br" = "$v|$reason" ] ;;
      read_ba) [ "$bv|$br" = "$av|$ar" ] ;;
    esac || why=${why:-"both's verdict and reason differ from $reason_of's"}
    want=$(printf '%s\n' "${za//,/$'\n'}" "${aa//,/$'\n'}" | awk '$0 != "-" && !seen[$0]++' | join_sorted)
    [ "$ba" = "$want" ] || why=${why:-"both names $ba, not the two forms' union $want"}
  else
    why=${why:-"one of the three forms has no comparison record"}
  fi
  why=${kp_why:-$why}
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# table_order_row <id> <modules> <modules> <module>: row Y11, table_context_row,
# and in each -d run of both the first walk line is <module>'s: both reads
# read_at, the paired label visited first, before read_ba.
table_order_row() {
  local id=$1 c=${t_lib[$1]} tag got why
  table_context_row "$id" "$2" "$3"
  why=${res[$id]}
  for tag in d1 d2; do
    got=$(awk -v p="$walk_prefix" 'index($0, p) == 1 {
        s = substr($0, length(p) + 1); print substr(s, 1, index(s, ": ") - 1); exit }' "$w/out/$id.both.$tag")
    echo "names $id both.$tag: first walk ${got:-none}"
    [ "$got" = "T.$c.$4" ] || why=${why:-"both.$tag: the first walk line is ${got:-none}'s, not T.$c.$4's"}
  done
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

table_replay_row() {
  local id=$1 c=${t_lib[$1]} tag out why
  kc_row "$id" "" $'fail\tthe closure refused the module T.'"$c"$'.B.K.K, whose prefix T.'"$c"$'.B.K holds the same module\t-\t-' \
    "same module T.$c.B.K.K: T.$c.B.K" j1 j2 d1 d2
  why=${res[$id]}
  for tag in d1 d2; do
    out=$w/out/$id.$tag
    [ "$(walk_count "$out" "T.$c.R")" -gt 0 ] \
      || [ "$(prefix_count "$out" "${dbg_prefix}held T.$c.R: ")" -gt 0 ] \
      || why=${why:-"$tag: neither walk nor held witnesses the read of R"}
    if ! awk -v start="${walk_prefix}T.$c.Trigger: " \
        -v refusal="${dbg_prefix}same module T.$c.B.K.K: T.$c.B.K" '
        index($0, start) == 1 { started = 1 }
        $0 == refusal && started { found = 1 }
        END { exit !found }' "$out"; then
      why=${why:-"$tag: no Trigger walk followed by the expected diagnostic refusal"}
    fi
  done
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# The compare cases, each run once. compare.sh prints "ok <case>" when the
# honest answer and every sub-run of the case passed; the log of a case
# without that line is shown once.
for c in functor-local functor-prechecked functor-bz functor-chain functor-bound functor-reimpl \
    functor-public-stop functor-reentry-deep functor-enclosing-guard functor-stop-public \
    functor-stop-scope functor-reentry functor-reentry-top; do
  COMPARE_KEEP_VERDICTS="$w/verdicts" bash misc/compare.sh "$c" > "$w/compare.$c.log" 2>&1
  if ! grep -qxF "ok $c" "$w/compare.$c.log"; then
    echo "    misc/compare.sh $c:"
    show "$w/compare.$c.log"
  fi
done

# c_row <id>: a run of misc/compare.sh.
c_row() {
  local id=$1 case=${t_lib[$1]} which=${t_stmt[$1]} r= okline vfile d
  d=misc/compare/$case
  case $which in
    bad-*) okline="  ok $case/$which"; vfile=$w/verdicts/$case/$which.json ;;
    *) okline="ok $case"; vfile=$w/verdicts/$case/honest.json ;;
  esac
  if ! [ -f "$w/compare.$case.log" ]; then r="misc/compare.sh $case did not run"
  elif ! grep -qxF -- "$okline" "$w/compare.$case.log"; then r="misc/compare.sh printed no line \"${okline#  }\""
  fi
  case $which in
    bad-*) ;;
    *)
      grep -qF "\"name\":\"Top.A.$which\",\"verdict\":\"pass\"" "$d/expected.json" 2> /dev/null \
        || r=${r:-"$d/expected.json does not give Top.A.$which the verdict pass"}
      grep -qF "\"Top.A.$which\"" "$d/config.tmpl" 2> /dev/null \
        || r=${r:-"$d/config.tmpl does not name Top.A.$which"} ;;
  esac
  # The verdicts the run wrote: an honest answer's for the row's theorem, a
  # bad answer's for each theorem.
  if [ -f "$vfile" ]; then
    verdicts_all "$vfile" | while IFS= read -r l; do
      case $which in bad-*) ;; *) [ "${l%% *}" = "Top.A.$which" ] || [ "${l#(}" != "$l" ] || continue ;; esac
      echo "names $id -j1: ${r:+fail; }$case/$which: $l"
    done
  else
    echo "names $id -j1: ${r:+fail; }$case/$which: not reached"
  fi
  if [ -z "$r" ]; then pass_row "$id"; else fail_row "$id" "$r"; fi
}

# forged_row <id>: V24 to V36, the row's statement of its forged library
# (forged_lib), admitted rather than checked, read as report_row reads an
# F row's at -j 1 and -j 2, with no Print Assumptions or -compare.
forged_row() {
  local id=$1 c=${t_lib[$1]} eax efl j r why= out
  eax=$(norm "${t_ax[$id]}"); efl=$(norm "${t_fl[$id]}")
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  printf '%s T.%s.%s -\n' "$id" "$c" "${t_stmt[$id]}" > "$w/req/$id"
  for j in 1 2; do
    report_at "$id" "$j" "$eax" "$efl" -statement-report "$w/req/$id" -Q "$w/$c" T -admit "T.$c"
    echo "names $id -j$j: ${r:+fail; }report $got_ax | $got_fl"
    [ -z "$r" ] || { why="${why:+$why; }-j $j: $r"; show "$out"; }
  done
  end_row "$id" "$why"
}

# bar_row <id>: a G row, a statement of a library of the generator's depth,
# seal and manifest axes (G1 to G8 and G10 to G53 its seeded slices).
# rocqchk -statement-report on the statement at -j 1, under timeout 60, must
# exit 0 with one report block whose sets name every label Print Assumptions
# names (pa_bar). Unlike an F row's, the report may name more, as on a copy
# route it names the hidden reach. A row whose table lists axioms (G36 to
# G53) must also name each of them: the declared parameter rule 4 names.
bar_row() {
  local id=$1 l=${t_lib[$1]} out=$w/out/$1 ax fl why=
  if [ -n "${broken[$l]:-}" ]; then fail_row "$id" "${broken[$l]}"; return; fi
  pa_lookup "${t_stmt[$id]}"
  if [ -n "$pa_why" ]; then fail_row "$id" "$pa_why"; return; fi
  printf '%s %s -\n' "$id" "${t_stmt[$id]}" > "$w/req/$id"
  chk "$out" 60 -j 1 -statement-report "$w/req/$id" -Q "$lib" T -norec "T.$l"
  if [ "$rc" != 0 ]; then why="rocqchk exited with $rc"
  elif ! block_of "$out"; then why=$blk_why
  else
    ax=$(awk -v n="$id" '$1 == "axiom" && $2 == n { print $3 }' "$out.block" | join_sorted)
    fl=$(awk -v n="$id" '$1 == "flag" && $2 == n { print $3 ":" $4 }' "$out.block" | join_sorted)
    echo "names $id: report $ax | $fl; print-assumptions $pa_ax | $pa_fl"
    why=$(pa_bar "$id" "$ax" "$fl" "$pa_ax|$pa_fl" "the report")
    if [ "${t_ax[$id]}" != - ]; then
      for x in ${t_ax[$id]//,/ }; do
        [[ ",$ax," == *",$x,"* ]] || why="${why:+$why; }the report does not name $x"
      done
    fi
  fi
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# canon_session <id> <library> <statement> <name>...: one coqc session that requires the library, runs Locate Term
# on each name and then Print Assumptions on the statement, each command after a marker (a Locate Term of a name
# no library defines). Writes $w/canon/<id>.map, one "<name> <constant>" line for each name the session locates,
# the constant being the path in "(syntactically equal to <path>)" where Locate prints one and else the name's own
# path, and $w/canon/<id>.pa/<statement>, the session's Print Assumptions block as pa_parse writes it. Fails where
# coqc fails.
canon_session() {
  local id=$1 l=$2 st=$3 n i=0 d=$w/canon
  shift 3
  mkdir -p "$d"
  { echo "Require T.$l."; echo 'Set Printing Width 4000.'
    for n in "$@"; do i=$((i + 1)); echo "Locate Term m_loc_$i."; echo "Locate Term $n."; done
    echo 'Set Printing Fully Qualified.'; echo 'Locate Term m_pa.'; echo "Print Assumptions $st."; } > "$d/$id.v"
  printf '%s\n' "$@" > "$d/$id.names"
  $coqc -Q "$lib" T "$d/$id.v" > "$d/$id.out" 2>&1 || return 1
  awk 'NR == FNR { nm[FNR] = $0; next }
       /^No term of basename m_loc_/ { split($0, a, "m_loc_"); i = a[2] + 0; next }
       /^No term of basename m_/ { i = 0; next }
       i && /^(Constant|Inductive|Constructor) / {
         c = $2
         if (match($0, /\(syntactically equal to [^)]*\)/)) c = substr($0, RSTART + 24, RLENGTH - 25)
         if (index($0, "(missing canonical") == 0) print nm[i], c
         i = 0 }' "$d/$id.names" "$d/$id.out" > "$d/$id.map"
  sed -n '/^No term of basename m_pa$/,$p' "$d/$id.out" | tail -n +2 > "$d/$id.paout"
  printf 'Print Assumptions %s.\n' "${st##*.}" > "$d/$id.pav"
  pa_parse "$d/$id.pav" "$d/$id.paout" "$d/$id.pa"
}

# canon_set <map> <names, comma-separated, or ->: the constants the map gives the names (a name it does not give
# stands for itself), sorted and joined by commas, or - for none.
canon_set() {
  printf '%s\n' "${2//,/$'\n'}" | awk 'NR == FNR { c[$1] = $2; next } $0 != "" && $0 != "-" { print (($0 in c) ? c[$0] : $0) }' "$1" - |
    join_sorted
}

# A row of the class test, G54 to G64, V47 to V59 and G69 to G73: "<constants Print Assumptions gives>|<r-same flag>|
# <parameters>|<pair>", the constants as coqc prints their names for the fixture, the parameters the spellings of
# the one the report must name beside the reach (or -), and the statement requested before and after this one in
# the order check (or -).
declare -A canon_pin=(
  [G54]='T.G_cls_ty_ft_rp_decl_d3f_ap.ax|set|T.G_cls_ty_ft_rp_decl_d3f_ap.S.M.c|fw'
  [G55]='T.G_cls_ty_it_rl_declu_d3f_xa.W.S.M.c|set|T.G_cls_ty_it_rl_declu_d3f_xa.W.S.M.c|f'
  [G56]='T.G_cls_ty_mu_rf_man_d1k_ax.ax|set|-|f'
  [G57]='T.G_cls_ty_sb_rn_str_d3m_xa.D.Sub.N.M.L.c|clear|-|fw'
  [G58]='T.G_cls_hb_sd_ta_man_d1f_ap.SI.c|set|-|f'
  [G59]='T.G_cls_hb_sl_ia_decl_d0_ax.ax|set|T.G_cls_hb_sl_ia_decl_d0_ax.R.K.c|f'
  [G60]='T.G_cls_hb_sn_in_str_d3f_xa.W.S.M.c|set|-|f'
  [G61]='T.G_cls_hb_so_in_str_d1m_xa.R.K.N.c|set|T.G_cls_hb_so_in_str_d1m_xa.R.K.N.c|fw'
  [G62]='-|set|T.G_cls_hb_sp_ga_seal_d2f_cl.W.S.c|f'
  [G63]='T.G_cls_hb_sp_ua_appl_d2m_xa.C.N.M.c|set|-|f'
  [G64]='T.G_cls_hb_sr_in_str_d2m_ax.ax|set|-|f'
  [V47]='T.G_cls_hb_so_in_str_d1m_xa.C.N.c|set|T.G_cls_hb_so_in_str_d1m_xa.R.K.N.c|f'
  [V48]='T.G_cls_hb_so_in_str_d1m_xa.C2.N.c|set|T.G_cls_hb_so_in_str_d1m_xa.R.K.N.c|f'
  [V49]='T.G_cls_hb_so_ta_str_d2m_xa.C.N.M.c|set|T.G_cls_hb_so_ta_str_d2m_xa.R.K.N.M.c|f'
  [V50]='T.G_cls_hb_so_ta_str_d2m_xa.C2.N.M.c|set|T.G_cls_hb_so_ta_str_d2m_xa.R.K.N.M.c|f'
  [V51]='T.G_cls_hb_sp_ua_appl_d2m_xa.C.N.M.c|set|T.G_cls_hb_sp_ua_appl_d2m_xa.R.K.N.M.c|f'
  [V52]='T.G_cls_hb_sd_ua_decl_d0_xa.C.c|set|T.G_cls_hb_sd_ua_decl_d0_xa.R.K.c|f'
  [V53]='T.G_cls_hb_sd_ua_decl_d0_xa.C2.c|set|T.G_cls_hb_sd_ua_decl_d0_xa.R.K.c|f'
  [V54]='T.G_cls_hb_sd_ia_appl_d0_xa.C.c|set|T.G_cls_hb_sd_ia_appl_d0_xa.R.K.c|f'
  [V55]='T.G_cls_hb_sd_ia_appl_d0_xa.C2.c|set|T.G_cls_hb_sd_ia_appl_d0_xa.R.K.c|f'
  [V56]='T.G_cls_hb_sd_ga_appl_d0_xa.C.c|set|T.G_cls_hb_sd_ga_appl_d0_xa.R.K.c|f'
  [V57]='T.G_cls_hb_sd_ga_appl_d0_xa.C2.c|set|T.G_cls_hb_sd_ga_appl_d0_xa.R.K.c|f'
  [V58]='T.G_cls_hb_sn_ia_seal_d2m_xa.C.N.M.c|set|T.G_cls_hb_sn_ia_seal_d2m_xa.Y.Sb.N.M.c|f'
  [V59]='T.G_cls_hb_sn_ia_seal_d2m_xa.C2.N.M.c|set|T.G_cls_hb_sn_ia_seal_d2m_xa.Y.Sb.N.M.c|f'
  [G69]='T.G_cls_hb_sp_ia_decl_d1f_ap.ax|set|T.G_cls_hb_sp_ia_decl_d1f_ap.S.c|fw'
  [G70]='T.G_cls_ty_mt_ri_str_d1f_ax.ax|set|T.G_cls_ty_mt_ri_str_d1f_ax.S.c|fw'
  [G71]='T.G_cls_ty_sb_ro_str_d1p_ax.ax|set|T.G_cls_ty_sb_ro_str_d1p_ax.O.D.Sub.N.c|fw'
  [G72]='T.G_cls_ty_it_ri_str_d3f_ap.ax|set|T.G_cls_ty_it_ri_str_d3f_ap.S.M.c|fw'
  [G73]='-|set|T.G_cls_hb_so_ia_man_d3f_cl.S.M.c|fw'
)

# canon_row <id>: a row of the class test (G54 to G64, V47 to V59, G69 to G73), a statement of a G_cls_*.v
# library, with canon_pin's answer. Names are compared as kernel constants, not as
# printed paths, since Print Assumptions and the report each print a constant through any alias that reaches it:
# the session of canon_session resolves each one. At -j 1, under timeout 60, the row passes where:
#   - that session's Print Assumptions gives the statement the names of the fixture's own command, and their
#     constants are the pinned ones;
#   - rocqchk -statement-report exits 0 with one report block, and the report names each constant Print
#     Assumptions names (it may name more);
#   - with -d statement-report-walk, the report names the same, and its r-same line says the pinned flag;
#   - where the pin gives parameters, the report names the constant of one of them;
#   - where the pin gives a pair, the statement's lines are the same requested before and after the pair.
# A failing row gives every check it fails, so that a check that fails alongside another still shows.
canon_row() {
  local id=$1 l=${t_lib[$1]} st=${t_stmt[$1]} out=$w/out/$1 why= pin flag params pair map got ax line
  local -a names=()
  IFS='|' read -r pin flag params pair <<< "${canon_pin[$1]:-}"
  if [ -z "$flag" ]; then fail_row "$id" "canon_pin gives the row no answer"; return; fi
  if [ -n "${broken[$l]:-}" ]; then fail_row "$id" "${broken[$l]}"; return; fi
  pa_lookup "$st"
  if [ -n "$pa_why" ]; then fail_row "$id" "$pa_why"; return; fi
  printf '%s %s -\n' "$id" "$st" > "$w/req/$id"
  chk "$out" 60 -j 1 -statement-report "$w/req/$id" -Q "$lib" T -norec "T.$l"
  if [ "$rc" != 0 ]; then fail_row "$id" "rocqchk exited with $rc"; show "$out"; return; fi
  if ! block_of "$out"; then fail_row "$id" "$blk_why"; show "$out"; return; fi
  ax=$(awk -v n="$id" '$1 == "axiom" && $2 == n { print $3 }' "$out.block" | join_sorted)
  for got in ${pin//,/ } ${pa_ax//,/ } ${ax//,/ } ${params//,/ }; do [ "$got" = - ] || names+=("$got"); done
  if ! canon_session "$id" "$l" "$st" ${names[@]+"${names[@]}"}; then
    fail_row "$id" "coqc refused the Locate session of $st"; show "$w/canon/$id.out"; return
  fi
  map=$w/canon/$id.map
  got=$(sed -n 's/^axiom //p' "$w/canon/$id.pa/${st##*.}" 2> /dev/null | join_sorted)
  echo "names $id: report $(canon_set "$map" "$ax"); print-assumptions $(canon_set "$map" "$pa_ax"); pinned $(canon_set "$map" "$pin")"
  [ "$got" = "$pa_ax" ] || why="the Locate session's Print Assumptions names $got, the fixture's $pa_ax"
  [ "$pa_fl" = - ] || why="${why:+$why; }Print Assumptions names the flags $pa_fl"
  [ "$(canon_set "$map" "$pa_ax")" = "$(canon_set "$map" "$pin")" ] ||
    why="${why:+$why; }Print Assumptions names the constants $(canon_set "$map" "$pa_ax"), the pin $(canon_set "$map" "$pin")"
  got=$(LC_ALL=C comm -23 <(canon_set "$map" "$pa_ax" | tr , '\n') <(canon_set "$map" "$ax" | tr , '\n') | grep -vx -- - | paste -sd, -)
  [ -z "$got" ] || why="${why:+$why; }Print Assumptions names the constants $got, which the report does not"
  if [ "$params" != - ] && [ -z "$(LC_ALL=C comm -12 <(canon_set "$map" "$params" | tr , '\n') <(canon_set "$map" "$ax" | tr , '\n'))" ]; then
    why="${why:+$why; }the report does not name the parameter $params beside the reach"
  fi
  chk "$out.d" 60 -j 1 -d statement-report-walk -statement-report "$w/req/$id" -Q "$lib" T -norec "T.$l"
  if [ "$rc" != 0 ] || ! block_of "$out.d"; then why="${why:+$why; }with -d statement-report-walk: exit $rc ${blk_why:-}"
  else
    [ "$(stmt_lines "$out.d.block" "$id")" = "$(stmt_lines "$out.block" "$id")" ] ||
      why="${why:+$why; }with -d statement-report-walk the report gives other lines"
    line=$(grep -m 1 -E 'r-same [^ ]+: (clear|set by )' "$out.d")
    case $line in
      *": clear") got=clear ;;
      *": set by "*) got=set ;;
      *) got= ;;
    esac
    echo "names $id: r-same ${line:-none}"
    if [ -z "$got" ]; then why="${why:+$why; }the -d run prints no r-same line"
    elif [ "$got" != "$flag" ]; then why="${why:+$why; }the r-same line says $got, the pin $flag"
    fi
  fi
  if [ "$pair" != - ]; then
    printf '%s %s -\nO T.%s.%s -\n' "$id" "$st" "$l" "$pair" > "$w/req/$id.ab"
    printf 'O T.%s.%s -\n%s %s -\n' "$l" "$pair" "$id" "$st" > "$w/req/$id.ba"
    for got in ab ba; do
      chk "$out.$got" 60 -j 1 -statement-report "$w/req/$id.$got" -Q "$lib" T -norec "T.$l"
      if [ "$rc" != 0 ] || ! block_of "$out.$got"; then why="${why:+$why; }$got: exit $rc ${blk_why:-}"
      elif [ "$(stmt_lines "$out.$got.block" "$id")" != "$(stmt_lines "$out.block" "$id")" ]; then
        why="${why:+$why; }$st has other lines requested with $pair ($got) than alone"
      fi
    done
  fi
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# The r-same flag of each statement of the cycle rows' libraries.
declare -A cyc_flag=([read_a]=set [read_b]=set [read_d]=clear [read_e]=clear [read_w]=set [read_t]=set)

# cyc_row <id>: a G row of the class test's cycle, a library forged by this test's forge.ml with memo-le-cycle (a
# cycle of typed manifests), its statements (the table's, comma-separated) each alone and after each other one,
# at -j 1 and -j 2, with -d statement-report-walk and without (order_rows, the table pinning no set). Each
# statement's lines are the same in every run, and every r-same line that names a statement says its cyc_flag;
# each run that requests a statement alone with -d prints one for it.
cyc_row() {
  local id=$1 c=${t_lib[$1]} x y spec j f s v
  local -a st specs=()
  if [ -n "${cycle_why[$c]:-}" ]; then fail_row "$id" "${cycle_why[$c]}"; return; fi
  IFS=',' read -r -a st <<< "${t_stmt[$1]}"
  for x in "${st[@]}"; do
    specs+=("$x=$x:$x")
    for y in "${st[@]}"; do [ "$x" = "$y" ] || specs+=("$y-$x=$y:$y,$x:$x"); done
  done
  order_rows "$id" "d nod" "${specs[@]}" -- -Q "$w/$c" T -admit "T.$c"
  for spec in "${specs[@]}"; do
    for j in 1 2; do
      f=$w/out/$id.${spec%%=*}.d.j$j
      while read -r s v; do
        s=${s##*.}
        [ "$v" = "${cyc_flag[$s]:-?}" ] ||
          order_why="${order_why:+$order_why; }${spec%%=*}.d -j $j: the r-same line of $s says $v, not ${cyc_flag[$s]:-?}"
      done < <(sed -n -e 's/.*r-same \([^ ]*\): clear$/\1 clear/p' -e 's/.*r-same \([^ ]*\): set by .*/\1 set/p' "$f")
      case $spec in
        *-*) ;;
        *) grep -qE "r-same ([^ ]*\.)?${spec%%=*}: " "$f" ||
             order_why="${order_why:+$order_why; }${spec%%=*}.d -j $j: no r-same line for ${spec%%=*}" ;;
      esac
    done
  done
  if [ -z "$order_why" ]; then pass_row "$id"; else fail_row "$id" "$order_why"; fi
}

# The libraries whose run under the switch compares no module; V45's header
# gives each one's reason.
declare -A selfcheck_zero=([DupImpl]=1)

# selfcheck_row <id>: row V45 (the header says what it asserts). A library
# that a forge wrote ($w/<c>/<c>.vo) is admitted, any other read from $lib
# beside its checked dependencies; a library already broken is left to its
# own rows. Statement names without a T. prefix are the library's. The
# output of the first three failing libraries is shown.
selfcheck_row() {
  local id=$1 rid l s n k ran=0 shown=0 why= lwhy rc0 rc1 out0 out1 same
  local -a args
  local -A stmts=()
  for rid in "${!t_lib[@]}"; do
    case $rid in F*|G*|V*) ;; *) continue ;; esac
    l=${t_lib[$rid]%%/*}
    for s in ${t_stmt[$rid]//,/ }; do
      [ "$s" != - ] || continue
      case $s in T.*) ;; *) s=T.$l.$s ;; esac
      [[ " ${stmts[$l]:-} " == *" $s "* ]] || stmts[$l]="${stmts[$l]:-} $s"
    done
  done
  for l in $(printf '%s\n' "${!stmts[@]}" | LC_ALL=C sort); do
    [ -z "${broken[$l]:-}${cycle_why[$l]:-}" ] || continue
    if [ -f "$w/$l/$l.vo" ]; then args=(-Q "$w/$l" T -admit "T.$l")
    elif [ -f "$lib/$l.vo" ]; then args=(-Q "$lib" T -norec "T.$l")
    else why="${why:+$why; }$l: no compiled library"; continue
    fi
    k=0; : > "$w/req/$id.$l"
    for s in ${stmts[$l]}; do k=$((k + 1)); printf 'q%s %s -\n' "$k" "$s" >> "$w/req/$id.$l"; done
    out0=$w/out/$id.$l.plain; out1=$w/out/$id.$l.check
    rc0=0
    # shellcheck disable=SC2086
    env $chk_env timeout --foreground 600 "${BIN}rocqchk" -silent -j 1 \
      -statement-report "$w/req/$id.$l" "${args[@]}" > "$out0" 2>&1 || rc0=$?
    rc1=0
    # shellcheck disable=SC2086
    env $chk_env COQ_TEST_SUITE_STATEMENT_REPORT_SELFCHECK=1 timeout --foreground 600 "${BIN}rocqchk" -silent -j 1 \
      -statement-report "$w/req/$id.$l" "${args[@]}" > "$out1" 2>&1 || rc1=$?
    ran=$((ran + 1)); lwhy=; same=no
    [ "$rc1" = 0 ] || lwhy="${lwhy:+$lwhy; }exit $rc1 with the switch: $(grep -m1 'self-check' "$out1")"
    [ "$rc0" = 0 ] || lwhy="${lwhy:+$lwhy; }exit $rc0 without the switch"
    if ! block_of "$out0"; then lwhy="${lwhy:+$lwhy; }$blk_why"
    elif ! block_of "$out1"; then lwhy="${lwhy:+$lwhy; }with the switch: $blk_why"
    elif cmp -s "$out0.block" "$out1.block"; then same=yes
    else lwhy="${lwhy:+$lwhy; }the report blocks differ with the switch"
    fi
    n=$(sed -n -E 's/^rocqchk: statement-report self-check: ([0-9]+) modules compared$/\1/p' "$out1")
    if [ "$(printf '%s' "$n" | grep -c .)" != 1 ]; then
      lwhy="${lwhy:+$lwhy; }$(printf '%s' "$n" | grep -c .) self-check count lines with the switch, not one"; n=?
    elif [ -n "${selfcheck_zero[$l]+x}" ]; then
      [ "$n" = 0 ] || lwhy="${lwhy:+$lwhy; }$n modules compared, not the 0 selfcheck_zero lists"
    elif [ "$n" = 0 ]; then
      lwhy="${lwhy:+$lwhy; }0 modules compared, and selfcheck_zero does not list it"
    fi
    echo "names $id $l: $n modules compared; report blocks equal with and without the switch: $same"
    if [ -n "$lwhy" ]; then
      why="${why:+$why; }$l: $lwhy"
      [ "$shown" -ge 3 ] || { show "$out1"; shown=$((shown + 1)); }
    fi
  done
  for l in "${!selfcheck_zero[@]}"; do
    [ -n "${stmts[$l]+x}" ] || why="${why:+$why; }selfcheck_zero lists $l, which no F, G or V row reads"
  done
  echo "names $id: $ran of ${#stmts[@]} libraries run with and without the switch"
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

# chain_row <id>: row S63 (the header says what it asserts). The stack
# limit is printed, not set: the row is about the limit the test inherits.
chain_row() {
  local id=$1 out=$w/out/$1 why= s
  if [ -n "${cycle_why[Chain]:-}" ]; then fail_row "$id" "${cycle_why[Chain]}"; return; fi
  printf 's T.Chain.s -\nc T.Chain.c -\n' > "$w/req/$id"
  rc=0
  # shellcheck disable=SC2086
  env $chk_env timeout --foreground 600 "${BIN}rocqchk" -silent -j 1 -statement-report "$w/req/$id" \
    -Q "$w/Chain" T -admit T.Chain -norec T.Ok > "$out" 2>&1 || rc=$?
  echo "names $id: stack limit $(ulimit -s) KiB; exit $rc"
  if [ "$rc" != 0 ]; then why="rocqchk exited with $rc"
  elif ! block_of "$out"; then why=$blk_why
  else
    for s in s c; do
      grep -qx "statement $s T.Chain.$s - not-requested 0 0" "$out.block" \
        || why="${why:+$why; }$s names something: $(grep "^statement $s " "$out.block")"
    done
  fi
  [ -z "$why" ] || show "$out"
  if [ -z "$why" ]; then pass_row "$id"; else fail_row "$id" "$why"; fi
}

for id in "${order[@]}"; do
  case $id in
    F*|U[3-9]|E1) report_row "$id" ;;
    G5[4-9]|G[6-9][0-9]) if [ "${t_path[$id]}" = class-orders ]; then cyc_row "$id"; else canon_row "$id"; fi ;;
    G*) bar_row "$id" ;;
    S1[5-9]|S2[0-9]|S3[0-9]|S4[0-2]) t_row "$id" ;;
    S4[4-9]|S5[0-9]|S6[01]|Q1|W2|W2b) g_row "$id" ;;
    S63) chain_row "$id" ;;
    S*) s_row "$id" ;;
    B*) b_row "$id" ;;
    E2) e2_row ;;
    E3) e3_row ;;
    X1) x1_row ;;
    L2) hr_row L2 "$w/L2" h 60 d Hid ;;
    L3) ord_row L3 Ord "T.Ord.O.${nest40}P0.Sub.ax" ;;
    Q2) hr_row Q2 "$w/Q2" h 60 d Q2 ;;
    Q3) hr_row Q3 "$w/Q3" h 60 d Q3Z Q3A ;;
    W1) ord_row W1 W1 "T.W1.O.${nest40}P0.Sub.ax" ;;
    W5) hr_row W5 "$w/W5" s 60 d W5 ;;
    W6) hr_row W6 "$w/W6" s 10 nod W6 ;;
    W7) hr_row W7 "$w/W7" thm 10 nod W7 ;;
    W8) hr_row W8 "$w/W8" thm 10 nod W8 ;;
    V1|H[1-47]) h_row "$id" ;;
    H5|H6) h56_row "$id" ;;
    V3) v3_row ;;
    V7) v7_row ;;
    V8) v8_row ;;
    V9) library_orders_row V9 x=x:M.x wx=w:wrapped,x:M.x xw=x:M.x,w:wrapped xx=x:M.x,x2:M.x ;;
    V10) library_orders_row V10 s=s:s s2=s2:s2 ss2=s:s,s2:s2 s2s=s2:s2,s:s ;;
    V11) library_orders_row V11 $(for i in $(seq 1 14); do printf 'a%s=s%s:s%s ' "$i" "$i" "$i"; done) \
           "fwd=$(for i in $(seq 1 14); do printf 's%s:s%s,' "$i" "$i"; done)" \
           "rev=$(for i in $(seq 14 -1 1); do printf 's%s:s%s,' "$i" "$i"; done)" ;;
    V12) active_row V12 P C ;;
    V13) active_row V13 ;;
    V14) idcycle_row ;;
    V15) library_orders_row V15 ab=a:v5,b:v6 ba=b:v6,a:v5 b=b:v6 ;;
    V16) library_orders_row V16 s=s:s t=t:t u=u:u st=s:s,t:t ts=t:t,s:s ss=s:s,s2:s tt=t:t,t2:t uts=u:u,t:t,s:s rep=s:s,t:t,u:u,s2:s,t2:t ;;
    V43) library_orders_row V43 h=h:h g=g:g k=k:k hg=h:h,g:g gh=g:g,h:h kg=k:k,g:g gk=g:g,k:k ;;
    V17) v17_row ;;
    V18) v18_row s=T.CopyArityParam.W.R.q,T.CopyArityParam.X.p d=T.CopyArityParam.R2.q,T.CopyArityParam.X.p ;;
    V19|V20|V23) memo_orders_row "$id" ;;
    V37|V38) memo_orders_row "$id" at=at:read_at ba=ba:read_ba d=d:read_d e=e:read_e \
               ab=at:read_at,ba:read_ba rev=ba:read_ba,at:read_at ad=at:read_at,d:read_d \
               da=d:read_d,at:read_at ae=at:read_at,e:read_e ea=e:read_e,at:read_at \
               bd=ba:read_ba,d:read_d db=d:read_d,ba:read_ba be=ba:read_ba,e:read_e \
               eb=e:read_e,ba:read_ba de=d:read_d,e:read_e ed=e:read_e,d:read_d \
               aa=at:read_at,at2:read_at bb=ba:read_ba,ba2:read_ba dd=d:read_d,d2:read_d \
               ee=e:read_e,e2:read_e aba=at:read_at,ba:read_ba,at2:read_at \
               bab=ba:read_ba,at:read_at,ba2:read_ba ;;
    V21|V22|V39|V40) memo_compare_row "$id" ;;
    V2[4-9]|V3[0-6]|V4[1246]|V60) forged_row "$id" ;;
    V4[7-9]|V5[0-9]) canon_row "$id" ;;
    V45) selfcheck_row "$id" ;;
    K1|K2) kp_row "$id" ;;
    K3) kc_row K3 "" \
          $'fail\tthe closure refused the module T.Outer.B.R.X.R, whose prefix T.Outer.B.R holds the same module' \
          "" j1 j2 d1 d2 ;;
    K4) kc_row K4 '"T.Follow.Tm.Sub.c"' $'pass\t-' 'fields again T.Follow.P: ' j1 j2 d1 d2 ;;
    K5) kc_row K5 '"T.Decl6.R2.K.c"' \
          $'fail\tthe axiom T.Decl6.W0.K.c is not permitted\tT.Decl6.W0.K.c\t-' "" j1 j2 ;;
    K6|K7) kc_row "$id" "\"T.${t_lib[$id]}.R2.K.c\"" \
             $'pass\t-\tT.'"${t_lib[$id]}"$'.R2.K.c\t-' "" j1 j2 ;;
    K8|K8b) cs_row "$id" ;;
    Y1) deep_report_row Y1 j1 j2 ;;
    Y[2-4]) deep_report_row "$id" j1 j2 d1 ;;
    Y5) deep_summary_row "$id" ;;
    Y6) deep_order_row "$id" ;;
    Y7) table_context_row "$id" W D.X ;;
    Y8|Y9) table_replay_row "$id" ;;
    Y10) table_context_row "$id" C P $'pass\t-\t-\t-' ;;
    Y11) table_order_row "$id" Q O Q ;;
    Y12) table_context_row "$id" "C Zz" Q.R "" read_at ;;
    D1) d1_row ;;
    C31|C32|C35|C37|C38|C39|C97) cb_row "$id" ;;
    C*|P*) c_row "$id" ;;
    *) echo "    the table names $id, which no part of this test runs" ;;
  esac
done

# ------------------------------------------------------- the result

passed=0
for id in $inventory; do
  p=${path_of[$id]:-none}
  if [ -n "${res[$id]+x}" ]; then reason=${res[$id]}; else reason="no table line ran it"; fi
  [ -z "${dup[$id]:-}" ] || reason="${reason:+$reason; }${dup[$id]}"
  [ "$p" != none ] || reason="${reason:+$reason; }the map gives it no path"
  [ -z "${path_err[$id]:-}" ] || reason="${reason:+$reason; }${path_err[$id]}"
  if [ -n "${t_path[$id]+x}" ] && [ "${t_path[$id]}" != "$p" ]; then
    reason="${reason:+$reason; }its table line gives the path ${t_path[$id]}"
  fi
  if [ -z "$reason" ]; then
    echo "ok $id"
    passed=$((passed + 1))
  else
    echo "FAIL $id (path $p): $reason"
  fi
done
echo "cases passed: $passed"
[ "$passed" = "$required" ]
