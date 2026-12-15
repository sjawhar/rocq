(* Rows F269 to F375 of misc/statement_report_functor.sh, library
   T.CopyForm: the outcomes that a compiled library reaches of the decision
   whether the functor an application reaches is a copy of a sealed module's
   type (mod_impl.mli states the rule), and the routes where the environment
   holds that functor only by a type. The decision is made at each functor
   on the chain the walk follows to the body it reads, the first copy
   deciding (F349 to F353), and at each it walks the functor's path
   once, from its root down, and reads each module on it in the environment,
   in the implementation the walk read or in a type's text; the path keeps
   each sealed owner that is not a functor whose own
   expression, an alias or an application, the walk followed, by each way
   the walk follows one (F321 to F323, F327, F328 to F332 and F334 to F340),
   but not an alias that the kernel links to its target, as its
   strengthening makes one (F355); a functor ascribed a type and
   implemented by an alias or an application is no sealed owner, and the
   walk follows that expression to the functor it reaches (F333, F341 to
   F347, F354), as it follows the link that an alias with no type gives
   (F342, F358). Each of its four outcomes has rows: a copy where the walk
   reads the functor in the type of a module above the one that encloses
   it, or in the type of that enclosing module, which is held only by a
   type; not a copy where the functor is a direct field of a sealed owner,
   or where the walk reads it in the environment or in an implementation.
   Each kind of module the walk meets on the path has a row: a structure, a
   sealed owner (a module ascribed a type, an ascribed application, an
   ascribed alias or identity application), a declared module (F325), an
   application of a copy, of a functor whose body the walk does not read, or
   one that is not ascribed, and an identity application of an application
   that is not ascribed, whose path the walk keeps, which takes its target's
   kind (F300 to F302); an identity application of an ascribed one reaches
   a sealed owner, which the walk keeps on the path instead (F316, F317),
   as it keeps a module that a sealed owner's implementation declares
   (F326).
   Three steps of the decision have
   no row, as no compiled library reaches them: a functor that is not a
   submodule (the walk reads a functor parameter only bound to its
   argument, and a library is no functor); a link whose
   target closes a cycle of links or has no entry (an alias or identity
   application names a module declared before it); and a module below an
   application that is not ascribed, whose body the walk did not read (it
   read that body on its way to the functor, and the body declares every
   module the application's type does), which the walk would read in the
   application's type. A module on the functor's path that the walk holds
   no entry for fails closed, as a copy whose text is the result type of
   the functor's own entry; the walk keeps an entry for each
   implementation it reads on its way to the functor, also where an
   application reaches a module with no argument left (MkHid.v, row F559).
   Each hidden body rests on its axiom a, except F278's,
   F280 to F284's, F288's, F314's, F339's, F340's, F355 to F357's, F363 to
   F368's, F371's and F373 to F375's; the functors of F320 and F325 have no
   hidden body.
   - F269 (a copy): the type UTS of the sealed Os writes Sub as a structure,
     Module Sub. Declare Module FF ... End Sub., so the environment holds
     Os.Sub as UTS writes it, under the sealed Os: Rs := Ns.FF Z, Ns := Os.Sub,
     names Rs.q, the field ST leaves without a body, and Rs.a, which the
     hidden Sub.FF reaches; Print Assumptions names Rs.a (pinned).
   - F270 (a copy, a module below its application): FF's result type RT
     declares the submodule Inner : ST, and Rn := Nn.FF Z, Nn := On.Sub, is
     read at Rn.Inner.q: the report names Rn.Inner.q and Rn.Inner.a; Print
     Assumptions names Rn.Inner.a (pinned).
   - F271 (a copy applied inside a sealed functor's body): the sealed H holds
     C := Ni.FF X and q := C.q, and Rh := H Z is read at Rh.q: the report
     names Rh.C.q, which ST leaves without a body in the copy's type, and
     Rh.C.a; Print Assumptions names Rh.C.a (pinned).
   - F272 (not a copy, the walk reads the functor in the environment): Ou
     is not sealed, and Ru := Ou.Sub.FF Z names Ru.a alone, as Print
     Assumptions does.
   - F273 (not a copy, the functor is declared directly in a sealed module
     whose implementation the environment holds, under the library alone):
     Rp := Ps.FF Z names Rp.a alone, as Print Assumptions does.
   - F274 (not a copy, the walk reads the functor in the implementation of
     a hiding seal): the type HT of the sealed Oh hides the unsealed Hid,
     and Oh.R := Hid.FF Z is read in Oh's implementation: Oh.R.q names
     Oh.R.a alone, as Print Assumptions does.
   - F275 to F277 (the environment holds the functor only by a type): an
     Include of a bare functor (Nci includes Oi.Sub), an Include after an
     identity application (C2 includes C1 := IdU Oi.Sub) and an Include
     after a typed parameter (C3 includes Q1.Cp, Q1 := P1 Oi.Sub): the
     environment records the included functor at its own name, with no link
     to Oi's implementation, so the report names the field alone, as Print
     Assumptions does.
   - F278 (a copy whose owner lies in a functor's body): Og : UT in GO's
     body, read through RGO := GO Z, so the functor resolves to RGO.Og.Sub.FF,
     not to GO's own path: Rgo := NGO.FF Z, NGO := RGO.Og.Sub, names Rgo.q
     alone, Og's hidden q being 0, where Print Assumptions is closed
     (pinned).
   - F279 (a copy read through an alias of its application): Ral := Rs, and
     Ral.q, whose body the kernel gives as Rs.q, is read at Rs.q, the name
     of the copy's field in its application: the report names Rs.q and Rs.a,
     as on F269; Print Assumptions names Rs.a (pinned).
   - F280 (not a copy, below an unascribed application of a sealed functor
     whose body is held): GS (Y : FT) : UTS has a body in the environment,
     so RGS := GS Z is read through and Rgs := RGS.Sub.FF Z names nothing,
     as Print Assumptions does (GS's hidden q is 0).
   - F281 (a field the copied type does not declare): Ohh's hidden FF
     defines h := 0 and q := h, while ST declares q alone: Rhh := Nhh.FF Z
     names Rhh.q, and not Rhh.h; Print Assumptions is closed (pinned).
   - F282 (a field the copied type declares with a body): STMD declares
     Definition d : nat := 0 beside Parameter q : nat, and Omd's hidden FF
     defines q := d: Rmd.q names Rmd.q, and not Rmd.d; Print Assumptions is
     closed (pinned).
   - F283 (a field of a copy's application that its type gives a body, read
     in the public view): UTPUB declares Sub : USUB and R : STDEF, whose q
     is 0, and Opub implements R := Sub.FF Z:
     Opub.R.q names nothing, as Print Assumptions does.
   - F284 (a copy's field that only the reading that does not enter functor
     applications reaches): Puk.p := Yuk.y, where Yuk : YUK := R1uk.Sub and
     R1uk := FUK Z, whose type FUKT gives Sub the type SUBUK, whose y is
     (fun _ => 0) Ruk.q, while YUK gives y the body 0. That reading reads
     SUBUK and names Ruk.q, a field ST leaves without a body in the copy
     Ruk := Nuk.FF Z; the report keeps it, though its own reading reads
     YUK's 0; Print Assumptions is closed (pinned).
   - F285 (a copy where the owner's type writes the submodule as a sealed
     structure): UTD writes Module Sub : USUB. ... End Sub., so the
     environment holds Od.Sub as UTD writes it, under the sealed Od, and
     Od.Sub.FF as USUB declares it: Rd := Nd.FF Z, Nd := Od.Sub, names Rd.q
     and Rd.a; Print Assumptions names Rd.a (pinned).
   - F286 (a copy where the application that holds the functor is itself a
     copy): RTG declares the functor G, USG declares FF : RTG, and Rgr :=
     Ngr.FF Z, Ngr := Ogr.Sub, is a copy; Sgr := Rgr.G Z names Sgr.q, which
     ST leaves without a body, and Sgr.a, which Ogr's hidden G reaches;
     Print Assumptions names Sgr.a (pinned).
   - F287 (not a copy, the functor is declared directly in the result type
     of an unascribed application of a sealed functor whose body is held):
     Ogu is not sealed, so Rgu := Ngu.FF Z is read through and Sgu :=
     Rgu.G Z names Sgu.a alone, as Print Assumptions does.
   - F288 (not a copy, through an alias that the owner's type writes): UTA
     writes Sub := M0, and M0 : USUB is a sealed module that holds FF's
     implementation (q := 0), under the library alone: Ra := Na.FF Z,
     Na := Oa.Sub, names no axiom, as Print Assumptions does.
   - F289 (not a copy, a sealed submodule of a module that is not sealed):
     Odu holds Sub : USUB, which holds FF's implementation: Rdu := Ndu.FF Z,
     Ndu := Odu.Sub, names Rdu.a alone, as Print Assumptions does.
   - F290 (a copy, a functor in a declared submodule of a copy's result
     type): RTN declares Inner : ITN, which declares G, and Ogn : UTN is
     sealed: Sgn := Rgn.Inner.G Z names Sgn.q and Sgn.a; Print Assumptions
     names Sgn.a (pinned).
   - F291 (not a copy, the same result type under an unsealed owner): Ognu
     is not sealed, so Rgnu := Ngnu.FF Z is an unascribed application whose
     body is read through, and RTN's Declare Module Inner constructor
     decides nothing: Sgnu := Rgnu.Inner.G Z names Sgnu.a alone, as Print
     Assumptions does.
   - F292 (a copy where the owner's type nests a sealed structure in a
     structure): UTW writes Module Sub. Module Sub2 : USUB. ... End Sub2.
     End Sub.: Rw := Nw.FF Z, Nw := Ow.Sub.Sub2, names Rw.q and Rw.a; Print
     Assumptions names Rw.a (pinned).
   - F293 (not a copy, a sealed module inside an unascribed application of
     an unsealed functor): HP (Y : FT) is not sealed and holds Ps : PT;
     RHP := HP Z is its own implementation, so Rhp := RHP.Ps.FF Z names
     Rhp.a alone, as Print Assumptions does.
   - F294 (not a copy, an unsealed module holding a sealed submodule inside
     an unascribed application of an unsealed functor): HU (Y : FT) holds
     Odu with Sub : USUB; RHU := HU Z is its own implementation, so Rhu :=
     RHU.Odu.Sub.FF Z names Rhu.a alone, as Print Assumptions does.
   - F295 (not a copy, a plain structure in the body of an unascribed
     application of a sealed functor whose result type writes it as a
     sealed structure): GE (Y : FT) : UTD has a body in the environment,
     so RGE := GE Z is read through, and the walk reads GE's own Sub, a
     structure with no type of its own: Rge := RGE.Sub.FF Z names Rge.a
     alone, as Print Assumptions does.
   - F296 (a copy, an ascribed application of an unsealed functor): RHP_S :
     HT_P := HP Z, where HT_P writes Ps as a sealed structure; Rhps :=
     RHP_S.Ps.FF Z names Rhps.q and Rhps.a; Print Assumptions names Rhps.a
     (pinned).
   - F297 (not a copy, through an alias of an unsealed functor): HPA := HP,
     RHPA := HPA Z, Rhpa := RHPA.Ps.FF Z names Rhpa.a alone, as Print
     Assumptions does.
   - F298 (a copy whose owner a hiding seal hides): Ohh2 : HT hides
     Hid : UT, N := Hid.Sub, R := N.FF Z: Ohh2.R.q names Ohh2.R.q and
     Ohh2.R.a; Print Assumptions names Ohh2.R.a (pinned).
   - F299 (a copy whose owner a sealed functor hides): Hho (X : FT) : ST
     hides Hid : UT, N := Hid.Sub, C := N.FF X, q := C.q; Rhho := Hho Z
     read at Rhho.q names Rhho.C.q and Rhho.C.a; Print Assumptions names
     Rhho.C.a (pinned).
   - F300 (a copy, a functor in a result submodule reached through an
     identity application of the copy): STB writes Module In. Declare Module
     G (Y : FT) : ST. End In., J (S : STB) := S, Rgi := J Rgb, Sgi :=
     Rgi.In.G Z names Sgi.q and Sgi.a; Print Assumptions names Sgi.a
     (pinned).
   - F301 (a copy, a functor declared directly in a copy's result type
     reached through an identity application of the copy): J3 (S : RTG) :=
     S, Rgr2 := J3 Rgr, Sgr2 := Rgr2.G Z names Sgr2.q and Sgr2.a; Print
     Assumptions names Sgr2.a (pinned).
   - F302 (not a copy, a functor in a result submodule of an unascribed
     application of a sealed functor whose owner is not sealed, reached
     through an identity application): Ogbu is not sealed, FF : STB has a
     body, Rgbu := Ogbu.Sub.FF Z and Rgiu := J Rgbu are read through, so
     Sgiu := Rgiu.In.G Z names Sgiu.a alone, as Print Assumptions does.
   - F303 (not a copy, a functor declared directly in an ascribed
     application): H2 (Y : FT) has a body for G, RS : RTG := H2 Z is a
     sealed owner, and RS.G is its direct field: Srs := RS.G Z names Srs.a
     alone, as Print Assumptions does.
   - F304 (a copy whose owner sits two seals deep in sealed modules):
     Ohd2 : HT hides Hid : HT hiding Hid2 : UT, N := Hid2.Sub, R := N.FF Z:
     Ohd2.R.q names Ohd2.Hid.R.q and Ohd2.Hid.R.a; Print Assumptions names
     Ohd2.R.a (pinned).
   - F305 (a copy whose owner sits two seals deep, a sealed module inside a
     sealed functor body): Hhd2 (X : FT) : ST hides Hid : HT hiding
     Hid2 : UT, N := Hid2.Sub, R := N.FF X, q := Hid.R.q; Rhhd2 := Hhd2 Z
     read at Rhhd2.q names Rhhd2.Hid.R.q and Rhhd2.Hid.R.a; Print
     Assumptions names Rhhd2.Hid.R.a (pinned).
   - F306 and F307 (not a copy, a functor declared directly in a sealed
     module two seals deep): Ohdf : HT hides Hid : HT holding Ps : USUB
     with R := Ps.FF Z (F306: report names Ohdf.Hid.R.a, Print Assumptions
     Ohdf.R.a, pinned), and Hhdf (X : FT) : ST hides Hid : HT holding
     Ps : USUB with R := Ps.FF X (F307, Rhhdf := Hhdf Z: names
     Rhhdf.Hid.R.a alone, as Print Assumptions does).
   - F308 (not a copy, an identity application of a sealed module holding
     its functor directly): IdP (X : PT) := X, P2 := IdP Ps, Rp2 := P2.FF Z
     names Rp2.a alone, as Print Assumptions does.
   - F309 (a copy, a functor that a sealed owner's type defines with a
     body that the functor's own result type seals): UTBOD writes Module
     Sub. Module FF (X : FT) : ST. Definition q := 1. End FF. End Sub., and
     Obod : UTBOD defines Sub.FF with Axiom a; q := a. Obod.Sub is a
     submodule of the sealed owner's type, so FF's entry comes from that
     text, which ST seals: Rbod := Obod.Sub.FF Z names Rbod.q and Rbod.a;
     Print Assumptions names Rbod.a (pinned).
   - F310 and F311 (a copy, a sealed owner inside the body of an
     application that is not ascribed): Ois is not sealed, Ois.Sub.FF has
     the result type RTS, which declares Inner : ITS, and its body seals
     Inner by ITS, which declares Sub2. Below Ris := Ois.Sub.FF Z the walk
     reads FF's body, where Inner is a sealed owner, so Sub2 is a submodule
     of its type: Sis := Ris.Inner.Sub2.FF Z names Sis.q and Sis.a (F310),
     and the same application behind the hiding seal Ohs : HT, Ohs.R :=
     Rg.Inner.Sub2.FF Z, names Ohs.R.q and Ohs.R.a (F311); Print
     Assumptions names Sis.a and Ohs.R.a (pinned).
   - F312 (not a copy, a plain structure in the body of an unascribed
     application whose result type writes it as a sealed structure): RTI
     writes Module Sub : UTI. ... End Sub., while GT1's own Sub is a
     structure with no type of its own: Rgt := RGT.Sub.Inner.FF Z, RGT :=
     GT1 Z, names Rgt.a alone, as Print Assumptions does.
   - F313 (not a copy, forty declared modules deep): the result type DT0 of
     GD declares D1 : DT1, which declares D2, and so on to D40, while GD's
     body writes each as a structure: Rgd := RGD.D1. ... .D40.FF Z names
     Rgd.a alone, as Print Assumptions does. The decision takes one step
     for each module on the path.
   - F314 (a copy whose field the type gives a body that stays visible
     through the functor's result type): UTTR writes Module Sub. Module FF
     (X : FT). Definition q := 1. End FF. End Sub., and so does Otr : UTTR:
     Rtr := Otr.Sub.FF Z names nothing, as Print Assumptions does.
   - F315 (a copy, a sealed owner that the body of an unascribed
     application holds, where its result type declares it): RTO declares
     O : UT, and GO2 (Y : FT) : RTO seals O by UT in its body: Rgo2 :=
     RGO2.O.Sub.FF Z, RGO2 := GO2 Z, names Rgo2.q and Rgo2.a; Print
     Assumptions names Rgo2.a (pinned).
   - F316 to F318 (an identity application of an ascribed application):
     Ars := J3 RS is an identity application of the ascribed application
     RS, which the walk keeps on the path, so Sars := Ars.G Z applies RS.G,
     a direct field of that sealed owner, and
     names Sars.a alone, as Print Assumptions does (F316); RTP declares
     Ps : PT, RSP : RTP := H3 Z and Asp := J4 RSP, and Sasp := Asp.Ps.FF Z
     names Sasp.q and Sasp.a (F317), as Srsp := RSP.Ps.FF Z names Srsp.q
     and Srsp.a (F318); Print Assumptions names Sasp.a and Srsp.a
     (pinned).
   - F319 (not a copy, two plain structures in the body of an unascribed
     application whose result type writes the outer one as a sealed
     structure): UTD2 writes Module Sub : UT. Module Sub. ... End Sub. End
     Sub., while GE2's own Subs are structures with no type of their own:
     Rge2 := RGE2.Sub.Sub.FF Z, RGE2 := GE2 Z, names Rge2.a alone, as
     Print Assumptions does.
   - F320 (a copy, in the type of an application of a declared functor):
     the declared Dd's FF has the result type RTD, which defines G with the
     body q := 1 under G's own result type ST. Rdd := Dd.FF Z is held only
     by a type, so G's entry comes from RTD's text, which ST seals: Sdd :=
     Rdd.G Z names Sdd.q, where Print Assumptions, which reads RTD's body,
     is closed (pinned).
   - F321 to F323 (a copy, an ascribed alias or identity application of a
     module that is not sealed): Na2 : UT := Ou and Aid : UT := IdO Ou are
     ascribed the type UT, so each is a sealed owner, though the
     environment records Ou or IdO Ou as its implementation, and the walk
     keeps it on the path though it reaches FF's declaration as
     Ou.Sub.FF: Rna := Na2.Sub.FF Z (F321), Rnn := Nna.FF Z with
     Nna := Na2.Sub (F322) and Raid := Aid.Sub.FF Z (F323) name the field q
     and the axiom a; Print Assumptions names a (pinned).
   - F324 (not a copy, a direct field of an ascribed alias): Nau : USUB :=
     Ou.Sub is a sealed owner whose own entry the walk reads in the
     environment, so Rnau := Nau.FF Z names Rnau.a alone, as Print
     Assumptions does.
   - F325 (a copy, a declared module): UTX defines FF with the body q := 1
     under FF's own result type ST, and Dx : UTX is declared, so FF's entry
     comes from UTX's text, which ST seals: Rdx := Dx.FF Z names Rdx.q,
     where Print Assumptions, which reads UTX's body, is closed (pinned).
   - F326 (a copy, an identity application of a submodule of a sealed
     owner's type): T2 declares App : STB, Os2 : T2 implements App :=
     Ogbu.Sub.FF Z, and Rgx := J Os2.App reaches App, which Os2's
     implementation declares, so the walk keeps Os2.App on the path and
     reads G in T2: Sgx := Rgx.In.G Z names Sgx.q and Sgx.a; Print
     Assumptions names Sgx.a (pinned).
   - F327 (a copy, an ascribed alias that a declared module's type writes):
     DTE writes E : UT := Ou and De : DTE is declared: Rde := De.E.Sub.FF Z
     names Rde.q and Rde.a; Print Assumptions names Rde.a (pinned).
   - F328 to F330 (a copy, an identity application that reaches an ascribed
     alias or application): Rin := IdO Na2, Ria := IdO Aid and Rin2 := IdO
     Rin, whose types the kernel strengthens by Na2 and Aid, so Rin.Sub is
     Na2.Sub, held only as UT's text; the walk keeps Na2 and Aid on the path
     where the application reaches them: Sin := Rin.Sub.FF Z, Sia := Ria.Sub.FF
     Z and Sin2 := Rin2.Sub.FF Z name the field q and the axiom a; Print
     Assumptions names a (pinned).
   - F331 (a copy, an ascribed application that a declared module's type
     writes): DTA writes E : UT := IdO Ou and Da : DTA is declared: Rda :=
     Da.E.Sub.FF Z names Rda.q and Rda.a; Print Assumptions names Rda.a
     (pinned).
   - F332 (a copy, an alias of an ascribed alias): Nb := Na2, Rnb :=
     Nb.Sub.FF Z names Rnb.q and Rnb.a; Print Assumptions names Rnb.a
     (pinned).
   - F333 (not a copy, an ascribed functor alias): Gf : FUN := Ou.Sub.FF is
     ascribed a type and implemented by an alias, which the kernel records
     as its implementation; a functor is no sealed owner, so the walk
     follows the alias to Ou's FF, read in the environment, and Rgf := Gf Z
     names Rgf.a alone, as Print Assumptions does.
   - F334 and F335 (a copy, an ascribed alias or application inside the body
     of an application that is not ascribed): GA's body holds Na5 : UT := Ou
     and Ab5 : UT := IdO Ou, and RGA := GA Z: Rga := RGA.Na5.Sub.FF Z and
     Rgb5 := RGA.Ab5.Sub.FF Z name q and a; Print Assumptions names a
     (pinned).
   - F336 (a copy, an ascribed alias behind a seal that hides it): Ohn : HT
     holds Na6 : UT := Ou and R := Na6.Sub.FF Z: Ohn.R.q names Ohn.R.q and
     Ohn.R.a; Print Assumptions names Ohn.R.a (pinned).
   - F337 (a copy, an ascribed alias of an ascribed alias): Na3 : UT := Na2,
     Rn3 := Na3.Sub.FF Z names Rn3.q and Rn3.a; Print Assumptions names
     Rn3.a (pinned).
   - F338 (a copy, an identity application of an ascribed alias nested in a
     module): Wn holds Na4 : UT := Ou, Rwn := IdO Wn.Na4, Swn := Rwn.Sub.FF Z
     names Swn.q and Swn.a; Print Assumptions names Swn.a (pinned).
   - F339 and F340 (a copy, an alias of a submodule of an identity
     application of an ascribed application or alias): Nia := Riac.Sub with
     Riac := IdO Aidc and Aidc : UT := IdO Ouc, and Nin := Rinc.Sub with
     Rinc := IdO Na2c and Na2c : UT := Ouc: Sna := Nia.FF Z and Snn :=
     Nin.FF Z name the field q alone, Ouc's FF being closed, where Print
     Assumptions is closed (pinned). The form with an axiom in Ouc's FF is
     a compare case: there Print Assumptions itself fails (an anomaly in
     vernac/assumptions.ml, which this test cannot run).
   - F341 to F345 and F347 (not a copy, an ascribed functor alias on each
     way to it): Gf2 : FUN := Gf, an ascribed alias of one, and Guf := Gf,
     an alias with no type of its own; Gpp := Gf2p Z, a partial application
     of Gf2p : FUN2 := F2c, and Gq : FUN := F2c Z, an ascribed one, whose
     body is F2c's; Gf : FUN := Ou.Sub.FF in the body of HF, read through
     Hfz := HF Z, and in Ou2, read through its alias Ko2 := Ou2: the walk
     follows each alias or application to Ou's FF or F2c, read in the
     environment, and Rgf2, Rguf, Rgpp, Rgq, Rhf and Rko name a alone, as
     Print Assumptions does.
   - F346 (a copy): Gf : FUN := Ou.Sub.FF in the type DTF of the declared
     Df, a functor alias of a declared module's own type, which the kernel
     does not check against an implementation of DTF: Rdf := Df.Gf Z is a
     copy of FUN that names Rdf.q beside the Rdf.a that Ou.Sub.FF's body
     reaches, where Print Assumptions names Rdf.a (pinned).
   - F348 (not a copy, an alias of a functor with no type of its own): Gu0 :=
     Ou.Sub.FF, which the environment links to Ou's FF and its body, so
     Rgu0 := Gu0 Z names Rgu0.a alone, as Print Assumptions does.
   - F349 to F352 (a copy, whose hidden implementation names another
     functor): the sealed Ofa, Ofe, Ofp and Ofs : UT give their hidden FF as
     Module FF := F0c, Module FF (X : FT) := F0c X, Module FF := F2c Z and
     Module FF := FF0, a sibling of FF; the walk reaches the functor whose
     body it reads only through the copy, which decides: Rfa := Nfa.FF Z,
     Nfa := Ofa.Sub, Rfe, Rfp and Rfs name q and a; Print Assumptions names
     a (pinned).
   - F353 (a copy, through a functor that is none): Fni (X : FT) := Ni.FF X
     is no copy, and the walk follows it to the copy Ni.FF: Rfni := Fni Z
     names Rfni.q and Rfni.a; Print Assumptions names Rfni.a (pinned).
   - F354 (not a copy, a sealed owner's direct field implemented by an
     ascribed alias): Psf : PT gives its FF as FF : FUN := F0c, declared
     directly in the owner, and the walk follows that alias to F0c: Rpsf :=
     Psf.FF Z names Rpsf.a alone, as Print Assumptions does.
   - F355 (not a copy, an alias the kernel's strengthening makes): O3 is not
     sealed, Oi3 := IdU2 O3 with IdU2 (X : UT2) := X, N3 := Oi3.Sub, C31 :=
     I3 N3 and C32 includes C31; the kernel gives Oi3.Sub the type USUB2
     that UT2 declares it with and links it to O3.Sub, so it is no sealed
     owner: A3 := C32.Sub2.FF Z names nothing, as Print Assumptions does.
   - F356 (not read, the same route to a functor of the type): A0 :=
     C02.FF Z, where C02 includes C01 := I0 N0 with N0 := Oi0.Sub and
     I0 (X : USUB) := X; the environment holds C02.FF only by USUB's text:
     A0.q is named, as Print Assumptions names it.
   - F357 (a copy whose field a seal in the type's text hides): UT5 writes
     Sub.FF with Module In : ST. Definition q := 1. End In., and O5 : UT5,
     so N5.FF, N5 := O5.Sub, is a copy: A5 := N5.FF Z names A5.In.q, which
     the ST seal leaves without a body, though Print Assumptions is closed
     through O5's hidden body (pinned): the answer fails closed.
   - F358 (a copy, through the link a declared module's type gives): DTN
     writes Module G := Ni.FF, an alias with no type, which links the
     declared Dn's G to the copy Ni.FF, whose path the walk tests: Rdn :=
     Dn.G Z names Rdn.q and Rdn.a; Print Assumptions names Rdn.a (pinned).
     F120 (PAlFun.v) is the same link to a functor that is no copy.
   - F359 and F360 (a copy, where a type's text gives the functor as an
     alias with no type and the owner implements it otherwise): UTG0
     writes Sub with Module G := F0c, and the sealed Og0 : UTG0 implements
     Sub.G with a body of its own; RTL writes Module G := F0c in the result
     type of the copy Nl.FF, and Ol's hidden FF implements G with its own
     body. The kernel compares module types only, so it ties neither G to
     F0c, and the walk reads the owner's G: Rg0 := Ng0.G Z and Sl := Rl.G Z
     name q and a; Print Assumptions names a (pinned).
   - F361 and F362 (not a copy, through a link a type's text makes):
     Nwl : UT with Module Sub := Ou.Sub := Ou and the declared
     Dwl : UT with Module Sub := Ou.Sub hold Sub as a link to Ou.Sub,
     which the walk follows to Ou, which is not sealed: Rwl := Nwl.Sub.FF Z
     and Rdwl := Dwl.Sub.FF Z name a alone, as Print Assumptions does.
   - F363 to F365 (a copy, through an alias of the module that encloses the
     sealed owner): Big8 holds O8 : UT8 := Ou8 Z, an ascribed application,
     Big6 holds O6 : UT := Ou6, an ascribed alias, and Big7 holds
     O7 : UT := IdO Ou7, an ascribed identity application. Bg8 := Big8,
     Bg6 := Big6 and Bg7 := Big7 give each owner a second name, which the
     kernel links to the first, and the walk follows that link to the
     owner: A8 := HB8 Z, where HB8's body applies N8.FF with
     N8 := Bg8.O8.Sub, names A8.Cb.In.q; R6 := N6.FF Z and R7 := N7.FF Z
     name q; the hidden bodies are closed, and Print Assumptions is closed
     (pinned). With an axiom in those bodies, Print Assumptions itself
     fails (the anomaly in vernac/assumptions.ml), so that form is a
     compare case.
   - F366 and F367 (a copy, through a longer link to the enclosing module):
     Bg62 := Bg6, an alias of the alias, and Bi6 := IdBig6 Big6, an
     identity application of the enclosing module, whose O6 the kernel
     links to Big6.O6: R62 := N62.FF Z and Ri6 := Ni6.FF Z name q; Print
     Assumptions is closed (pinned).
   - F368 (a copy, where a type's text writes a submodule as a plain
     alias): UTX0 writes Module Sub := Xm, and the sealed Ox : UTX0
     implements Sub as a structure of its own. The kernel compares module
     types only, so it ties Ox's Sub to nothing the text names, and the
     walk reads Sub in the text: Rx := Ox.Sub.FF Z names Rx.q; Print
     Assumptions is closed (pinned).
   - F369 and F370 (not a copy, through a link a type's text makes, in a
     functor's body): HWn's Nh : UT with Module Sub := Ou.Sub := Ou, and
     HWo's Nho, which links Sub to Ouh.Sub, a module of HWo's own body,
     read through the applications RWn := HWn Z and RWo := HWo Z. The
     kernel gave the link at the path the text declares Sub at, in the
     functor's body, and the walk follows it to Ou.Sub and to RWo.Ouh.Sub:
     Rhn := RWn.Nh.Sub.FF Z and Rho := RWo.Nho.Sub.FF Z name a alone, as
     Print Assumptions does.
   - F371 and F372 (a copy, where a type's text links a submodule with
     with Module): Owx : UT with Module Sub := Xm implements Sub as a
     structure of its own, as Ox does under UTX0's plain alias, and the
     kernel compares Owx's Sub with the text by module type alone, which
     ties none of its functors to Xm's: Rxw := Owx.Sub.FF Z names Rxw.q,
     Print Assumptions is closed (pinned), and Rxwa := Owxa.Sub.FF Z,
     whose FF defines q from the axiom a, names Rxwa.a and Rxwa.q, where
     Print Assumptions names Rxwa.a (pinned).
   - F373 to F375 (not a copy, through the link a type's text makes, on
     every route to its owner): Owm : (UT with Module Sub := Ouw.Sub) :=
     Ouw, whose own Sub is Ouw.Sub, the link's target, is reached through
     an alias (Owma := Owm, F373), an alias of that alias (Owmb := Owma,
     F374) and an identity application (Owmi := IdU0 Owm, F375), and the
     walk follows the link on each, as on the route through Owm itself:
     Rwma, Rwmb and Rwmi apply Ouw's FF, whose body is closed, and name
     nothing; Print Assumptions is closed. Their forms with an axiom are the
     compare cases bad-with-module-alias-owner-axiom,
     bad-with-module-alias-chain-axiom and bad-with-module-identity-owner-axiom,
     since Print Assumptions stops on them with an anomaly
     (vernac/assumptions.ml). *)
Set Printing Fully Qualified.
Module Type FT. Parameter p : nat. End FT.
Module Type ST. Parameter q : nat. End ST.
Module Z : FT. Definition p := 0. End Z.
Module Type USUB. Declare Module FF (X : FT) : ST. End USUB.
Module Type UT. Declare Module Sub : USUB. End UT.

Module Type UTS. Module Sub. Declare Module FF (X : FT) : ST. End Sub. End UTS.
Module Os : UTS.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Os.
Module Ns := Os.Sub.
Module Rs := Ns.FF Z.
Module Ral := Rs.

Module Type RT. Declare Module Inner : ST. End RT.
Module Type USUBR. Declare Module FF (X : FT) : RT. End USUBR.
Module Type UTR. Declare Module Sub : USUBR. End UTR.
Module On : UTR.
  Module Sub.
    Module FF (X : FT) : RT.
      Module Inner : ST. Axiom a : nat. Definition q := a. End Inner.
    End FF.
  End Sub.
End On.
Module Nn := On.Sub.
Module Rn := Nn.FF Z.

Module Oi : UT.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Oi.
Module Ni := Oi.Sub.
Module H (X : FT) : ST. Module C := Ni.FF X. Definition q := C.q. End H.
Module Rh := H Z.

Module Ou.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Ou.
Module Ru := Ou.Sub.FF Z.

Module Type PT. Declare Module FF (X : FT) : ST. End PT.
Module Ps : PT. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Ps.
Module Rp := Ps.FF Z.

Module Type HT. Declare Module R : ST. End HT.
Module Oh : HT.
  Module Hid. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Hid.
  Module R := Hid.FF Z.
End Oh.

Module Nci. Include Oi.Sub. End Nci.
Module Rci := Nci.FF Z.
Module IdU (X : USUB) := X.
Module C1 := IdU Oi.Sub.
Module C2. Include C1. End C2.
Module Ric := C2.FF Z.
Module P1 (S0 : USUB). Module Cp := S0. End P1.
Module Q1 := P1 Oi.Sub.
Module C3. Include Q1.Cp. End C3.
Module Rpc := C3.FF Z.

Module GO (Y : FT).
  Module Og : UT.
    Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
  End Og.
End GO.
Module RGO := GO Z.
Module NGO := RGO.Og.Sub.
Module Rgo := NGO.FF Z.

Module GS (Y : FT) : UTS.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End GS.
Module RGS := GS Z.
Module Rgs := RGS.Sub.FF Z.

Module Ohh : UT.
  Module Sub.
    Module FF (X : FT) : ST. Definition h := 0. Definition q := h. End FF.
  End Sub.
End Ohh.
Module Nhh := Ohh.Sub.
Module Rhh := Nhh.FF Z.

Module Type STMD. Definition d : nat := 0. Parameter q : nat. End STMD.
Module Type USUBMD. Declare Module FF (X : FT) : STMD. End USUBMD.
Module Type UTMD. Declare Module Sub : USUBMD. End UTMD.
Module Omd : UTMD.
  Module Sub.
    Module FF (X : FT) : STMD. Definition d : nat := 0. Definition q := d. End FF.
  End Sub.
End Omd.
Module Nmd := Omd.Sub.
Module Rmd := Nmd.FF Z.

Module Type STDEF. Definition q : nat := 0. End STDEF.
Module Type UTPUB. Declare Module Sub : USUB. Declare Module R : STDEF. End UTPUB.
Module Opub : UTPUB.
  Module Sub. Module FF (X : FT) : STDEF. Definition q : nat := 0. End FF. End Sub.
  Module R := Sub.FF Z.
End Opub.

Module Ouk : UT.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Ouk.
Module Nuk := Ouk.Sub.
Module Ruk := Nuk.FF Z.
Module Type SUBUK. Definition y : nat := (fun _ : nat => 0) Ruk.q. End SUBUK.
Module Type YUK. Definition y : nat := 0. End YUK.
Module Type FUKT. Declare Module Sub : SUBUK. End FUKT.
Module FUK (X : FT) : FUKT.
  Module Sub. Definition y : nat := 0. End Sub.
End FUK.
Module R1uk := FUK Z.
Module Yuk : YUK := R1uk.Sub.
Module Type PUKT. Parameter p : nat. End PUKT.
Module Puk : PUKT. Definition p := Yuk.y. End Puk.

Module Type UTD.
  Module Sub : USUB. Module FF (X : FT) : ST. Definition q := 1. End FF. End Sub.
End UTD.
Module Od : UTD.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Od.
Module Nd := Od.Sub.
Module Rd := Nd.FF Z.

Module Type RTG. Declare Module G (Y : FT) : ST. End RTG.
Module Type USG. Declare Module FF (X : FT) : RTG. End USG.
Module Type UTG. Declare Module Sub : USG. End UTG.
Module Ogr : UTG.
  Module Sub.
    Module FF (X : FT) : RTG.
      Module G (Y : FT) : ST. Axiom a : nat. Definition q := a. End G.
    End FF.
  End Sub.
End Ogr.
Module Ngr := Ogr.Sub.
Module Rgr := Ngr.FF Z.
Module Sgr := Rgr.G Z.

Module Ogu.
  Module Sub.
    Module FF (X : FT) : RTG.
      Module G (Y : FT) : ST. Axiom a : nat. Definition q := a. End G.
    End FF.
  End Sub.
End Ogu.
Module Ngu := Ogu.Sub.
Module Rgu := Ngu.FF Z.
Module Sgu := Rgu.G Z.

Module M0 : USUB. Module FF (X : FT) : ST. Definition q := 0. End FF. End M0.
Module Type UTA. Module Sub := M0. End UTA.
Module Oa : UTA. Module Sub := M0. End Oa.
Module Na := Oa.Sub.
Module Ra := Na.FF Z.

Module Odu.
  Module Sub : USUB. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Odu.
Module Ndu := Odu.Sub.
Module Rdu := Ndu.FF Z.

Module Type ITN. Declare Module G (Y : FT) : ST. End ITN.
Module Type RTN. Declare Module Inner : ITN. End RTN.
Module Type USN. Declare Module FF (X : FT) : RTN. End USN.
Module Type UTN. Declare Module Sub : USN. End UTN.
Module Ogn : UTN.
  Module Sub.
    Module FF (X : FT) : RTN.
      Module Inner.
        Module G (Y : FT) : ST. Axiom a : nat. Definition q := a. End G.
      End Inner.
    End FF.
  End Sub.
End Ogn.
Module Ngn := Ogn.Sub.
Module Rgn := Ngn.FF Z.
Module Sgn := Rgn.Inner.G Z.
Module Ognu.
  Module Sub.
    Module FF (X : FT) : RTN.
      Module Inner.
        Module G (Y : FT) : ST. Axiom a : nat. Definition q := a. End G.
      End Inner.
    End FF.
  End Sub.
End Ognu.
Module Ngnu := Ognu.Sub.
Module Rgnu := Ngnu.FF Z.
Module Sgnu := Rgnu.Inner.G Z.

Module Type UTW.
  Module Sub.
    Module Sub2 : USUB. Module FF (X : FT) : ST. Definition q := 1. End FF. End Sub2.
  End Sub.
End UTW.
Module Ow : UTW.
  Module Sub.
    Module Sub2. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub2.
  End Sub.
End Ow.
Module Nw := Ow.Sub.Sub2.
Module Rw := Nw.FF Z.

Module HP (Y : FT).
  Module Ps : PT. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Ps.
End HP.
Module RHP := HP Z.
Module Rhp := RHP.Ps.FF Z.

Module HU (Y : FT).
  Module Odu.
    Module Sub : USUB. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
  End Odu.
End HU.
Module RHU := HU Z.
Module Rhu := RHU.Odu.Sub.FF Z.

Module GE (Y : FT) : UTD.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End GE.
Module RGE := GE Z.
Module Rge := RGE.Sub.FF Z.

Module Type HT_P.
  Module Ps : PT. Module FF (X : FT) : ST. Definition q := 1. End FF. End Ps.
End HT_P.
Module RHP_S : HT_P := HP Z.
Module Rhps := RHP_S.Ps.FF Z.

Module HPA := HP.
Module RHPA := HPA Z.
Module Rhpa := RHPA.Ps.FF Z.

Module Ohh2 : HT.
  Module Hid : UT.
    Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
  End Hid.
  Module N := Hid.Sub.
  Module R := N.FF Z.
End Ohh2.

Module Hho (X : FT) : ST.
  Module Hid : UT.
    Module Sub. Module FF (X0 : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
  End Hid.
  Module N := Hid.Sub.
  Module C := N.FF X.
  Definition q := C.q.
End Hho.
Module Rhho := Hho Z.

Module Type STB. Module In. Declare Module G (Y : FT) : ST. End In. End STB.
Module Type USB. Declare Module FF (X : FT) : STB. End USB.
Module Type UTB. Declare Module Sub : USB. End UTB.
Module Ogb : UTB.
  Module Sub.
    Module FF (X : FT) : STB.
      Module In. Module G (Y : FT) : ST. Axiom a : nat. Definition q := a. End G. End In.
    End FF.
  End Sub.
End Ogb.
Module Ngb := Ogb.Sub.
Module Rgb := Ngb.FF Z.
Module J (S : STB) := S.
Module Rgi := J Rgb.
Module Sgi := Rgi.In.G Z.

Module J3 (S : RTG) := S.
Module Rgr2 := J3 Rgr.
Module Sgr2 := Rgr2.G Z.

Module Ogbu.
  Module Sub.
    Module FF (X : FT) : STB.
      Module In. Module G (Y : FT) : ST. Axiom a : nat. Definition q := a. End G. End In.
    End FF.
  End Sub.
End Ogbu.
Module Rgbu := Ogbu.Sub.FF Z.
Module Rgiu := J Rgbu.
Module Sgiu := Rgiu.In.G Z.

Module H2 (Y : FT).
  Module G (X : FT) : ST. Axiom a : nat. Definition q := a. End G.
End H2.
Module RS : RTG := H2 Z.
Module Srs := RS.G Z.

Module Ohd2 : HT.
  Module Hid : HT.
    Module Hid2 : UT.
      Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
    End Hid2.
    Module N := Hid2.Sub.
    Module R := N.FF Z.
  End Hid.
  Module R := Hid.R.
End Ohd2.

Module Hhd2 (X : FT) : ST.
  Module Hid : HT.
    Module Hid2 : UT.
      Module Sub. Module FF (X0 : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
    End Hid2.
    Module N := Hid2.Sub.
    Module R := N.FF X.
  End Hid.
  Definition q := Hid.R.q.
End Hhd2.
Module Rhhd2 := Hhd2 Z.

Module Ohdf : HT.
  Module Hid : HT.
    Module Ps : USUB. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Ps.
    Module R := Ps.FF Z.
  End Hid.
  Module R := Hid.R.
End Ohdf.

Module Hhdf (X : FT) : ST.
  Module Hid : HT.
    Module Ps : USUB. Module FF (X0 : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Ps.
    Module R := Ps.FF X.
  End Hid.
  Definition q := Hid.R.q.
End Hhdf.
Module Rhhdf := Hhdf Z.

Module IdP (X : PT) := X.
Module P2 := IdP Ps.
Module Rp2 := P2.FF Z.

Module Type UTBOD.
  Module Sub. Module FF (X : FT) : ST. Definition q := 1. End FF. End Sub.
End UTBOD.
Module Obod : UTBOD.
  Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Obod.
Module Rbod := Obod.Sub.FF Z.

Module Type ITS. Declare Module Sub2 : USUB. End ITS.
Module Type RTS. Declare Module Inner : ITS. End RTS.
Module Ois.
  Module Sub.
    Module FF (X : FT) : RTS.
      Module Inner : ITS.
        Module Sub2. Module FF (Y : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub2.
      End Inner.
    End FF.
  End Sub.
End Ois.
Module Ris := Ois.Sub.FF Z.
Module Sis := Ris.Inner.Sub2.FF Z.
Module Ohs : HT.
  Module Rg := Ois.Sub.FF Z.
  Module R := Rg.Inner.Sub2.FF Z.
End Ohs.

Module Type UTI. Module Inner. Declare Module FF (X : FT) : ST. End Inner. End UTI.
Module Type RTI.
  Module Sub : UTI.
    Module Inner. Module FF (X : FT) : ST. Definition q := 1. End FF. End Inner.
  End Sub.
End RTI.
Module GT1 (Y : FT) : RTI.
  Module Sub.
    Module Inner. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Inner.
  End Sub.
End GT1.
Module RGT := GT1 Z.
Module Rgt := RGT.Sub.Inner.FF Z.

Module Type DT40. Declare Module FF (X : FT) : ST. End DT40.
Module Type DT39. Declare Module D40 : DT40. End DT39.
Module Type DT38. Declare Module D39 : DT39. End DT38.
Module Type DT37. Declare Module D38 : DT38. End DT37.
Module Type DT36. Declare Module D37 : DT37. End DT36.
Module Type DT35. Declare Module D36 : DT36. End DT35.
Module Type DT34. Declare Module D35 : DT35. End DT34.
Module Type DT33. Declare Module D34 : DT34. End DT33.
Module Type DT32. Declare Module D33 : DT33. End DT32.
Module Type DT31. Declare Module D32 : DT32. End DT31.
Module Type DT30. Declare Module D31 : DT31. End DT30.
Module Type DT29. Declare Module D30 : DT30. End DT29.
Module Type DT28. Declare Module D29 : DT29. End DT28.
Module Type DT27. Declare Module D28 : DT28. End DT27.
Module Type DT26. Declare Module D27 : DT27. End DT26.
Module Type DT25. Declare Module D26 : DT26. End DT25.
Module Type DT24. Declare Module D25 : DT25. End DT24.
Module Type DT23. Declare Module D24 : DT24. End DT23.
Module Type DT22. Declare Module D23 : DT23. End DT22.
Module Type DT21. Declare Module D22 : DT22. End DT21.
Module Type DT20. Declare Module D21 : DT21. End DT20.
Module Type DT19. Declare Module D20 : DT20. End DT19.
Module Type DT18. Declare Module D19 : DT19. End DT18.
Module Type DT17. Declare Module D18 : DT18. End DT17.
Module Type DT16. Declare Module D17 : DT17. End DT16.
Module Type DT15. Declare Module D16 : DT16. End DT15.
Module Type DT14. Declare Module D15 : DT15. End DT14.
Module Type DT13. Declare Module D14 : DT14. End DT13.
Module Type DT12. Declare Module D13 : DT13. End DT12.
Module Type DT11. Declare Module D12 : DT12. End DT11.
Module Type DT10. Declare Module D11 : DT11. End DT10.
Module Type DT9. Declare Module D10 : DT10. End DT9.
Module Type DT8. Declare Module D9 : DT9. End DT8.
Module Type DT7. Declare Module D8 : DT8. End DT7.
Module Type DT6. Declare Module D7 : DT7. End DT6.
Module Type DT5. Declare Module D6 : DT6. End DT5.
Module Type DT4. Declare Module D5 : DT5. End DT4.
Module Type DT3. Declare Module D4 : DT4. End DT3.
Module Type DT2. Declare Module D3 : DT3. End DT2.
Module Type DT1. Declare Module D2 : DT2. End DT1.
Module Type DT0. Declare Module D1 : DT1. End DT0.
Module GD (Y : FT) : DT0.
  Module D1. Module D2. Module D3. Module D4. Module D5. Module D6. Module D7. Module D8.
  Module D9. Module D10. Module D11. Module D12. Module D13. Module D14. Module D15. Module D16.
  Module D17. Module D18. Module D19. Module D20. Module D21. Module D22. Module D23. Module D24.
  Module D25. Module D26. Module D27. Module D28. Module D29. Module D30. Module D31. Module D32.
  Module D33. Module D34. Module D35. Module D36. Module D37. Module D38. Module D39. Module D40.
    Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF.
  End D40. End D39. End D38. End D37. End D36. End D35. End D34. End D33. End D32. End D31.
  End D30. End D29. End D28. End D27. End D26. End D25. End D24. End D23. End D22. End D21.
  End D20. End D19. End D18. End D17. End D16. End D15. End D14. End D13. End D12. End D11.
  End D10. End D9. End D8. End D7. End D6. End D5. End D4. End D3. End D2. End D1.
End GD.
Module RGD := GD Z.
Module Rgd := RGD.D1.D2.D3.D4.D5.D6.D7.D8.D9.D10.D11.D12.D13.D14.D15.D16.D17.D18.D19.D20.D21.D22.D23.D24.D25.D26.D27.D28.D29.D30.D31.D32.D33.D34.D35.D36.D37.D38.D39.D40.FF Z.

Module Type UTTR.
  Module Sub. Module FF (X : FT). Definition q := 1. End FF. End Sub.
End UTTR.
Module Otr : UTTR.
  Module Sub. Module FF (X : FT). Definition q := 1. End FF. End Sub.
End Otr.
Module Rtr := Otr.Sub.FF Z.

Module Type RTO. Declare Module O : UT. End RTO.
Module GO2 (Y : FT) : RTO.
  Module O : UT.
    Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
  End O.
End GO2.
Module RGO2 := GO2 Z.
Module Rgo2 := RGO2.O.Sub.FF Z.

Module Ars := J3 RS.
Module Sars := Ars.G Z.
Module Type RTP. Declare Module Ps : PT. End RTP.
Module H3 (Y : FT).
  Module Ps : PT. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Ps.
End H3.
Module RSP : RTP := H3 Z.
Module J4 (S : RTP) := S.
Module Asp := J4 RSP.
Module Sasp := Asp.Ps.FF Z.
Module Srsp := RSP.Ps.FF Z.

Module Type UTD2.
  Module Sub : UT.
    Module Sub. Module FF (X : FT) : ST. Definition q := 1. End FF. End Sub.
  End Sub.
End UTD2.
Module GE2 (Y : FT) : UTD2.
  Module Sub.
    Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
  End Sub.
End GE2.
Module RGE2 := GE2 Z.
Module Rge2 := RGE2.Sub.Sub.FF Z.

Module Type RTD. Module G (Y : FT) : ST. Definition q := 1. End G. End RTD.
Module Type USD. Declare Module FF (X : FT) : RTD. End USD.
Declare Module Dd : USD.
Module Rdd := Dd.FF Z.
Module Sdd := Rdd.G Z.

Module Na2 : UT := Ou.
Module Rna := Na2.Sub.FF Z.
Module Nna := Na2.Sub.
Module Rnn := Nna.FF Z.
Module IdO (X : UT) := X.
Module Aid : UT := IdO Ou.
Module Raid := Aid.Sub.FF Z.
Module Nau : USUB := Ou.Sub.
Module Rnau := Nau.FF Z.

Module Type UTX. Module FF (X : FT) : ST. Definition q := 1. End FF. End UTX.
Declare Module Dx : UTX.
Module Rdx := Dx.FF Z.

Module Type T2. Declare Module App : STB. End T2.
Module Os2 : T2. Module App := Ogbu.Sub.FF Z. End Os2.
Module Rgx := J Os2.App.
Module Sgx := Rgx.In.G Z.

Module Type DTE. Module E : UT := Ou. End DTE.
Declare Module De : DTE.
Module Rde := De.E.Sub.FF Z.

Module Rin := IdO Na2.
Module Sin := Rin.Sub.FF Z.
Module Ria := IdO Aid.
Module Sia := Ria.Sub.FF Z.
Module Rin2 := IdO Rin.
Module Sin2 := Rin2.Sub.FF Z.
Module Type DTA. Module E : UT := IdO Ou. End DTA.
Declare Module Da : DTA.
Module Rda := Da.E.Sub.FF Z.
Module Nb := Na2.
Module Rnb := Nb.Sub.FF Z.
Module Type FUN (X : FT). Parameter q : nat. End FUN.
Module Gf : FUN := Ou.Sub.FF.
Module Rgf := Gf Z.

Module GA (Y : FT).
  Module Na5 : UT := Ou.
  Module Ab5 : UT := IdO Ou.
End GA.
Module RGA := GA Z.
Module Rga := RGA.Na5.Sub.FF Z.
Module Rgb5 := RGA.Ab5.Sub.FF Z.
Module Ohn : HT.
  Module Na6 : UT := Ou.
  Module R := Na6.Sub.FF Z.
End Ohn.
Module Na3 : UT := Na2.
Module Rn3 := Na3.Sub.FF Z.
Module Wn. Module Na4 : UT := Ou. End Wn.
Module Rwn := IdO Wn.Na4.
Module Swn := Rwn.Sub.FF Z.
Module Ouc.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End Ouc.
Module Aidc : UT := IdO Ouc.
Module Riac := IdO Aidc.
Module Nia := Riac.Sub.
Module Sna := Nia.FF Z.
Module Na2c : UT := Ouc.
Module Rinc := IdO Na2c.
Module Nin := Rinc.Sub.
Module Snn := Nin.FF Z.
Module Type FUN2 (Y : FT) (X : FT). Parameter q : nat. End FUN2.
Module Gf2 : FUN := Gf.
Module Rgf2 := Gf2 Z.
Module Guf := Gf.
Module Rguf := Guf Z.
Module F2c (Y : FT) (X : FT) : ST. Axiom a : nat. Definition q := a. End F2c.
Module Gf2p : FUN2 := F2c.
Module Gpp := Gf2p Z.
Module Rgpp := Gpp Z.
Module Gq : FUN := F2c Z.
Module Rgq := Gq Z.
Module HF (Y : FT). Module Gf : FUN := Ou.Sub.FF. End HF.
Module Hfz := HF Z.
Module Rhf := Hfz.Gf Z.
Module Type DTF. Module Gf : FUN := Ou.Sub.FF. End DTF.
Declare Module Df : DTF.
Module Rdf := Df.Gf Z.
Module Ou2. Module Gf : FUN := Ou.Sub.FF. End Ou2.
Module Ko2 := Ou2.
Module Rko := Ko2.Gf Z.
Module Gu0 := Ou.Sub.FF.
Module Rgu0 := Gu0 Z.
Module F0c (X : FT) : ST. Axiom a : nat. Definition q := a. End F0c.
Module Ofa : UT. Module Sub. Module FF := F0c. End Sub. End Ofa.
Module Nfa := Ofa.Sub.
Module Rfa := Nfa.FF Z.
Module Ofe : UT. Module Sub. Module FF (X : FT) := F0c X. End Sub. End Ofe.
Module Rfe := Ofe.Sub.FF Z.
Module Ofp : UT. Module Sub. Module FF := F2c Z. End Sub. End Ofp.
Module Rfp := Ofp.Sub.FF Z.
Module Ofs : UT.
  Module Sub.
    Module FF0 (X : FT) : ST. Axiom a : nat. Definition q := a. End FF0.
    Module FF := FF0.
  End Sub.
End Ofs.
Module Rfs := Ofs.Sub.FF Z.
Module Fni (X : FT) := Ni.FF X.
Module Rfni := Fni Z.
Module Psf : PT. Module FF : FUN := F0c. End Psf.
Module Rpsf := Psf.FF Z.
Module Type USUB2. Declare Module Sub2 : USUB. End USUB2.
Module Type UT2. Declare Module Sub : USUB2. End UT2.
Module O3.
  Module Sub. Module Sub2. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub2. End Sub.
End O3.
Module IdU2 (X : UT2) := X.
Module Oi3 := IdU2 O3.
Module N3 := Oi3.Sub.
Module I3 (X : USUB2) := X.
Module C31 := I3 N3.
Module C32. Include C31. End C32.
Module A3 := C32.Sub2.FF Z.
Module O0.
  Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub.
End O0.
Module IdU0 (X : UT) := X.
Module Oi0 := IdU0 O0.
Module N0 := Oi0.Sub.
Module I0 (X : USUB) := X.
Module C01 := I0 N0.
Module C02. Include C01. End C02.
Module A0 := C02.FF Z.
Module Type UT5.
  Module Sub. Module FF (X : FT). Module In : ST. Definition q := 1. End In. End FF. End Sub.
End UT5.
Module O5 : UT5.
  Module Sub. Module FF (X : FT). Module In : ST. Definition q := 1. End In. End FF. End Sub.
End O5.
Module N5 := O5.Sub.
Module A5 := N5.FF Z.
Module Type DTN. Module G := Ni.FF. End DTN.
Declare Module Dn : DTN.
Module Rdn := Dn.G Z.
Module Type UTG0. Module Sub. Module G := F0c. End Sub. End UTG0.
Module Og0 : UTG0.
  Module Sub. Module G (X : FT) : ST. Axiom a : nat. Definition q := a. End G. End Sub.
End Og0.
Module Ng0 := Og0.Sub.
Module Rg0 := Ng0.G Z.
Module Type RTL. Module G := F0c. End RTL.
Module Type USL. Declare Module FF (X : FT) : RTL. End USL.
Module Type UTL. Declare Module Sub : USL. End UTL.
Module Ol : UTL.
  Module Sub.
    Module FF (X : FT) : RTL.
      Module G (Y : FT) : ST. Axiom a : nat. Definition q := a. End G.
    End FF.
  End Sub.
End Ol.
Module Nl := Ol.Sub.
Module Rl := Nl.FF Z.
Module Sl := Rl.G Z.
Module Nwl : UT with Module Sub := Ou.Sub := Ou.
Module Rwl := Nwl.Sub.FF Z.
Declare Module Dwl : UT with Module Sub := Ou.Sub.
Module Rdwl := Dwl.Sub.FF Z.
Module Type STB8. Declare Module In : ST. End STB8.
Module Type USUB8. Declare Module FF (X : FT) : STB8. End USUB8.
Module Type UT8. Declare Module Sub : USUB8. End UT8.
Module Big8.
  Module Ou8 (Yq : FT).
    Module Sub.
      Module FF (X : FT) : STB8. Module In : ST. Definition q := 0. End In. End FF.
    End Sub.
  End Ou8.
  Module O8 : UT8 := Ou8 Z.
End Big8.
Module Bg8 := Big8.
Module N8 := Bg8.O8.Sub.
Module HB8 (Xp : FT) : STB8.
  Module Cb := N8.FF Xp. Module In : ST. Definition q := Cb.In.q. End In.
End HB8.
Module A8 := HB8 Z.
Module Big6.
  Module Ou6. Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub. End Ou6.
  Module O6 : UT := Ou6.
End Big6.
Module Bg6 := Big6.
Module N6 := Bg6.O6.Sub.
Module R6 := N6.FF Z.
Module Big7.
  Module Ou7. Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub. End Ou7.
  Module O7 : UT := IdO Ou7.
End Big7.
Module Bg7 := Big7.
Module N7 := Bg7.O7.Sub.
Module R7 := N7.FF Z.
Module Bg62 := Bg6.
Module N62 := Bg62.O6.Sub.
Module R62 := N62.FF Z.
Module Type BIG6T. Declare Module O6 : UT. End BIG6T.
Module IdBig6 (X : BIG6T) := X.
Module Bi6 := IdBig6 Big6.
Module Ni6 := Bi6.O6.Sub.
Module Ri6 := Ni6.FF Z.
Module Xm. Module FF (Y : FT) : ST. Definition q := 1. End FF. End Xm.
Module Type UTX0. Module Sub := Xm. End UTX0.
Module Ox : UTX0.
  Module Sub. Module FF (Y : FT) : ST. Definition q := 0. End FF. End Sub.
End Ox.
Module Rx := Ox.Sub.FF Z.
Module HWn (Y : FT). Module Nh : UT with Module Sub := Ou.Sub := Ou. End HWn.
Module RWn := HWn Z.
Module Rhn := RWn.Nh.Sub.FF Z.
Module HWo (Y : FT).
  Module Ouh.
    Module Sub. Module FF (X : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
  End Ouh.
  Module Nho : UT with Module Sub := Ouh.Sub := Ouh.
End HWo.
Module RWo := HWo Z.
Module Rho := RWo.Nho.Sub.FF Z.
Module Owx : UT with Module Sub := Xm.
  Module Sub. Module FF (Y : FT) : ST. Definition q := 0. End FF. End Sub.
End Owx.
Module Rxw := Owx.Sub.FF Z.
Module Owxa : UT with Module Sub := Xm.
  Module Sub. Module FF (Y : FT) : ST. Axiom a : nat. Definition q := a. End FF. End Sub.
End Owxa.
Module Rxwa := Owxa.Sub.FF Z.
Module Ouw. Module Sub. Module FF (X : FT) : ST. Definition q := 0. End FF. End Sub. End Ouw.
Module Owm : (UT with Module Sub := Ouw.Sub) := Ouw.
Module Owma := Owm.
Module Nwma := Owma.Sub.
Module Rwma := Nwma.FF Z.
Module Owmb := Owma.
Module Nwmb := Owmb.Sub.
Module Rwmb := Nwmb.FF Z.
Module Owmi := IdU0 Owm.
Module Nwmi := Owmi.Sub.
Module Rwmi := Nwmi.FF Z.

Definition f269 : nat := Rs.q.
Definition f270 : nat := Rn.Inner.q.
Definition f271 : nat := Rh.q.
Definition f272 : nat := Ru.q.
Definition f273 : nat := Rp.q.
Definition f274 : nat := Oh.R.q.
Definition f275 : nat := Rci.q.
Definition f276 : nat := Ric.q.
Definition f277 : nat := Rpc.q.
Definition f278 : nat := Rgo.q.
Definition f279 : nat := Ral.q.
Definition f280 : nat := Rgs.q.
Definition f281 : nat := Rhh.q.
Definition f282 : nat := Rmd.q.
Definition f283 : nat := Opub.R.q.
Definition f284 : nat := Puk.p.
Definition f285 : nat := Rd.q.
Definition f286 : nat := Sgr.q.
Definition f287 : nat := Sgu.q.
Definition f288 : nat := Ra.q.
Definition f289 : nat := Rdu.q.
Definition f290 : nat := Sgn.q.
Definition f291 : nat := Sgnu.q.
Definition f292 : nat := Rw.q.
Definition f293 : nat := Rhp.q.
Definition f294 : nat := Rhu.q.
Definition f295 : nat := Rge.q.
Definition f296 : nat := Rhps.q.
Definition f297 : nat := Rhpa.q.
Definition f298 : nat := Ohh2.R.q.
Definition f299 : nat := Rhho.q.
Definition f300 : nat := Sgi.q.
Definition f301 : nat := Sgr2.q.
Definition f302 : nat := Sgiu.q.
Definition f303 : nat := Srs.q.
Definition f304 : nat := Ohd2.R.q.
Definition f305 : nat := Rhhd2.q.
Definition f306 : nat := Ohdf.R.q.
Definition f307 : nat := Rhhdf.q.
Definition f308 : nat := Rp2.q.
Definition f309 : nat := Rbod.q.
Definition f310 : nat := Sis.q.
Definition f311 : nat := Ohs.R.q.
Definition f312 : nat := Rgt.q.
Definition f313 : nat := Rgd.q.
Definition f314 : nat := Rtr.q.
Definition f315 : nat := Rgo2.q.
Definition f316 : nat := Sars.q.
Definition f317 : nat := Sasp.q.
Definition f318 : nat := Srsp.q.
Definition f319 : nat := Rge2.q.
Definition f320 : nat := Sdd.q.
Definition f321 : nat := Rna.q.
Definition f322 : nat := Rnn.q.
Definition f323 : nat := Raid.q.
Definition f324 : nat := Rnau.q.
Definition f325 : nat := Rdx.q.
Definition f326 : nat := Sgx.q.
Definition f327 : nat := Rde.q.
Definition f328 : nat := Sin.q.
Definition f329 : nat := Sia.q.
Definition f330 : nat := Sin2.q.
Definition f331 : nat := Rda.q.
Definition f332 : nat := Rnb.q.
Definition f333 : nat := Rgf.q.
Definition f334 : nat := Rga.q.
Definition f335 : nat := Rgb5.q.
Definition f336 : nat := Ohn.R.q.
Definition f337 : nat := Rn3.q.
Definition f338 : nat := Swn.q.
Definition f339 : nat := Sna.q.
Definition f340 : nat := Snn.q.
Definition f341 : nat := Rgf2.q.
Definition f342 : nat := Rguf.q.
Definition f343 : nat := Rgpp.q.
Definition f344 : nat := Rgq.q.
Definition f345 : nat := Rhf.q.
Definition f346 : nat := Rdf.q.
Definition f347 : nat := Rko.q.
Definition f348 : nat := Rgu0.q.
Definition f349 : nat := Rfa.q.
Definition f350 : nat := Rfe.q.
Definition f351 : nat := Rfp.q.
Definition f352 : nat := Rfs.q.
Definition f353 : nat := Rfni.q.
Definition f354 : nat := Rpsf.q.
Definition f355 : nat := A3.q.
Definition f356 : nat := A0.q.
Definition f357 : nat := A5.In.q.
Definition f358 : nat := Rdn.q.
Definition f359 : nat := Rg0.q.
Definition f360 : nat := Sl.q.
Definition f361 : nat := Rwl.q.
Definition f362 : nat := Rdwl.q.
Definition f363 : nat := A8.In.q.
Definition f364 : nat := R6.q.
Definition f365 : nat := R7.q.
Definition f366 : nat := R62.q.
Definition f367 : nat := Ri6.q.
Definition f368 : nat := Rx.q.
Definition f369 : nat := Rhn.q.
Definition f370 : nat := Rho.q.
Definition f371 : nat := Rxw.q.
Definition f372 : nat := Rxwa.q.
Definition f373 : nat := Rwma.q.
Definition f374 : nat := Rwmb.q.
Definition f375 : nat := Rwmi.q.
Print Assumptions f269.
Print Assumptions f270.
Print Assumptions f271.
Print Assumptions f272.
Print Assumptions f273.
Print Assumptions f274.
Print Assumptions f275.
Print Assumptions f276.
Print Assumptions f277.
Print Assumptions f278.
Print Assumptions f279.
Print Assumptions f280.
Print Assumptions f281.
Print Assumptions f282.
Print Assumptions f283.
Print Assumptions f284.
Print Assumptions f285.
Print Assumptions f286.
Print Assumptions f287.
Print Assumptions f288.
Print Assumptions f289.
Print Assumptions f290.
Print Assumptions f291.
Print Assumptions f292.
Print Assumptions f293.
Print Assumptions f294.
Print Assumptions f295.
Print Assumptions f296.
Print Assumptions f297.
Print Assumptions f298.
Print Assumptions f299.
Print Assumptions f300.
Print Assumptions f301.
Print Assumptions f302.
Print Assumptions f303.
Print Assumptions f304.
Print Assumptions f305.
Print Assumptions f306.
Print Assumptions f307.
Print Assumptions f308.
Print Assumptions f309.
Print Assumptions f310.
Print Assumptions f311.
Print Assumptions f312.
Print Assumptions f313.
Print Assumptions f314.
Print Assumptions f315.
Print Assumptions f316.
Print Assumptions f317.
Print Assumptions f318.
Print Assumptions f319.
Print Assumptions f320.
Print Assumptions f321.
Print Assumptions f322.
Print Assumptions f323.
Print Assumptions f324.
Print Assumptions f325.
Print Assumptions f326.
Print Assumptions f327.
Print Assumptions f328.
Print Assumptions f329.
Print Assumptions f330.
Print Assumptions f331.
Print Assumptions f332.
Print Assumptions f333.
Print Assumptions f334.
Print Assumptions f335.
Print Assumptions f336.
Print Assumptions f337.
Print Assumptions f338.
Print Assumptions f339.
Print Assumptions f340.
Print Assumptions f341.
Print Assumptions f342.
Print Assumptions f343.
Print Assumptions f344.
Print Assumptions f345.
Print Assumptions f346.
Print Assumptions f347.
Print Assumptions f348.
Print Assumptions f349.
Print Assumptions f350.
Print Assumptions f351.
Print Assumptions f352.
Print Assumptions f353.
Print Assumptions f354.
Print Assumptions f355.
Print Assumptions f356.
Print Assumptions f357.
Print Assumptions f358.
Print Assumptions f359.
Print Assumptions f360.
Print Assumptions f361.
Print Assumptions f362.
Print Assumptions f363.
Print Assumptions f364.
Print Assumptions f365.
Print Assumptions f366.
Print Assumptions f367.
Print Assumptions f368.
Print Assumptions f369.
Print Assumptions f370.
Print Assumptions f371.
Print Assumptions f372.
Print Assumptions f373.
Print Assumptions f374.
Print Assumptions f375.
