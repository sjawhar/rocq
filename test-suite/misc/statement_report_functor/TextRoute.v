(* Rows F811 to F822 of misc/statement_report_functor.sh: one module for
   each route on which the walk could take an entry from a type's text, a
   declared module's own type or a module below an application, each read
   with Print Assumptions beside it. Each closure names the constant that
   Print Assumptions names, under its own path where Print Assumptions
   prints it through an alias (pinned).

   F811, F812 (P2a): a typed manifest Sub : ST := X in a declared module's
   type, X.c resting on ax (s) or closed (sz). F813 to F818: an ascribed
   alias Na : U := Ou whose type U writes Sub : ST := X while Ou's Sub
   rests on oa, directly (P2b), through a chain of 70 aliases (P2c), and
   through three identity applications (P2e); each sz is the closed twin.
   F819, F820 (P3): a functor parameter X : XT whose type writes
   G : FUN := Fs, applied to Arg whose G is Fs2 (s, a2) or Fs (s0, closed).
   F821, F822 (P4): the result type ST of F writes P : PT := E while F's
   body writes P := E2 (s), or the type writes P := E2 too (s2); both name
   E2.a. *)

Set Printing Fully Qualified.

Module P2a.
Module Type ST. Parameter c : nat. End ST.
Module X. Axiom ax : nat. Definition c := ax. End X.
Module Xz. Definition c := 0. End Xz.
Module Type DT. Module Sub : ST := X. End DT.
Module Type DTz. Module Sub : ST := Xz. End DTz.
Declare Module D : DT.
Declare Module Dz : DTz.
Definition s := D.Sub.c.
Definition sz := Dz.Sub.c.
End P2a.

Module P2b.
Module Type ST. Parameter c : nat. End ST.
Module X. Definition c := 0. End X.
Module Xa. Axiom ax : nat. Definition c := ax. End Xa.
Module Ou. Module Sub. Axiom oa : nat. Definition c := oa. End Sub. End Ou.
Module Ouz. Module Sub. Definition c := 0. End Sub. End Ouz.
Module Type U. Module Sub : ST := X. End U.
Module Type Ua. Module Sub : ST := Xa. End Ua.
Module Na : U := Ou.
Module Naz : Ua := Ouz.
Definition s := Na.Sub.c.
Definition sz := Naz.Sub.c.
End P2b.

Module P2c.
Module Type ST. Parameter c : nat. End ST.
Module X. Definition c := 0. End X.
Module Xa. Axiom ax : nat. Definition c := ax. End Xa.
Module Ou. Module Sub. Axiom oa : nat. Definition c := oa. End Sub. End Ou.
Module Ouz. Module Sub. Definition c := 0. End Sub. End Ouz.
Module Type U. Module Sub : ST := X. End U.
Module Type Ua. Module Sub : ST := Xa. End Ua.
Module C1 := Ou. Module Cz1 := Ouz.
Module C2 := C1. Module Cz2 := Cz1.
Module C3 := C2. Module Cz3 := Cz2.
Module C4 := C3. Module Cz4 := Cz3.
Module C5 := C4. Module Cz5 := Cz4.
Module C6 := C5. Module Cz6 := Cz5.
Module C7 := C6. Module Cz7 := Cz6.
Module C8 := C7. Module Cz8 := Cz7.
Module C9 := C8. Module Cz9 := Cz8.
Module C10 := C9. Module Cz10 := Cz9.
Module C11 := C10. Module Cz11 := Cz10.
Module C12 := C11. Module Cz12 := Cz11.
Module C13 := C12. Module Cz13 := Cz12.
Module C14 := C13. Module Cz14 := Cz13.
Module C15 := C14. Module Cz15 := Cz14.
Module C16 := C15. Module Cz16 := Cz15.
Module C17 := C16. Module Cz17 := Cz16.
Module C18 := C17. Module Cz18 := Cz17.
Module C19 := C18. Module Cz19 := Cz18.
Module C20 := C19. Module Cz20 := Cz19.
Module C21 := C20. Module Cz21 := Cz20.
Module C22 := C21. Module Cz22 := Cz21.
Module C23 := C22. Module Cz23 := Cz22.
Module C24 := C23. Module Cz24 := Cz23.
Module C25 := C24. Module Cz25 := Cz24.
Module C26 := C25. Module Cz26 := Cz25.
Module C27 := C26. Module Cz27 := Cz26.
Module C28 := C27. Module Cz28 := Cz27.
Module C29 := C28. Module Cz29 := Cz28.
Module C30 := C29. Module Cz30 := Cz29.
Module C31 := C30. Module Cz31 := Cz30.
Module C32 := C31. Module Cz32 := Cz31.
Module C33 := C32. Module Cz33 := Cz32.
Module C34 := C33. Module Cz34 := Cz33.
Module C35 := C34. Module Cz35 := Cz34.
Module C36 := C35. Module Cz36 := Cz35.
Module C37 := C36. Module Cz37 := Cz36.
Module C38 := C37. Module Cz38 := Cz37.
Module C39 := C38. Module Cz39 := Cz38.
Module C40 := C39. Module Cz40 := Cz39.
Module C41 := C40. Module Cz41 := Cz40.
Module C42 := C41. Module Cz42 := Cz41.
Module C43 := C42. Module Cz43 := Cz42.
Module C44 := C43. Module Cz44 := Cz43.
Module C45 := C44. Module Cz45 := Cz44.
Module C46 := C45. Module Cz46 := Cz45.
Module C47 := C46. Module Cz47 := Cz46.
Module C48 := C47. Module Cz48 := Cz47.
Module C49 := C48. Module Cz49 := Cz48.
Module C50 := C49. Module Cz50 := Cz49.
Module C51 := C50. Module Cz51 := Cz50.
Module C52 := C51. Module Cz52 := Cz51.
Module C53 := C52. Module Cz53 := Cz52.
Module C54 := C53. Module Cz54 := Cz53.
Module C55 := C54. Module Cz55 := Cz54.
Module C56 := C55. Module Cz56 := Cz55.
Module C57 := C56. Module Cz57 := Cz56.
Module C58 := C57. Module Cz58 := Cz57.
Module C59 := C58. Module Cz59 := Cz58.
Module C60 := C59. Module Cz60 := Cz59.
Module C61 := C60. Module Cz61 := Cz60.
Module C62 := C61. Module Cz62 := Cz61.
Module C63 := C62. Module Cz63 := Cz62.
Module C64 := C63. Module Cz64 := Cz63.
Module C65 := C64. Module Cz65 := Cz64.
Module C66 := C65. Module Cz66 := Cz65.
Module C67 := C66. Module Cz67 := Cz66.
Module C68 := C67. Module Cz68 := Cz67.
Module C69 := C68. Module Cz69 := Cz68.
Module C70 := C69. Module Cz70 := Cz69.
Module Na : U := C70.
Module Naz : Ua := Cz70.
Definition s := Na.Sub.c.
Definition sz := Naz.Sub.c.
End P2c.

Module P2e.
Module Type ST. Parameter c : nat. End ST.
Module Type OT. Declare Module Sub : ST. End OT.
Module Id (A : OT) := A.
Module X. Definition c := 0. End X.
Module Xa. Axiom ax : nat. Definition c := ax. End Xa.
Module Ou. Module Sub. Axiom oa : nat. Definition c := oa. End Sub. End Ou.
Module Ouz. Module Sub. Definition c := 0. End Sub. End Ouz.
Module Type U. Module Sub : ST := X. End U.
Module Type Ua. Module Sub : ST := Xa. End Ua.
Module C1 := Id Ou. Module Cz1 := Id Ouz.
Module C2 := Id C1. Module Cz2 := Id Cz1.
Module C3 := Id C2. Module Cz3 := Id Cz2.
Module Na : U := C3.
Module Naz : Ua := Cz3.
Definition s := Na.Sub.c.
Definition sz := Naz.Sub.c.
End P2e.

Module P3.
Module Type ELT. Parameter t : nat. End ELT.
Module Type CT. Parameter c : nat. End CT.
Module Type FUN (Y : ELT). Parameter c : nat. End FUN.
Module Fs (Y : ELT) : CT. Definition c := 0. End Fs.
Module Fs2 (Y : ELT) : CT. Axiom a2 : nat. Definition c := a2. End Fs2.
Module N. Definition t := 0. End N.
Module Type XT. Module G : FUN := Fs. End XT.
Module Fx (X : XT). Module R := X.G N. Definition q := R.c. End Fx.
Module Arg. Module G : FUN := Fs2. End Arg.
Module M := Fx Arg.
Definition s := M.q.
Module Arg0. Module G := Fs. End Arg0.
Module M0 := Fx Arg0.
Definition s0 := M0.q.
End P3.

Module P4.
Module Type FT. Parameter p : nat. End FT.
Module Type PT. Parameter c : nat. End PT.
Module E. Definition c := 0. End E.
Module E2. Axiom a : nat. Definition c := a. End E2.
Module Type ST. Module P : PT := E. End ST.
Module F (X : FT) : ST. Module P := E2. End F.
Module Z. Definition p := 0. End Z.
Module App := F Z.
Definition s := App.P.c.
Module Type ST2. Module P := E2. End ST2.
Module F2 (X : FT) : ST2. Module P := E2. End F2.
Module App2 := F2 Z.
Definition s2 := App2.P.c.
End P4.

Print Assumptions P2a.s.
Print Assumptions P2a.sz.
Print Assumptions P2b.s.
Print Assumptions P2b.sz.
Print Assumptions P2c.s.
Print Assumptions P2c.sz.
Print Assumptions P2e.s.
Print Assumptions P2e.sz.
Print Assumptions P3.s.
Print Assumptions P3.s0.
Print Assumptions P4.s.
Print Assumptions P4.s2.
