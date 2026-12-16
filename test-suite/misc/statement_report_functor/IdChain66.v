(* Rows V41 and V42 of misc/statement_report_functor.sh: TextRoute.v's
   P2e with a chain of 66 identity applications in place of 3, on which
   coqc's Print Assumptions does not end within 180 seconds. s names
   Ou.Sub.oa, the constant Print Assumptions names on P2e's s through the
   ascribed alias Na; sz, the closed twin, names nothing. *)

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
Module C4 := Id C3. Module Cz4 := Id Cz3.
Module C5 := Id C4. Module Cz5 := Id Cz4.
Module C6 := Id C5. Module Cz6 := Id Cz5.
Module C7 := Id C6. Module Cz7 := Id Cz6.
Module C8 := Id C7. Module Cz8 := Id Cz7.
Module C9 := Id C8. Module Cz9 := Id Cz8.
Module C10 := Id C9. Module Cz10 := Id Cz9.
Module C11 := Id C10. Module Cz11 := Id Cz10.
Module C12 := Id C11. Module Cz12 := Id Cz11.
Module C13 := Id C12. Module Cz13 := Id Cz12.
Module C14 := Id C13. Module Cz14 := Id Cz13.
Module C15 := Id C14. Module Cz15 := Id Cz14.
Module C16 := Id C15. Module Cz16 := Id Cz15.
Module C17 := Id C16. Module Cz17 := Id Cz16.
Module C18 := Id C17. Module Cz18 := Id Cz17.
Module C19 := Id C18. Module Cz19 := Id Cz18.
Module C20 := Id C19. Module Cz20 := Id Cz19.
Module C21 := Id C20. Module Cz21 := Id Cz20.
Module C22 := Id C21. Module Cz22 := Id Cz21.
Module C23 := Id C22. Module Cz23 := Id Cz22.
Module C24 := Id C23. Module Cz24 := Id Cz23.
Module C25 := Id C24. Module Cz25 := Id Cz24.
Module C26 := Id C25. Module Cz26 := Id Cz25.
Module C27 := Id C26. Module Cz27 := Id Cz26.
Module C28 := Id C27. Module Cz28 := Id Cz27.
Module C29 := Id C28. Module Cz29 := Id Cz28.
Module C30 := Id C29. Module Cz30 := Id Cz29.
Module C31 := Id C30. Module Cz31 := Id Cz30.
Module C32 := Id C31. Module Cz32 := Id Cz31.
Module C33 := Id C32. Module Cz33 := Id Cz32.
Module C34 := Id C33. Module Cz34 := Id Cz33.
Module C35 := Id C34. Module Cz35 := Id Cz34.
Module C36 := Id C35. Module Cz36 := Id Cz35.
Module C37 := Id C36. Module Cz37 := Id Cz36.
Module C38 := Id C37. Module Cz38 := Id Cz37.
Module C39 := Id C38. Module Cz39 := Id Cz38.
Module C40 := Id C39. Module Cz40 := Id Cz39.
Module C41 := Id C40. Module Cz41 := Id Cz40.
Module C42 := Id C41. Module Cz42 := Id Cz41.
Module C43 := Id C42. Module Cz43 := Id Cz42.
Module C44 := Id C43. Module Cz44 := Id Cz43.
Module C45 := Id C44. Module Cz45 := Id Cz44.
Module C46 := Id C45. Module Cz46 := Id Cz45.
Module C47 := Id C46. Module Cz47 := Id Cz46.
Module C48 := Id C47. Module Cz48 := Id Cz47.
Module C49 := Id C48. Module Cz49 := Id Cz48.
Module C50 := Id C49. Module Cz50 := Id Cz49.
Module C51 := Id C50. Module Cz51 := Id Cz50.
Module C52 := Id C51. Module Cz52 := Id Cz51.
Module C53 := Id C52. Module Cz53 := Id Cz52.
Module C54 := Id C53. Module Cz54 := Id Cz53.
Module C55 := Id C54. Module Cz55 := Id Cz54.
Module C56 := Id C55. Module Cz56 := Id Cz55.
Module C57 := Id C56. Module Cz57 := Id Cz56.
Module C58 := Id C57. Module Cz58 := Id Cz57.
Module C59 := Id C58. Module Cz59 := Id Cz58.
Module C60 := Id C59. Module Cz60 := Id Cz59.
Module C61 := Id C60. Module Cz61 := Id Cz60.
Module C62 := Id C61. Module Cz62 := Id Cz61.
Module C63 := Id C62. Module Cz63 := Id Cz62.
Module C64 := Id C63. Module Cz64 := Id Cz63.
Module C65 := Id C64. Module Cz65 := Id Cz64.
Module C66 := Id C65. Module Cz66 := Id Cz65.
Module Na : U := C66.
Module Naz : Ua := Cz66.
Definition s := Na.Sub.c.
Definition sz := Naz.Sub.c.
