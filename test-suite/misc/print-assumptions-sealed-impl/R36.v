Set Printing Fully Qualified.
Set Default Timeout 60.
Module Type S. Parameter x : nat. End S.
Module A5. Module Sub. Definition x := 0. End Sub. End A5.
Module Type SA043. Definition x : nat := 0. End SA043.
Module Type SIG2m43. Declare Module A : SA043. End SIG2m43.
Module G243 (X : S) : SIG2m43.
  Module A. Axiom ax : nat. Definition x := (fun _ : nat => 0) ax. End A.
End G243.
Module RG51 := G243 A5.Sub.
Module Id (X : S) := X.
Module C51 : S := Id RG51.A.
Definition q := C51.x.
Print Assumptions q.
