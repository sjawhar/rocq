Set Printing Fully Qualified.
Set Default Timeout 60.
Axiom ax : nat.
Module Type GT. Definition h : nat := (fun _ : nat => 0) ax. End GT.
Module G : GT. Definition h : nat := 0. End G.
Module Type TS. Include GT. Parameter q : nat. End TS.
Module Ms : TS. Include G. Definition q : nat := h. End Ms.
Definition s := Ms.q.
Print Assumptions s.
