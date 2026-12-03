Set Printing Fully Qualified.
Set Default Timeout 60.
Axiom e : False.
Module Type TS. Definition g : nat := match e return nat with end. Parameter q : nat. End TS.
Module Ms : TS. Definition g : nat := match e return nat with end. Definition q : nat := g. End Ms.
Definition s := Ms.g + Ms.q.
Print Assumptions s.
