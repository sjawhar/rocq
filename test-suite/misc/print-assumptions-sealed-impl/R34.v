Set Printing Fully Qualified.
Set Default Timeout 60.
Axiom e : False.
Module M. Definition g : nat := match e return nat with end. End M.
Module N := M.
Definition s := M.g + N.g.
Print Assumptions s.
