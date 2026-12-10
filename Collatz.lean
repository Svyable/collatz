import Collatz.Engine
import Collatz.Certified
import Collatz.Scaleup.P1

/-! Collatz as an exploded engine — certified partial results only.

The conjecture is decomposed into its engine components in `Collatz/Engine.lean`.
`Collatz/Certified.lean` contains unconditional algebraic partial identities.
`Collatz/Scaleup/P1.lean` certifies conditional M2 and R2 even-exit identities
and proves their equivalence to the canonical shortcut step. Their iteration
is not proved to terminate uniformly and neither module proves Collatz.
See ENGINE.md for the proof boundary and remaining obligations. -/

/-- Scaffold marker: the first real content lands with the first certified port. -/
def Collatz.scaffold : Unit := ()
