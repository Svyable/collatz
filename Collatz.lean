import Collatz.Engine
import Collatz.Certified
import Collatz.PrincipiaAdjacent
import Collatz.PrincipiaGateFree

/-! Collatz as an exploded engine — scaffold only.

The conjecture is decomposed into its engine components in `Collatz/Engine.lean`.
`Collatz/Certified.lean` contains unconditional algebraic partial identities.
They do not close the open even-exit bridge or prove universal convergence.
See ENGINE.md for the proof boundary and remaining obligations. -/

/-- Scaffold marker: the first real content lands with the first certified port. -/
def Collatz.scaffold : Unit := ()
