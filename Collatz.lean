import Collatz.Engine
import Collatz.Certified
import Collatz.PrincipiaAdjacent
import Collatz.Scaleup.InverseBridge
import Collatz.Scaleup.P1

/-! Collatz as an exploded engine — certified partial identities, full conjecture open.

The conjecture is decomposed into its engine components in `Collatz/Engine.lean`.
`Collatz/Certified.lean` contains unconditional algebraic partial identities.
`Collatz/Scaleup/P1.lean` certifies conditional even-exit M2 and R2 with
exact adapters to `collatzStep`. `Collatz/Scaleup/InverseBridge.lean`
certifies the inverse bridge contraction (postprint `dd15214`): under the
least-failure hypothesis `B(z) ↔ C(z)` for `z = 27k-1`, with the full `C(z)`
case analysis and the surviving odd `r ≥ 4`, `g ≥ 2` case pinned open.
These do not prove uniform F termination.
The neighboring `PrincipiaAdjacent` contribution remains independent; no
unverified logical reduction is imported as a Collatz proof.
See ENGINE.md for the proof boundary and remaining obligations. -/

/-- Scaffold marker: the first real content lands with the first certified port. -/
def Collatz.scaffold : Unit := ()
