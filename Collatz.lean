import Collatz.Engine

/-! Collatz as an exploded engine — scaffold only.

The conjecture is decomposed into its engine components in `Collatz/Engine.lean`
(definitions + statement pins). No component is proved here yet: the proofs
live on the PP-0008 research branch (Svyable/postprint, PR #12) and port here
as PRs as their Lean certification lands, each labeled with its source commit
and certification trace. See ENGINE.md for the map and the porting queue. -/

/-- Scaffold marker: the first real content lands with the first certified port. -/
def Collatz.scaffold : Unit := ()
