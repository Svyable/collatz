import Collatz.Engine
import Collatz.DefectBridge
import Collatz.InverseContractionTower
import Collatz.DirectedPriceWallet
import Collatz.ParentGateAtlas
import Collatz.PaidConnectivity
import Collatz.FrontierExcursion
import Collatz.PaidCutResidual
import Collatz.RankedElimination
import Collatz.BasinGateQuotient
import Collatz.PrincipiaShadow
import Collatz.PrincipiaSparseShadow
import Collatz.Certified
import Collatz.PrincipiaAdjacent
import Collatz.InverseGateEngine
import Collatz.PrincipiaGateFree
import Collatz.DefectRigidity
import Collatz.Scaleup.P1
import Collatz.Flux
import Collatz.DeepSeam
import Collatz.GateBirth

/-! Collatz as an exploded engine — certified partial identities, full conjecture open.

The conjecture is decomposed into its engine components in `Collatz/Engine.lean`.
`Collatz/Certified.lean` contains unconditional algebraic partial identities.
`Collatz/Scaleup/P1.lean` certifies conditional even-exit M2 and R2 with
exact adapters to `collatzStep`. These do not prove uniform F termination.
The Principia modules certify partial affine identities only. They do not
import a universal Collatz proof or certify the upstream sparse reduction.
See ENGINE.md for the proof boundary and remaining obligations. -/

/-- Scaffold marker: the first real content lands with the first certified port. -/
def Collatz.scaffold : Unit := ()

#print axioms Collatz.GateBirth.profile_inverse_left
#print axioms Collatz.GateBirth.profile_inverse_right
#print axioms Collatz.GateBirth.profile_inverse_at_iff
#print axioms Collatz.GateBirth.profile_inverse_meet_iff
#print axioms Collatz.GateBirth.profile_inverse_birth_iff
#print axioms Collatz.GateBirth.profile_inverse_rank_gap
#print axioms Collatz.GateBirth.compose_max
#print axioms Collatz.GateBirth.component_eq_iff
#print axioms Collatz.GateBirth.birth_exists
#print axioms Collatz.GateBirth.birth_le_iff
#print axioms Collatz.GateBirth.critical_iff_unpaid
#print axioms Collatz.GateBirth.critical_iff_split
#print axioms Collatz.GateBirth.eliminate_rank
#print axioms Collatz.GateBirth.zero_iff_meet
#print axioms Collatz.GateBirth.all_descend_iff_meet
