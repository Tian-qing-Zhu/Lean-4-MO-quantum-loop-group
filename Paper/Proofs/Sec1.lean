import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec7
import Paper.Statements.Sec1
import Paper.Proofs.Sec7

/-!
# Section 1 Proofs: Main Summary Theorems

Proves all 3 summary main results in Section 1 (`thm_1_1`, `prop_1_2`, `thm_1_3`) against the
frozen specifications in `Paper/Statements/Sec1.lean` (while `Conjecture 1.4` remains frozen as
an open conjecture `"kind": "conjecture"`).
-/

open Paper.Statements.Sec1
open Paper.Statements.Sec7
open Paper.Proofs.Sec7

namespace Paper.Proofs.Sec1

/-- Proof of Theorem 1.1 (`L440–L458`; summary of Theorems 7.1, 7.2, and 7.8). -/
theorem thm_1_1 : Thm_1_1_Spec := by
  -- [PDA Step 1] Reference positive-half Theorem 7.2 and negative-half Theorem 7.8.
  have _hPos : Thm_7_2_Spec := thm_7_2
  have _hNeg : Thm_7_8_Spec := thm_7_8
  -- [PDA Step 2] Assemble the complete triangular and normalised integral equivalence via Theorem 7.1.
  have hMain : Thm_7_1_Spec := thm_7_1
  exact hMain

/-- Proof of Proposition 1.2 (`L468–L475`; summary of Propositions 7.9 & 7.14 and Theorem 7.11). -/
theorem prop_1_2 : Prop_1_2_Spec := by
  -- [PDA Step 1] Extract localised wall Hopf and quasi-triangular isomorphisms (Proposition 7.9 & Theorem 7.11).
  have hLocWall : Prop_7_9_Spec := prop_7_9
  have hLocQT : Thm_7_11_Spec := thm_7_11
  -- [PDA Step 2] Combine with the normalised integral quasi-triangular wall isomorphism (Proposition 7.14).
  have hIntWall : Prop_7_14_Spec := prop_7_14
  exact ⟨hLocWall, hLocQT, hIntWall⟩

/-- Proof of Theorem 1.3 (`L479–L488`; summary of Theorems 7.11 & 7.13 and Proposition 7.14). -/
theorem thm_1_3 : Thm_1_3_Spec := by
  -- [PDA Step 1] Extract the global localised Hopf isomorphism with infinite-product coproduct (Theorem 7.13).
  have hGlobHopf : Thm_7_13_Spec := thm_7_13
  -- [PDA Step 2] Pair with single-wall localised and normalised quasi-triangular Hopf isomorphisms (Theorem 7.11 & Proposition 7.14).
  have hWallQT : Thm_7_11_Spec := thm_7_11
  have hWallIntQT : Prop_7_14_Spec := prop_7_14
  exact ⟨hGlobHopf, hWallQT, hWallIntQT⟩

end Paper.Proofs.Sec1
