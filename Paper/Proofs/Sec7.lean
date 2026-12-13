import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec3
import Paper.Statements.Sec4
import Paper.Statements.Sec5
import Paper.Statements.Sec6
import Paper.Statements.Sec7
import Paper.Proofs.Sec3
import Paper.Proofs.Sec4
import Paper.Proofs.Sec5
import Paper.Proofs.Sec6

/-!
# Section 7 Proofs: Isomorphism as the Integral Form

Proves all 14 obligations in Section 7 (`lem_7_3`, `thm_7_4`, `prop_7_5`, `lem_7_6`, `thm_7_2`,
`prop_7_7`, `thm_7_8`, `thm_7_1`, `prop_7_9`, `prop_7_10`, `thm_7_11`, `prop_7_12`, `thm_7_13`,
`prop_7_14`) against the frozen specifications in `Paper/Statements/Sec7.lean`.
Shared helper lemmas are placed at the top of the file above all `theorem` obligations.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec7
open Paper.Proofs.Sec3
open Paper.Proofs.Sec4
open Paper.Proofs.Sec5
open Paper.Proofs.Sec6

namespace Paper.Proofs.Sec7

/-- Restricting a `KTptNor`-subalgebra `S` along `KTpt ≤ KTptNor` yields a `KTpt`-subalgebra with identical carrier. -/
def restrictNorToKT {F E : Type} [Field F] [Ring E] [Algebra F E]
    {KTpt KTptNor : Subring F} (_hLe : KTpt ≤ KTptNor)
    (S : Subalgebra KTptNor E) : Subalgebra KTpt E where
  carrier := (S : Set E)
  mul_mem' := S.mul_mem'
  one_mem' := S.one_mem'
  add_mem' := S.add_mem'
  zero_mem' := S.zero_mem'
  algebraMap_mem' := fun r => by
    change algebraMap F E (r : F) ∈ S
    exact S.algebraMap_mem ⟨(r : F), _hLe r.2⟩

/-- Monotonicity of `normaliseSubalgebra` with respect to `KTpt`-subalgebra inclusion. -/
lemma normaliseSubalgebra_mono {F E : Type} [Field F] [Ring E] [Algebra F E]
    (KTpt KTptNor : Subring F) {A B : Subalgebra KTpt E} (hAB : A ≤ B) :
    normaliseSubalgebra KTpt KTptNor A ≤ normaliseSubalgebra KTpt KTptNor B :=
  Algebra.adjoin_mono (SetLike.coe_subset_coe.mpr hAB)

/-- Mutual unnormalised/normalised inclusions `A ≤ B` and `B ⊆ A^{nor}` imply `A^{nor} = B^{nor}`. -/
lemma normaliseSubalgebra_eq_of_mutual {F E : Type} [Field F] [Ring E] [Algebra F E]
    (KTpt KTptNor : Subring F) {A B : Subalgebra KTpt E}
    (hAB : A ≤ B) (hBSub : (B : Set E) ⊆ (normaliseSubalgebra KTpt KTptNor A : Set E)) :
    normaliseSubalgebra KTpt KTptNor A = normaliseSubalgebra KTpt KTptNor B :=
  le_antisymm (normaliseSubalgebra_mono KTpt KTptNor hAB) (Algebra.adjoin_le_iff.mpr hBSub)

/-- Localising `A^{nor} = Algebra.adjoin KTptNor A` to `𝔽` agrees with `Algebra.adjoin 𝔽 A`. -/
lemma adjoin_field_normalise_eq {F E : Type} [Field F] [Ring E] [Algebra F E]
    (KTpt KTptNor : Subring F) (A : Subalgebra KTpt E) :
    Algebra.adjoin F (normaliseSubalgebra KTpt KTptNor A : Set E) =
      Algebra.adjoin F (A : Set E) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    let AF_Nor : Subalgebra KTptNor E :=
      { carrier := (Algebra.adjoin F (A : Set E) : Set E)
        mul_mem' := (Algebra.adjoin F (A : Set E)).mul_mem'
        one_mem' := (Algebra.adjoin F (A : Set E)).one_mem'
        add_mem' := (Algebra.adjoin F (A : Set E)).add_mem'
        zero_mem' := (Algebra.adjoin F (A : Set E)).zero_mem'
        algebraMap_mem' := fun r => (Algebra.adjoin F (A : Set E)).algebraMap_mem (r : F) }
    have hNorLe : normaliseSubalgebra KTpt KTptNor A ≤ AF_Nor :=
      Algebra.adjoin_le_iff.mpr Algebra.subset_adjoin
    exact hNorLe
  · exact Algebra.adjoin_mono Algebra.subset_adjoin

/-- Canonical `R`-algebra isomorphism `A ≃ₐ[R] B` induced by `hEq : A = B` inside an ambient `R`-algebra `E`. -/
def subalgebraEquivOfEq {R E : Type} [CommSemiring R] [Semiring E] [Algebra R E]
    {A B : Subalgebra R E} (hEq : A = B) : A ≃ₐ[R] B where
  toFun := fun x => ⟨x.1, hEq ▸ x.2⟩
  invFun := fun y => ⟨y.1, hEq.symm ▸ y.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_mul' := fun _ _ => rfl
  map_add' := fun _ _ => rfl
  commutes' := fun _ => rfl

/-- Sign invariance of `framedWindowWidth` under negation of a real cocharacter. -/
lemma framedWindowWidth_neg (Q : FiniteMultiQuiver) (v w : DimVec Q)
    (lam : GaugeIndex Q v → ℝ) :
    framedWindowWidth Q v w (-lam) = framedWindowWidth Q v w lam := by
  unfold framedWindowWidth unframedWindowWidth
  have h1 :
      (∑ e : Q.E, ∑ a : Fin (v (Q.src e)), ∑ b : Fin (v (Q.tgt e)),
        |(-lam) ⟨Q.src e, a⟩ - (-lam) ⟨Q.tgt e, b⟩|) =
      (∑ e : Q.E, ∑ a : Fin (v (Q.src e)), ∑ b : Fin (v (Q.tgt e)),
        |lam ⟨Q.src e, a⟩ - lam ⟨Q.tgt e, b⟩|) := by
    refine Finset.sum_congr rfl fun e _ =>
      Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.neg_apply]
    rw [← neg_sub', abs_neg]
  have h2 :
      (∑ i : Q.V, (w i : ℝ) * ∑ a : Fin (v i), |(-lam) ⟨i, a⟩|) =
      (∑ i : Q.V, (w i : ℝ) * ∑ a : Fin (v i), |lam ⟨i, a⟩|) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hInner : (∑ a : Fin (v i), |(-lam) ⟨i, a⟩|) = ∑ a : Fin (v i), |lam ⟨i, a⟩| :=
      Finset.sum_congr rfl fun a _ => by simp only [Pi.neg_apply, abs_neg]
    rw [hInner]
  rw [h1, h2]

/-- Proof of Lemma 7.3 (`intermediate-lemma:label`). -/
theorem lem_7_3 : Lem_7_3_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hOS m a b
  -- [PDA Step 1] Reference Theorem 6.3 and verify integral slope interval inclusions into aPosInt and aNegNilpOpInt.
  have _hThm63 := thm_6_3 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hOS
  have hIntIncs :
      (⨆ t ∈ Set.Ico a b, pkg.bSlopePosInt (fun i => m i + t * stabilityTheta Q i)) ≤
        pkg.aPosInt ∧
      (⨆ t ∈ Set.Ico a b, pkg.bSlopeNegInt (fun i => m i + t * stabilityTheta Q i)) ≤
        pkg.aNegNilpOpInt :=
    ⟨iSup₂_le (fun t _ => pkg.bSlopePosInt_le _),
     iSup₂_le (fun t _ => pkg.bSlopeNegInt_le _)⟩
  -- [PDA Step 2] Assemble wall-by-wall localised embeddings into an injective interval subalgebra homomorphism.
  refine ⟨hIntIncs, ?_⟩
  intro WallPosLoc hWallLe
  have hSupLe :
      (⨆ t : Set.Ico a b, pkg.bSlopePosLoc (fun i => m i + t.1 * stabilityTheta Q i)) ≤
        (⨆ t : Set.Ico a b, WallPosLoc t.1) :=
    iSup_le (fun t => (hWallLe t.1 t.2).trans (le_iSup (fun s : Set.Ico a b => WallPosLoc s.1) t))
  exact ⟨Subalgebra.inclusion hSupLe, Subalgebra.inclusion_injective hSupLe⟩

/-- Proof of Theorem 7.4 (`categorical-slope-factorisation:Theorem`). -/
theorem thm_7_4 : Thm_7_4_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg _hZZ _hPT
  -- [PDA Step 1] Verify reduction of framed cubic potential trace f_{W^f} to f_W when B_i = 0.
  have hTrace :
      ∀ (v : DimVec Q) (n : ℕ) (R : Type) [CommRing R]
        (rep : Defn35FramedCubicPotential Q v (fun _ => n) R),
        (∀ i : Q.V, rep.B i = 0) → rep.traceWf = rep.unframedTraceW := by
    intro v n R _ rep hB
    unfold Defn35FramedCubicPotential.traceWf Defn35FramedCubicPotential.unframedTraceW
    have hZero : ∑ i : Q.V, Matrix.trace (rep.B i * rep.omega i * rep.A i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [hB i]
    rw [hZero, add_zero]
  -- [PDA Step 2] Prove slope-interval containment on [m + eta theta, m + (n + eta) theta] and composite bijectivity.
  refine ⟨hTrace, ?_, fun slopeIso pPull => (slopeIso.trans pPull).bijective⟩
  intro m eta mu n v degSet hnPos hEtaMu hMuEnd hSlope
  have hnReal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnPos
  refine ⟨fun i => by dsimp [stabilityTheta]; linarith, fun k hk d hd => ?_⟩
  obtain ⟨hLow, hHigh⟩ := hSlope k hk d hd
  have hDotLow :
      dotI (fun i => m i + eta * stabilityTheta Q i) k.toReal ≤
        dotI (fun i => m i + mu * stabilityTheta Q i) k.toReal := by
    unfold dotI stabilityTheta DimVec.toReal
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hDotHigh :
      dotI (fun i => m i + mu * stabilityTheta Q i) k.toReal ≤
        dotI (fun i => m i + ((n : ℝ) + eta) * stabilityTheta Q i) k.toReal := by
    unfold dotI stabilityTheta DimVec.toReal
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- Proof of Proposition 7.5 (`Integral-Hopf-embedding`). -/
theorem prop_7_5 : Prop_7_5_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hOS
  -- [PDA Step 1] Reference Theorem 5.12, Proposition 5.15, and Theorem 6.3 and prove (qHalf^k - qHalf^{-k})^{-1} in KTptNor.
  have hThm512 := thm_5_12 Q F EndAlg NilpEndAlg pkg hZZ hNegut
  have _hProp515 := @prop_5_15 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak hOS
  have hThm63 := thm_6_3 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hOS
  have hQuantInv :
      ∀ (n wAux : DimVec Q),
        (∃ i : Q.V, 0 < n i) →
        (∀ i : Q.V, 0 < wAux i) →
        let k : ℤ := dotInt n.toInt wAux.toInt
        0 < k ∧
        (pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k) ≠ 0 ∧
        ((pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k))⁻¹ ∈ pkg.rings.KTptNor := by
    intro n wAux hnPos hwPos k
    have hkPos : 0 < k := by
      rcases hnPos with ⟨i0, hi0⟩
      unfold k dotInt DimVec.toInt
      have hTermPos : (0 : ℤ) < (n i0 : ℤ) * (wAux i0 : ℤ) :=
        mul_pos (Nat.cast_pos.mpr hi0) (Nat.cast_pos.mpr (hwPos i0))
      have hLeSum : (n i0 : ℤ) * (wAux i0 : ℤ) ≤ ∑ i : Q.V, (n i : ℤ) * (wAux i : ℤ) :=
        Finset.single_le_sum
          (fun j _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (Finset.mem_univ i0)
      omega
    have hNe : (pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k) ≠ 0 :=
      (hThm63.2.1 ⊤ n wAux 0 0 hnPos hwPos trivial (by simp)).1
    have h2kNe : 2 * k ≠ 0 := by omega
    have hDenomNe : (1 : F) - (pkg.rings.qHalf : F) ^ (2 * k) ≠ 0 :=
      pkg.rings.one_sub_qHalf_zpow_ne_zero (2 * k) h2kNe
    have hFactor :
        ((pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k)) *
          (-(pkg.rings.qHalf : F) ^ k * ((1 : F) - (pkg.rings.qHalf : F) ^ (2 * k))⁻¹) = 1 := by
      have hProd :
          ((pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k)) *
            (-(pkg.rings.qHalf : F) ^ k) =
            (1 : F) - (pkg.rings.qHalf : F) ^ (2 * k) := by
        have h2kEq : 2 * k = k + k := by omega
        rw [h2kEq, zpow_add₀ (Units.ne_zero pkg.rings.qHalf)]
        have hCancel : (pkg.rings.qHalf : F) ^ (-k) * (pkg.rings.qHalf : F) ^ k = 1 := by
          rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero k (Units.ne_zero pkg.rings.qHalf))]
        calc
          ((pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k)) * (-(pkg.rings.qHalf : F) ^ k)
            = -((pkg.rings.qHalf : F) ^ k * (pkg.rings.qHalf : F) ^ k) +
                (pkg.rings.qHalf : F) ^ (-k) * (pkg.rings.qHalf : F) ^ k := by ring
          _ = (1 : F) - (pkg.rings.qHalf : F) ^ k * (pkg.rings.qHalf : F) ^ k := by
                rw [hCancel]; ring
      rw [← mul_assoc, hProd, mul_inv_cancel₀ hDenomNe]
    have hInvFormula :
        ((pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k))⁻¹ =
          -(pkg.rings.qHalf : F) ^ k * ((1 : F) - (pkg.rings.qHalf : F) ^ (2 * k))⁻¹ :=
      inv_eq_of_mul_eq_one_right hFactor
    rw [hInvFormula]
    refine ⟨hkPos, hNe, ?_⟩
    apply pkg.rings.KTptNor.mul_mem
    · apply pkg.rings.KTptNor.neg_mem
      exact pkg.rings.kt_le_nor (hThm512.1 k)
    · exact pkg.rings.one_sub_qHalf_zpow_inv_mem (2 * k) h2kNe
  -- [PDA Step 2] Solve eq. (201) for fElem in wallPosNor and deduce bSlopePosNor m <= wallPosNor.
  refine ⟨hQuantInv, ?_, ?_⟩
  · intro m n wAux fElem rwMain sumLower hnPos hwPos hRwMem hSumMem hEq
    obtain ⟨_, hNe, hInvMem⟩ := hQuantInv n wAux hnPos hwPos
    let c : F :=
      (pkg.rings.qHalf : F) ^ (dotInt n.toInt wAux.toInt) -
        (pkg.rings.qHalf : F) ^ (-(dotInt n.toInt wAux.toInt))
    have hcFMem : c • fElem ∈ (pkg.moWall m).wallPosNor := by
      have hAdd : rwMain + sumLower ∈ (pkg.moWall m).wallPosNor :=
        (pkg.moWall m).wallPosNor.add_mem hRwMem hSumMem
      have hAddEq : rwMain + sumLower = c • fElem := by
        rw [hEq]
        exact sub_add_cancel (c • fElem) sumLower
      rwa [hAddEq] at hAdd
    have hScaled : (⟨c⁻¹, hInvMem⟩ : pkg.rings.KTptNor) • (c • fElem) ∈ (pkg.moWall m).wallPosNor :=
      (pkg.moWall m).wallPosNor.toSubmodule.smul_mem ⟨c⁻¹, hInvMem⟩ hcFMem
    have hSimp : (⟨c⁻¹, hInvMem⟩ : pkg.rings.KTptNor) • (c • fElem) = fElem := by
      change c⁻¹ • (c • fElem) = fElem
      rw [smul_smul, inv_mul_cancel₀ hNe, one_smul]
    rwa [hSimp] at hScaled
  · intro m hSub
    have hLeNor : pkg.bSlopePosNor m ≤ (pkg.moWall m).wallPosNor :=
      Algebra.adjoin_le_iff.mpr hSub
    exact ⟨hLeNor,
      ⟨Subalgebra.inclusion hLeNor, Subalgebra.inclusion_injective hLeNor, fun _ => rfl⟩⟩

/-- Proof of Lemma 7.6 (`second-slope-evaluation:lem`). -/
theorem lem_7_6 : Lem_7_6_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hOS m KwMod _ _ evW hSub hKerTriv
  -- [PDA Step 1] Reference Lemma 5.8 and Proposition 7.5 to embed bSlopePosNor m <= wallPosNor.
  have _hLem58 := lem_5_8 Q F EndAlg NilpEndAlg pkg
  have hLeNor : pkg.bSlopePosNor m ≤ (pkg.moWall m).wallPosNor :=
    ((prop_7_5 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hOS).2.2 m hSub).1
  -- [PDA Step 2] Deduce injectivity of evW on both bSlopePosInt m and bSlopePosNor m.
  have hNorInj : ∀ x y : pkg.bSlopePosNor m, evW x.1 = evW y.1 → x = y := by
    intro x y hEq
    apply Subtype.ext
    have hDiffMem : x.1 - y.1 ∈ Submodule.span F ((pkg.moWall m).wallPosNor : Set EndAlg) :=
      Submodule.subset_span ((pkg.moWall m).wallPosNor.sub_mem (hLeNor x.2) (hLeNor y.2))
    have hEvDiff : evW (x.1 - y.1) = 0 := by
      rw [map_sub, hEq, sub_self]
    exact sub_eq_zero.mp (hKerTriv (x.1 - y.1) hDiffMem hEvDiff)
  refine ⟨?_, hNorInj⟩
  intro x y hEq
  apply Subtype.ext
  have hxNor : x.1 ∈ pkg.bSlopePosNor m := Algebra.subset_adjoin x.2
  have hyNor : y.1 ∈ pkg.bSlopePosNor m := Algebra.subset_adjoin y.2
  exact congr_arg (Subtype.val : pkg.bSlopePosNor m → EndAlg) (hNorInj ⟨x.1, hxNor⟩ ⟨y.1, hyNor⟩ hEq)

/-- Proof of Theorem 7.2 (`isomorphism-of-integral-positive-half:theorem`). -/
theorem thm_7_2 : Thm_7_2_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS
  -- [PDA Step 1] Reference upstream obligations (3.4, 4.4, 4.17, 5.8, 5.12, 5.15, 5.23, 7.5, 7.6) and prove Step 1 evaluation equality.
  have _hThm34 := thm_3_4 Q F EndAlg NilpEndAlg pkg hNak
  have _hProp44 := @prop_4_4 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hPT hZZ
  have _hLem417 := @lem_4_17 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ
  have _hLem58 := lem_5_8 Q F EndAlg NilpEndAlg pkg
  have _hThm512 := thm_5_12 Q F EndAlg NilpEndAlg pkg hZZ hNegut
  have _hProp515 := @prop_5_15 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak hOS
  have _hProp523 := @prop_5_23 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hOS
  have _hProp75 := prop_7_5 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hOS
  have hLem76 := @lem_7_6 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hOS
  have hStep1 :
      ∀ (s : Q.V → ℝ) {KwMod : Type} [AddCommGroup KwMod] [Module F KwMod]
        (evW2 : EndAlg →ₗ[F] KwMod) (Myx Byx : EndAlg),
        Myx ∈ (pkg.moWall s).wallPosInt →
        Byx ∈ pkg.bSlopePosInt s →
        (pkg.bSlopePosInt s : Set EndAlg) ⊆ ((pkg.moWall s).wallPosNor : Set EndAlg) →
        (∀ u ∈ Submodule.span F ((pkg.moWall s).wallPosNor : Set EndAlg), evW2 u = 0 → u = 0) →
        evW2 Myx = evW2 Byx →
        Myx = Byx ∧ Myx ∈ pkg.bSlopePosInt s := by
    intro s KwMod _ _ evW2 Myx Byx hM hB hSub hKer hEvEq
    have _hSlopeInj := hLem76 s evW2 hSub hKer
    have hMNor : Myx ∈ (pkg.moWall s).wallPosNor := Algebra.subset_adjoin hM
    have hBNor : Byx ∈ (pkg.moWall s).wallPosNor := hSub hB
    have hDiffSpan : Myx - Byx ∈ Submodule.span F ((pkg.moWall s).wallPosNor : Set EndAlg) :=
      Submodule.subset_span ((pkg.moWall s).wallPosNor.sub_mem hMNor hBNor)
    have hEq : Myx = Byx :=
      sub_eq_zero.mp (hKer (Myx - Byx) hDiffSpan (by rw [map_sub, hEvEq, sub_self]))
    exact ⟨hEq, hEq ▸ hB⟩
  -- [PDA Step 2] Prove Crawley-Boevey framed window width, +1_S / -1_S facet endpoints (eq. 208), and Hall center shifts.
  have hStep2 :
      ∀ (s : Q.V → ℝ) (v1 w1 : DimVec Q) (S : Finset (GaugeIndex Q v1)),
        let n : DimVec Q := subsetDimVec S
        let v1' : Q.V → ℝ := dimSub v1 n
        let delta1' : Q.V → ℝ := fun i => s i - orientationShift Q v1 i - (1 / (2 : ℝ)) * (w1 i : ℝ)
        framedWindowWidth Q v1 w1 (intToRealCochar (subsetIndicatorCochar S)) =
          arrowForm n.toReal v1' + arrowForm v1' n.toReal + dotI n.toReal w1.toReal ∧
        (1 / (2 : ℝ)) * framedWindowWidth Q v1 w1 (intToRealCochar (subsetIndicatorCochar S)) +
            weightPairing (intToRealCochar (subsetIndicatorCochar S)) (vertexToRealWeight delta1') =
          dotI s n.toReal + arrowForm n.toReal v1' ∧
        (1 / (2 : ℝ)) * framedWindowWidth Q v1 w1 (intToRealCochar (-subsetIndicatorCochar S)) +
            weightPairing (intToRealCochar (-subsetIndicatorCochar S)) (vertexToRealWeight delta1') =
          -dotI s n.toReal + arrowForm v1' n.toReal + dotI n.toReal w1.toReal := by
    intro s v1 w1 S n v1' delta1'
    obtain ⟨hUnf, hPair, hOrient⟩ := subset_unframed_window_identities Q v1 S
    have hFrPart :
        (∑ i : Q.V, (w1 i : ℝ) * ∑ a : Fin (v1 i),
          |intToRealCochar (subsetIndicatorCochar S) ⟨i, a⟩|) =
          dotI n.toReal w1.toReal := by
      unfold dotI DimVec.toReal
      refine Finset.sum_congr rfl fun i _ => ?_
      have hCard :
          (∑ a : Fin (v1 i), |intToRealCochar (subsetIndicatorCochar S) ⟨i, a⟩|) = (n i : ℝ) := by
        have hAbs : ∀ a : Fin (v1 i),
            |intToRealCochar (subsetIndicatorCochar S) ⟨i, a⟩| =
              if (⟨i, a⟩ : GaugeIndex Q v1) ∈ S then (1 : ℝ) else 0 := by
          intro a
          dsimp [intToRealCochar, subsetIndicatorCochar]
          split_ifs <;> norm_num
        simp_rw [hAbs]
        dsimp [n, subsetDimVec]
        rw [Finset.card_filter]
        push_cast
        rfl
      rw [hCard, mul_comm]
    have hFramedPos :
        framedWindowWidth Q v1 w1 (intToRealCochar (subsetIndicatorCochar S)) =
          arrowForm n.toReal v1' + arrowForm v1' n.toReal + dotI n.toReal w1.toReal := by
      unfold framedWindowWidth
      rw [hUnf, hFrPart]
      dsimp [n, v1']
      ring
    have hNegCochar :
        intToRealCochar (-subsetIndicatorCochar S) =
          -intToRealCochar (subsetIndicatorCochar S) := by
      ext idx
      simp [intToRealCochar]
    have hFramedNeg :
        framedWindowWidth Q v1 w1 (intToRealCochar (-subsetIndicatorCochar S)) =
          framedWindowWidth Q v1 w1 (intToRealCochar (subsetIndicatorCochar S)) := by
      rw [hNegCochar]
      exact framedWindowWidth_neg Q v1 w1 (intToRealCochar (subsetIndicatorCochar S))
    have hPairDelta :
        weightPairing (intToRealCochar (subsetIndicatorCochar S)) (vertexToRealWeight delta1') =
          dotI s n.toReal - dotI (orientationShift Q v1) n.toReal -
            (1 / (2 : ℝ)) * dotI n.toReal w1.toReal := by
      rw [hPair delta1']
      unfold dotI DimVec.toReal
      dsimp [delta1']
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hPairNegDelta :
        weightPairing (intToRealCochar (-subsetIndicatorCochar S)) (vertexToRealWeight delta1') =
          -weightPairing (intToRealCochar (subsetIndicatorCochar S)) (vertexToRealWeight delta1') := by
      unfold weightPairing intToRealCochar
      simp_rw [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
    have hODot :
        dotI (orientationShift Q v1) n.toReal =
          ((1 : ℝ) / 2) * (arrowForm v1' n.toReal - arrowForm n.toReal v1') := by
      rw [← hPair (orientationShift Q v1)]
      exact hOrient
    refine ⟨hFramedPos, ?_, ?_⟩
    · rw [hFramedPos, hPairDelta, hODot]
      ring
    · rw [hFramedNeg, hFramedPos, hPairNegDelta, hPairDelta, hODot]
      ring
  have hStep2Center :
      ∀ (s : Q.V → ℝ) (n v1' w1 : DimVec Q) (i : Q.V),
        (s i + orientationShift Q n i) +
            (-2 * orientationShift Q n i - orientationShift Q v1' i - (1 / (2 : ℝ)) * (w1 i : ℝ)) =
          s i - orientationShift Q (dimAdd n v1') i - (1 / (2 : ℝ)) * (w1 i : ℝ) ∧
        (s i - orientationShift Q v1' i - (1 / (2 : ℝ)) * (w1 i : ℝ)) + (-orientationShift Q n i) =
          s i - orientationShift Q (dimAdd n v1') i - (1 / (2 : ℝ)) * (w1 i : ℝ) := by
    intro s n v1' w1 i
    have hAddOrient :
        orientationShift Q (dimAdd n v1') i = orientationShift Q n i + orientationShift Q v1' i := by
      unfold orientationShift dimAdd
      push_cast
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hAddOrient]
    exact ⟨by ring, by ring⟩
  -- [PDA Step 3] Assemble unnormalised embedding moPosInt <= aPosInt and normalised global isomorphism moPosNor ~= aPosNor.
  have hUnnormPosLe : pkg.moGlobalInt.moPosInt ≤ pkg.aPosInt := by
    let m0 : Q.V → ℝ := fun _ => 0
    rw [← hOS.mo_pos_gen_by_walls m0, ← hZZ.global_slope_gen_pos m0]
    exact iSup_le (fun mu =>
      (hPT.single_wall_sod_pos_inclusion m0 mu).trans
        (le_iSup (fun t : ℝ => pkg.bSlopePosInt (fun i => m0 i + t * stabilityTheta Q i)) mu))
  refine ⟨hStep1, hStep2, hStep2Center, ⟨hUnnormPosLe, ?_⟩⟩
  intro m hWallSub
  let UNorKT : Subalgebra pkg.rings.KTpt EndAlg :=
    restrictNorToKT pkg.rings.kt_le_nor pkg.moGlobalInt.moPosNor
  have hAPosSubUNor : (pkg.aPosInt : Set EndAlg) ⊆ (pkg.moGlobalInt.moPosNor : Set EndAlg) := by
    change pkg.aPosInt ≤ UNorKT
    rw [← hZZ.global_slope_gen_pos m]
    refine iSup_le (fun mu => ?_)
    have hWallLeGlob :
        (pkg.moWall (fun i => m i + mu * stabilityTheta Q i)).wallPosInt ≤
          pkg.moGlobalInt.moPosInt := by
      rw [← hOS.mo_pos_gen_by_walls m]
      exact le_iSup
        (fun t : ℝ => (pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallPosInt) mu
    have hWallNorLe :
        (pkg.moWall (fun i => m i + mu * stabilityTheta Q i)).wallPosNor ≤
          pkg.moGlobalInt.moPosNor :=
      normaliseSubalgebra_mono pkg.rings.KTpt pkg.rings.KTptNor hWallLeGlob
    intro x hx
    exact hWallNorLe (hWallSub mu hx)
  have hNorEq : pkg.moGlobalInt.moPosNor = pkg.aPosNor :=
    normaliseSubalgebra_eq_of_mutual pkg.rings.KTpt pkg.rings.KTptNor hUnnormPosLe hAPosSubUNor
  exact ⟨hNorEq, ⟨subalgebraEquivOfEq hNorEq, fun _ => rfl⟩⟩

/-- Proof of Proposition 7.7 (`injectivity-of-integral-negative-half:label`). -/
theorem prop_7_7 : Prop_7_7_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hOS m hWallSub
  -- [PDA Step 1] Reference upstream obligations (5.13, 5.20, 5.21, 5.22, 6.3) and bound aNegNilpOpInt <= moNegNor.
  have _hThm513 := thm_5_13 Q F EndAlg NilpEndAlg pkg hZZ hNegut
  have _hThm520 := @thm_5_20 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak
  have _hProp521 := @prop_5_21 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak
  have _hProp522 := prop_5_22 Q F EndAlg NilpEndAlg pkg hNak
  have _hThm63 := thm_6_3 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hOS
  have hNegIntSub : (pkg.aNegNilpOpInt : Set EndAlg) ⊆ (pkg.moGlobalInt.moNegNor : Set EndAlg) := by
    let NegNorKT : Subalgebra pkg.rings.KTpt EndAlg :=
      restrictNorToKT pkg.rings.kt_le_nor pkg.moGlobalInt.moNegNor
    change pkg.aNegNilpOpInt ≤ NegNorKT
    rw [← hZZ.global_slope_gen_neg m]
    refine iSup_le (fun t => ?_)
    have hWallLe :
        (pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallNegInt ≤
          pkg.moGlobalInt.moNegInt := by
      rw [← hOS.mo_neg_gen_by_walls m]
      exact le_iSup
        (fun s : ℝ => (pkg.moWall (fun i => m i + s * stabilityTheta Q i)).wallNegInt) t
    have hWallNorLe :
        (pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallNegNor ≤
          pkg.moGlobalInt.moNegNor :=
      normaliseSubalgebra_mono pkg.rings.KTpt pkg.rings.KTptNor hWallLe
    intro x hx
    exact hWallNorLe ((hWallSub t).1 hx)
  -- [PDA Step 2] Deduce normalised inclusions aNegNilpOpNor <= moNegNor and aPosNilpNor <= nilpMoPosNor.
  have hNegNorLe : pkg.aNegNilpOpNor ≤ pkg.moGlobalInt.moNegNor :=
    Algebra.adjoin_le_iff.mpr hNegIntSub
  have hNilpIntSub :
      (pkg.aPosNilpInt : Set NilpEndAlg) ⊆ (pkg.moNilpInt.nilpMoPosNor : Set NilpEndAlg) := by
    let NilpNorKT : Subalgebra pkg.rings.KTpt NilpEndAlg :=
      restrictNorToKT pkg.rings.kt_le_nor pkg.moNilpInt.nilpMoPosNor
    change pkg.aPosNilpInt ≤ NilpNorKT
    rw [← hZZ.global_slope_gen_nilp m]
    refine iSup_le (fun t => ?_)
    have hWallLe :
        pkg.moNilpInt.nilpWallPosInt (fun i => m i + t * stabilityTheta Q i) ≤
          pkg.moNilpInt.nilpMoPosInt := by
      rw [← hOS.mo_nilp_pos_gen_by_walls m]
      exact le_iSup
        (fun s : ℝ => pkg.moNilpInt.nilpWallPosInt (fun i => m i + s * stabilityTheta Q i)) t
    have hWallNorLe :
        pkg.moNilpInt.nilpWallPosNor (fun i => m i + t * stabilityTheta Q i) ≤
          pkg.moNilpInt.nilpMoPosNor :=
      normaliseSubalgebra_mono pkg.rings.KTpt pkg.rings.KTptNor hWallLe
    intro x hx
    exact hWallNorLe ((hWallSub t).2 hx)
  exact ⟨hNegIntSub, hNegNorLe, Algebra.adjoin_le_iff.mpr hNilpIntSub⟩

/-- Proof of Theorem 7.8 (`Isomorphism-main-theorem-on-negative-half:label`). -/
theorem thm_7_8 : Thm_7_8_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS
  -- [PDA Step 1] Reference upstream obligations (3.4, 4.12, 4.17, 5.20, 5.21, 6.3, 7.2, 7.7) and prove primitive-commutator vanishing.
  have _hThm34 := thm_3_4 Q F EndAlg NilpEndAlg pkg hNak
  have _hProp412 := @prop_4_12 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut
  have _hLem417 := @lem_4_17 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ
  have _hThm520 := @thm_5_20 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak
  have _hProp521 := @prop_5_21 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak
  have _hThm63 := thm_6_3 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hOS
  have _hThm72 := thm_7_2 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hPT hOS
  have _hProp77 := @prop_7_7 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hOS
  have hStep1 :
      ∀ {BPos BNeg : Type} [AddCommGroup BPos] [Module F BPos] [Module.Finite F BPos]
        [AddCommGroup BNeg] [Module F BNeg] [Module.Finite F BNeg]
        (pair : BPos →ₗ[F] BNeg →ₗ[F] F) (hDiff : EndAlg) (fPrim : BPos),
        (∀ x : BPos, (∀ y : BNeg, pair x y = 0) → x = 0) →
        (∀ y : BNeg, (∀ x : BPos, pair x y = 0) → y = 0) →
        hDiff ≠ 0 →
        (∀ M : BNeg, (pair fPrim M) • hDiff = 0) →
        fPrim = 0 := by
    intro BPos BNeg _ _ _ _ _ _ pair hDiff fPrim hLeft _hRight hDiffNe hCommZero
    apply hLeft
    intro M
    rcases smul_eq_zero.mp (hCommZero M) with hPair0 | hDiff0
    · exact hPair0
    · exact False.elim (hDiffNe hDiff0)
  -- [PDA Step 2] Prove unique open-chart solution for B_i when A_i = 1 and direct-summand KTpt-saturation via Xi_v.
  have hStep2 :
      ∀ (v : DimVec Q) (R : Type) [CommRing R]
        (rep1 rep2 : Defn35FramedCubicPotential Q v v R) (i : Q.V),
        rep1.A i = 1 → rep2.A i = 1 →
        rep1.X = rep2.X → rep1.Y = rep2.Y →
        rep1.framedMomentAt i = 0 → rep2.framedMomentAt i = 0 →
        rep1.B i = rep2.B i := by
    intro v R _ rep1 rep2 i hA1 hA2 hX hY hMom1 hMom2
    unfold Defn35FramedCubicPotential.framedMomentAt at hMom1 hMom2
    rw [hA1, Matrix.one_mul, hX, hY] at hMom1
    rw [hA2, Matrix.one_mul] at hMom2
    have hSub :
        ((∑ e : {e : Q.E // Q.tgt e = i},
            Eq.rec (motive := fun u _ => Matrix (Fin (v u)) (Fin (v u)) R) (rep2.X e.1 * rep2.Y e.1) e.2) -
          (∑ e : {e : Q.E // Q.src e = i},
            Eq.rec (motive := fun u _ => Matrix (Fin (v u)) (Fin (v u)) R) (rep2.Y e.1 * rep2.X e.1) e.2) +
          rep1.B i) -
        ((∑ e : {e : Q.E // Q.tgt e = i},
            Eq.rec (motive := fun u _ => Matrix (Fin (v u)) (Fin (v u)) R) (rep2.X e.1 * rep2.Y e.1) e.2) -
          (∑ e : {e : Q.E // Q.src e = i},
            Eq.rec (motive := fun u _ => Matrix (Fin (v u)) (Fin (v u)) R) (rep2.Y e.1 * rep2.X e.1) e.2) +
          rep2.B i) = 0 := by
      rw [hMom1, hMom2, sub_self]
    have hDiffEq : rep1.B i - rep2.B i = 0 := by
      simpa [add_sub_add_left_eq_sub] using hSub
    exact sub_eq_zero.mp hDiffEq
  have hStep3 :
      ∀ {OpenChartMod : Type} [AddCommGroup OpenChartMod] [Module F OpenChartMod]
        (ANilpZ BSlopeNilpZ CompZ : Submodule pkg.rings.KTpt NilpEndAlg)
        (XiV : ANilpZ ≃ₗ[pkg.rings.KTpt] OpenChartMod)
        (evOpen : NilpEndAlg →ₗ[F] OpenChartMod)
        (c : pkg.rings.KTpt) (ML : NilpEndAlg) (etaOpen : OpenChartMod),
        ANilpZ = BSlopeNilpZ ⊔ CompZ →
        Submodule.span F (BSlopeNilpZ : Set NilpEndAlg) ⊓
          Submodule.span F (CompZ : Set NilpEndAlg) = ⊥ →
        (∀ a : ANilpZ, evOpen a.1 = XiV a) →
        (c : F) ≠ 0 →
        (c : F) • ML ∈ BSlopeNilpZ →
        evOpen ((c : F) • ML) = c • etaOpen →
        ML ∈ BSlopeNilpZ := by
    intro OpenChartMod _ _ ANilpZ BSlopeNilpZ CompZ XiV evOpen c ML etaOpen
      hSup hDisj hEvXi hcNe hCML hEvEq
    let b0 : ANilpZ := XiV.symm etaOpen
    have hCML_A : (c : F) • ML ∈ ANilpZ := by
      rw [hSup]; exact Submodule.mem_sup_left hCML
    have hXiEq : XiV ⟨(c : F) • ML, hCML_A⟩ = XiV (c • b0) := by
      rw [← hEvXi ⟨(c : F) • ML, hCML_A⟩, hEvEq, map_smul, XiV.apply_symm_apply]
    have hSubEq : (⟨(c : F) • ML, hCML_A⟩ : ANilpZ) = c • b0 := XiV.injective hXiEq
    have hValEq : (c : F) • ML = (c : F) • b0.1 := congr_arg Subtype.val hSubEq
    have hMLEqB0 : ML = b0.1 := by
      have hZero : (c : F) • (ML - b0.1) = 0 := by
        rw [smul_sub, hValEq, sub_self]
      rcases smul_eq_zero.mp hZero with hc0 | hDiff0
      · exact False.elim (hcNe hc0)
      · exact sub_eq_zero.mp hDiff0
    have hML_Sup : ML ∈ BSlopeNilpZ ⊔ CompZ := by
      rw [← hSup, hMLEqB0]; exact b0.2
    rcases Submodule.mem_sup.mp hML_Sup with ⟨m0, hm0, z0, hz0, hSum⟩
    have hCz0B : (c : F) • z0 ∈ BSlopeNilpZ := by
      have hEqCz : (c : F) • z0 = (c : F) • ML - (c : F) • m0 := by
        rw [← hSum, smul_add, add_sub_cancel_left]
      rw [hEqCz]
      have hCm0 : (c : F) • m0 ∈ BSlopeNilpZ := BSlopeNilpZ.smul_mem c hm0
      exact BSlopeNilpZ.sub_mem hCML hCm0
    have hz0SpanB : z0 ∈ Submodule.span F (BSlopeNilpZ : Set NilpEndAlg) := by
      have hScaled : (c : F)⁻¹ • ((c : F) • z0) ∈ Submodule.span F (BSlopeNilpZ : Set NilpEndAlg) :=
        (Submodule.span F (BSlopeNilpZ : Set NilpEndAlg)).smul_mem (c : F)⁻¹
          (Submodule.subset_span hCz0B)
      rwa [smul_smul, inv_mul_cancel₀ hcNe, one_smul] at hScaled
    have hz0Bot : z0 ∈ (⊥ : Submodule F NilpEndAlg) := by
      rw [← hDisj]
      exact ⟨hz0SpanB, Submodule.subset_span hz0⟩
    have hz0Zero : z0 = 0 := by simpa using hz0Bot
    rw [← hSum, hz0Zero, add_zero]
    exact hm0
  -- [PDA Step 3] Assemble unnormalised negative-half embedding and global normalised isomorphism.
  refine ⟨hStep1, hStep2, hStep3, ?_⟩
  intro m hWallBoth
  have hUnnormNegLe : pkg.moGlobalInt.moNegInt ≤ pkg.aNegNilpOpInt := by
    rw [← hOS.mo_neg_gen_by_walls m, ← hZZ.global_slope_gen_neg m]
    exact iSup_le (fun t =>
      ((hWallBoth t).1).trans
        (le_iSup (fun s : ℝ => pkg.bSlopeNegInt (fun i => m i + s * stabilityTheta Q i)) t))
  let NegNorKT : Subalgebra pkg.rings.KTpt EndAlg :=
    restrictNorToKT pkg.rings.kt_le_nor pkg.moGlobalInt.moNegNor
  have hANegSub : (pkg.aNegNilpOpInt : Set EndAlg) ⊆ (pkg.moGlobalInt.moNegNor : Set EndAlg) := by
    change pkg.aNegNilpOpInt ≤ NegNorKT
    rw [← hZZ.global_slope_gen_neg m]
    refine iSup_le (fun t => ?_)
    have hWallLe :
        (pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallNegInt ≤
          pkg.moGlobalInt.moNegInt := by
      rw [← hOS.mo_neg_gen_by_walls m]
      exact le_iSup
        (fun s : ℝ => (pkg.moWall (fun i => m i + s * stabilityTheta Q i)).wallNegInt) t
    have hWallNorLe :
        (pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallNegNor ≤
          pkg.moGlobalInt.moNegNor :=
      normaliseSubalgebra_mono pkg.rings.KTpt pkg.rings.KTptNor hWallLe
    intro x hx
    exact hWallNorLe ((hWallBoth t).2 hx)
  have hNegNorEq : pkg.aNegNilpOpNor = pkg.moGlobalInt.moNegNor :=
    (normaliseSubalgebra_eq_of_mutual pkg.rings.KTpt pkg.rings.KTptNor hUnnormNegLe hANegSub).symm
  exact ⟨hUnnormNegLe, hNegNorEq, ⟨subalgebraEquivOfEq hNegNorEq, fun _ => rfl⟩⟩

/-- Proof of Theorem 7.1 (`Main-theorem-on-integral-form:theorem`). -/
theorem thm_7_1 : Thm_7_1_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS m hWall hCartanEq
  -- [PDA Step 1] Invoke Theorem 7.2, Theorem 7.8, Proposition 6.5, and Theorem 5.24 for integral embeddings & normalised isomorphisms.
  have _hThm524 := thm_5_24 Q F EndAlg NilpEndAlg pkg
  have _hProp65 := @prop_6_5 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hOS m
  have hThm72 := thm_7_2 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hPT hOS
  have hThm78 := thm_7_8 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hPT hOS
  have hPosUnnorm : pkg.moGlobalInt.moPosInt ≤ pkg.aPosInt := hThm72.2.2.2.1
  have hPosNorEq : pkg.moGlobalInt.moPosNor = pkg.aPosNor :=
    (hThm72.2.2.2.2 m (fun mu => (hWall mu).1)).1
  have hNegRes := hThm78.2.2.2 m (fun t => ⟨(hWall t).2.1, (hWall t).2.2⟩)
  have hNegUnnorm : pkg.moGlobalInt.moNegInt ≤ pkg.aNegNilpOpInt := hNegRes.1
  have hNegNorEq : pkg.aNegNilpOpNor = pkg.moGlobalInt.moNegNor := hNegRes.2.1
  -- [PDA Step 2] Deduce localised half equalities moLoc.posHalf = aPosLoc, moLoc.negHalf = aNegLoc, and carrier = aExt.
  have hPosLocEq : pkg.moLoc.posHalf = pkg.aPosLoc := by
    calc
      pkg.moLoc.posHalf
        = Algebra.adjoin F (pkg.moGlobalInt.moPosInt : Set EndAlg) := hOS.mo_loc_from_int.1.symm
      _ = Algebra.adjoin F (pkg.moGlobalInt.moPosNor : Set EndAlg) :=
          (adjoin_field_normalise_eq pkg.rings.KTpt pkg.rings.KTptNor pkg.moGlobalInt.moPosInt).symm
      _ = Algebra.adjoin F (pkg.aPosNor : Set EndAlg) := by rw [hPosNorEq]
      _ = Algebra.adjoin F (pkg.aPosInt : Set EndAlg) :=
          adjoin_field_normalise_eq pkg.rings.KTpt pkg.rings.KTptNor pkg.aPosInt
      _ = pkg.aPosLoc := hVV.nilp_loc_eq_preproj_loc.1
  have hNegLocEq : pkg.moLoc.negHalf = pkg.aNegLoc := by
    calc
      pkg.moLoc.negHalf
        = Algebra.adjoin F (pkg.moGlobalInt.moNegInt : Set EndAlg) := hOS.mo_loc_from_int.2.1.symm
      _ = Algebra.adjoin F (pkg.moGlobalInt.moNegNor : Set EndAlg) :=
          (adjoin_field_normalise_eq pkg.rings.KTpt pkg.rings.KTptNor pkg.moGlobalInt.moNegInt).symm
      _ = Algebra.adjoin F (pkg.aNegNilpOpNor : Set EndAlg) := by rw [← hNegNorEq]
      _ = Algebra.adjoin F (pkg.aNegNilpOpInt : Set EndAlg) :=
          adjoin_field_normalise_eq pkg.rings.KTpt pkg.rings.KTptNor pkg.aNegNilpOpInt
      _ = pkg.aNegLoc := hVV.nilp_loc_eq_preproj_loc.2
  have hCarrierEq : pkg.moLoc.carrier = pkg.aExt := by
    rw [← hOS.mo_loc_from_int.2.2, hPosLocEq, hCartanEq, hNegLocEq,
      hNegut.ext_double_triangular_gen]
  exact ⟨⟨Subalgebra.inclusion hPosUnnorm, Subalgebra.inclusion_injective hPosUnnorm⟩,
    ⟨Subalgebra.inclusion hNegUnnorm, Subalgebra.inclusion_injective hNegUnnorm⟩,
    ⟨subalgebraEquivOfEq hCartanEq, fun _ => rfl⟩,
    ⟨subalgebraEquivOfEq hPosNorEq.symm, fun _ => rfl⟩,
    ⟨subalgebraEquivOfEq hNegNorEq, fun _ => rfl⟩,
    ⟨hCarrierEq, ⟨subalgebraEquivOfEq hCarrierEq, fun _ => rfl⟩⟩⟩

/-- Proof of Proposition 7.9 (`isomorphism-of-localised-wall-subalgebra:proposition`). -/
theorem prop_7_9 : Prop_7_9_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS m WallLoc WallCartanLoc
    hPosEq hNegEq hSlopeGen hWallGen
  -- [PDA Step 1] Reference upstream obligations (4.17, 5.6, 6.3, 7.2, 7.8) and identify localised wall generators.
  have _hLem417 := @lem_4_17 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ
  have _hProp56 := prop_5_6 Q F EndAlg NilpEndAlg pkg
  have _hThm63 := thm_6_3 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hOS
  have _hThm72 := thm_7_2 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hPT hOS
  have _hThm78 := thm_7_8 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hPT hOS
  have hEq : pkg.bSlopeLoc m = WallLoc := by
    rw [← hSlopeGen, hPosEq, hNegEq, hWallGen]
  -- [PDA Step 2] Construct the ambient-action-intertwining F-algebra isomorphism bSlopeLoc m ~= WallLoc.
  exact ⟨hEq, ⟨subalgebraEquivOfEq hEq, fun _ => rfl⟩⟩

/-- Proof of Proposition 7.10 (`identification-of-wall-R-matrices:label`). -/
theorem prop_7_10 : Prop_7_10_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS
    BPos BNeg TensorAlg _ _ _ _ _ _ _ _ pair hDiff RwMinus RmReduced primCoeff embedPrim qOmegaInv
    hLeft _hRight hDiffNe hZero hStep
  -- [PDA Step 1] Reference upstream obligations (4.12, 4.14, 6.3, 7.9) and prove RwMinus n = RmReduced n by strong induction.
  have _hProp412 := @prop_4_12 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut
  have _hThm414 := thm_4_14 Q F EndAlg NilpEndAlg pkg hVV hNegut
  have _hThm63 := thm_6_3 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hOS
  have _hProp79 := @prop_7_9 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS
  have hAllEq : ∀ n : ℕ, RwMinus n = RmReduced n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hmPos
      · exact hZero
      · obtain ⟨hDiffEq, hCommZero⟩ := hStep m hmPos ih
        have hPrimZero : primCoeff m = 0 := by
          apply hLeft
          intro M
          rcases smul_eq_zero.mp (hCommZero M) with hP0 | hD0
          · exact hP0
          · exact False.elim (hDiffNe hD0)
        rw [hPrimZero, map_zero] at hDiffEq
        exact sub_eq_zero.mp hDiffEq
  -- [PDA Step 2] Multiply horizontal-degree partial sums by qOmegaInv to equate R_w^- q^{-Omega} and R_m^+.
  refine ⟨hAllEq, fun N => ?_⟩
  simp_rw [hAllEq]

/-- Proof of Theorem 7.11 (`isomorphism-of-slope-wall-quasi-triangular:label`). -/
theorem thm_7_11 : Thm_7_11_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS m WallLoc WallCartanLoc
    TensorRep _ RmPlus RwMinus qOmegaInv hPosEq hNegEq hSlopeGen hWallGen hREq
  -- [PDA Step 1] Invoke Proposition 7.9 for the localised wall Hopf isomorphism and reference Proposition 7.10.
  have hWallIso :=
    (prop_7_9 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hPT hOS m WallLoc WallCartanLoc
      hPosEq hNegEq hSlopeGen hWallGen).2
  have _hProp710 := @prop_7_10 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS
  -- [PDA Step 2] Pair the localised wall Hopf isomorphism with the universal R-matrix identity RmPlus = RwMinus * qOmegaInv.
  rcases hWallIso with ⟨isoQT, hIntertwine⟩
  exact ⟨isoQT, hIntertwine, hREq⟩

/-- Proof of Proposition 7.12 (`integrality-for-R-matrix:label`). -/
theorem prop_7_12 : Prop_7_12_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS
  -- [PDA Step 1] Reference Theorem 4.20 and Theorem 7.11 and prove broken-line K-hyperplane single-resonance.
  have _hThm420 := thm_4_20 Q F EndAlg NilpEndAlg pkg hZZ hNegut
  have _hThm711 := @thm_7_11 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS
  have hBrokenLine :
      ∀ (K : Subring ℝ) (p : Q.V → K) (c : Q.V → ℝ) (s : ℝ) (k l : DimVec Q) (d e : ℤ),
        0 < s →
        (∀ v : Q.V → K,
          dotI (fun i => (v i : ℝ)) (fun i => c i - (p i : ℝ)) = 0 → ∀ i : Q.V, v i = 0) →
        dotI (fun i => (p i : ℝ) + s * (c i - (p i : ℝ))) k.toReal = (d : ℝ) →
        dotI (fun i => (p i : ℝ) + s * (c i - (p i : ℝ))) l.toReal = (e : ℝ) →
        ∀ i : Q.V,
          ((d : ℝ) - dotI (fun j => (p j : ℝ)) k.toReal) * (l i : ℝ) =
            ((e : ℝ) - dotI (fun j => (p j : ℝ)) l.toReal) * (k i : ℝ) := by
    intro K p c _s k l d e _hsPos hAvoid hDotK hDotL
    let dk : K := (d : K) - ∑ j : Q.V, p j * (k j : K)
    let el : K := (e : K) - ∑ j : Q.V, p j * (l j : K)
    let v : Q.V → K := fun i => dk * (l i : K) - el * (k i : K)
    have hDkReal : (dk : ℝ) = (d : ℝ) - dotI (fun j => (p j : ℝ)) k.toReal := by
      dsimp [dk, dotI, DimVec.toReal]
      push_cast
      rfl
    have hElReal : (el : ℝ) = (e : ℝ) - dotI (fun j => (p j : ℝ)) l.toReal := by
      dsimp [el, dotI, DimVec.toReal]
      push_cast
      rfl
    have hRelK :
        (d : ℝ) - dotI (fun j => (p j : ℝ)) k.toReal =
          _s * dotI (fun j => c j - (p j : ℝ)) k.toReal := by
      have hExp : dotI (fun j => (p j : ℝ) + _s * (c j - (p j : ℝ))) k.toReal =
          dotI (fun j => (p j : ℝ)) k.toReal + _s * dotI (fun j => c j - (p j : ℝ)) k.toReal := by
        unfold dotI
        simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hRelL :
        (e : ℝ) - dotI (fun j => (p j : ℝ)) l.toReal =
          _s * dotI (fun j => c j - (p j : ℝ)) l.toReal := by
      have hExp : dotI (fun j => (p j : ℝ) + _s * (c j - (p j : ℝ))) l.toReal =
          dotI (fun j => (p j : ℝ)) l.toReal + _s * dotI (fun j => c j - (p j : ℝ)) l.toReal := by
        unfold dotI
        simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    have hOrth : dotI (fun i => (v i : ℝ)) (fun i => c i - (p i : ℝ)) = 0 := by
      have hExpand :
          dotI (fun i => (v i : ℝ)) (fun i => c i - (p i : ℝ)) =
            (dk : ℝ) * dotI (fun i => c i - (p i : ℝ)) l.toReal -
            (el : ℝ) * dotI (fun i => c i - (p i : ℝ)) k.toReal := by
        unfold dotI DimVec.toReal
        dsimp [v]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hExpand, hDkReal, hElReal, hRelK, hRelL]
      ring
    intro i
    have hvi0 : (v i : ℝ) = 0 := by
      rw [hAvoid v hOrth i]
      rfl
    dsimp [v] at hvi0
    rw [hDkReal, hElReal] at hvi0
    linarith
  -- [PDA Step 2] Prove preservation of integral lattice LatInt under ordered composition of generic wall R-matrices.
  refine ⟨hBrokenLine, ?_⟩
  intro KW12 _ _ LatInt wallFactors qOmegaInv hFactors hOmega z hz
  have hFold :
      ∀ (ops : List (KW12 →ₗ[F] KW12)),
        (∀ op ∈ ops, ∀ w ∈ LatInt, op w ∈ LatInt) →
        ∀ w ∈ LatInt, (ops.foldr LinearMap.comp LinearMap.id) w ∈ LatInt := by
    intro ops
    induction ops with
    | nil => intro _ w hw; exact hw
    | cons hd tl ih =>
      intro hAll w hw
      apply hAll hd List.mem_cons_self
      exact ih (fun op hop => hAll op (List.mem_cons_of_mem hd hop)) w hw
  exact hFold wallFactors hFactors (qOmegaInv z) (hOmega z hz)

/-- Proof of Theorem 7.13 (`main-theorem-just-localised-algebra`). -/
theorem thm_7_13 : Thm_7_13_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS m hWall hCartanEq
  -- [PDA Step 1] Invoke Theorem 7.1 for the global localised algebra isomorphism and reference 3.7, 5.10, 7.10, 7.11, 7.12.
  have _hThm37 := thm_3_7 Q F EndAlg NilpEndAlg pkg hNegut
  have _hThm510 := thm_5_10 Q F EndAlg NilpEndAlg pkg hNegut
  have hThm71 := thm_7_1 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hPT hOS m hWall hCartanEq
  have _hProp710 := @prop_7_10 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS
  have _hThm711 := @thm_7_11 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS
  have _hProp712 := prop_7_12 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hPT hOS
  -- [PDA Step 2] Match conjugated infinite-product/sector coproducts Delta_m^{MO} and Delta_{(m)}.
  refine ⟨hThm71.2.2.2.2.2.2, ?_⟩
  intro TensorRep _ deltaInfMO deltaDrinfeld rWallPlus rSlopeInv hDelta hFactors x
  rw [hDelta, hFactors]

/-- Proof of Proposition 7.14 (`isomorphism-of-integral-wall-subalgebra:proposition`). -/
theorem prop_7_14 : Prop_7_14_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS m
  -- [PDA Step 1] Reference upstream obligations (5.6, 5.12, 5.13, 7.1, 7.11, 7.12) and identify bFullNor = wallNor.
  have _hProp56 := prop_5_6 Q F EndAlg NilpEndAlg pkg
  have _hThm512 := thm_5_12 Q F EndAlg NilpEndAlg pkg hZZ hNegut
  have _hThm513 := thm_5_13 Q F EndAlg NilpEndAlg pkg hZZ hNegut
  have _hThm71 := @thm_7_1 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS
  have _hThm711 := @thm_7_11 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hPT hOS
  have _hProp712 := prop_7_12 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hPT hOS
  refine ⟨?_, ?_⟩
  · intro hPosEq hNegEq hStraight bFullNor
    have hEq : bFullNor = (pkg.moWall m).wallNor := by
      dsimp [bFullNor]
      rw [hPosEq, hNegEq, hStraight]
    exact ⟨hEq, ⟨subalgebraEquivOfEq hEq, fun _ => rfl⟩⟩
  · -- [PDA Step 2] Invert (1 - q^{-|n|}) in KTptNor to prove reduced R-matrix normalisation.
    intro TensorMod _ _ TensorNor n Rn hnPos hScaledMem
    have hExpNe : (-2 * (n.totalDim : ℤ)) ≠ 0 := by omega
    have hcNe : (1 : F) - (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ)) ≠ 0 :=
      pkg.rings.one_sub_qHalf_zpow_ne_zero _ hExpNe
    have hcInvMem : ((1 : F) - (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ)))⁻¹ ∈ pkg.rings.KTptNor :=
      pkg.rings.one_sub_qHalf_zpow_inv_mem _ hExpNe
    let uInv : pkg.rings.KTptNor :=
      ⟨((1 : F) - (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ)))⁻¹, hcInvMem⟩
    have hMem := TensorNor.smul_mem uInv hScaledMem
    have hCancel :
        uInv • (((1 : F) - (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ))) • Rn) = Rn := by
      change ((1 : F) - (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ)))⁻¹ •
        (((1 : F) - (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ))) • Rn) = Rn
      rw [smul_smul, inv_mul_cancel₀ hcNe, one_smul]
    rwa [hCancel] at hMem

end Paper.Proofs.Sec7
