import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec3
import Paper.Statements.Sec4
import Paper.Statements.Sec5
import Paper.Statements.Sec6
import Paper.Proofs.Sec3
import Paper.Proofs.Sec4
import Paper.Proofs.Sec5

/-!
# Section 6 Proofs: Injective Map as the Localised Form

Proves all 5 obligations in Section 6 (`lem_6_1`, `lem_6_2`, `lem_6_4`, `thm_6_3`, `prop_6_5`)
against the frozen specifications in `Paper/Statements/Sec6.lean`.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec6
open Paper.Proofs.Sec3
open Paper.Proofs.Sec4
open Paper.Proofs.Sec5

namespace Paper.Proofs.Sec6

/-- Proof of Lemma 6.1 (`positive-half-infinite-degree-bounding:lemma`). -/
theorem lem_6_1 : Lem_6_1_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut m n k upperFirstDeg upperRemDeg hk hSlope hRem
  -- [PDA Step 1] Reference Corollary 5.11 rational sector action and extract first-k slope bound.
  have _hCor511 := @cor_5_11 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut
  have hFirst : upperFirstDeg k ≤ dotI m k.toReal + arrowForm (dimSub n k) k.toReal := by
    have hRaw := hSlope.bound_holds k hk
    simpa using hRaw
  -- [PDA Step 2] Cancel <k, n - k> and -<n - k, k> against dotI m n - dotI m k = dotI m (n - k).
  have hDotDiff : dotI m n.toReal - dotI m k.toReal = dotI m (dimSub n k) := by
    unfold dotI dimSub DimVec.toReal
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  exact ⟨by linarith, by linarith⟩

/-- Proof of Lemma 6.2 (`L4194–L4202`). -/
theorem lem_6_2 : Lem_6_2_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut m n k lowerFirstDeg lowerRemDeg hk hSlope hRem
  -- [PDA Step 1] Reference Corollary 5.11 and Lemma 6.1 and extract negative-half first-k slope bound.
  have _hCor511 := @cor_5_11 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut
  have _hLem61 := @lem_6_1 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut
  have hFirst : -(dotI m k.toReal) - arrowForm k.toReal (dimSub n k) ≤ lowerFirstDeg k := by
    have hRaw := hSlope.bound_holds k hk
    simpa using hRaw
  -- [PDA Step 2] Cancel <n - k, k> and -<k, n - k> against dotI m n - dotI m (n - k) = dotI m k.
  have hDotDiff : dotI m n.toReal - dotI m (dimSub n k) = dotI m k.toReal := by
    unfold dotI dimSub DimVec.toReal
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    ring
  exact ⟨by linarith, by linarith⟩

/-- Proof of Lemma 6.4 (`block-diagonal-lemma:lemma`). -/
theorem lem_6_4 : Lem_6_4_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg _hOS Idx EndBlock _ _ blockCoeff hDiag hOff a b
  -- [PDA Step 1] Case-split on diagonal (a = b) versus off-diagonal (a != b) fixed components.
  by_cases hab : a = b
  · subst hab
    have hD := (hDiag a).1
    simpa using hD
  · -- [PDA Step 2] Vanishing at degree d = 0 >= 0 on off-diagonal blocks.
    have hO := hOff a b hab 0 (le_refl 0)
    simpa [hab] using hO

/-- Proof of Theorem 6.3 (`Hopf-embedding`). -/
theorem thm_6_3 : Thm_6_3_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hOS
  -- [PDA Step 1] Reference upstream obligations (3.7, 4.14, 4.17, 5.10, 5.15, 6.1, 6.2, 6.4) and prove Laurent degree pinching.
  have _hThm37 := thm_3_7 Q F EndAlg NilpEndAlg pkg hNegut
  have _hThm414 := thm_4_14 Q F EndAlg NilpEndAlg pkg hVV hNegut
  have _hLem417 := @lem_4_17 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ
  have _hThm510 := thm_5_10 Q F EndAlg NilpEndAlg pkg hNegut
  have _hProp515 := @prop_5_15 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak hOS
  have _hLem61 := @lem_6_1 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut
  have _hLem62 := @lem_6_2 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut
  have _hLem64 := @lem_6_4 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hOS
  have hStep1 :
      ∀ {Val : Type} [AddCommGroup Val] (coeff : ℤ → Val) (target : ℝ),
        (∀ d : ℤ, coeff d ≠ 0 → (d : ℝ) ≤ target ∧ target ≤ (d : ℝ)) →
        ((∀ d : ℤ, (d : ℝ) ≠ target) → ∀ d : ℤ, coeff d = 0) ∧
        (∀ {OffIdx : Type} (offDiag : Finset OffIdx) (d0 : ℤ)
          (diagCoeff : ℤ → Val) (offCoeff : OffIdx → ℤ → Val),
          target = (d0 : ℝ) →
          coeff d0 = diagCoeff d0 + ∑ s ∈ offDiag, offCoeff s d0 →
          (∀ s ∈ offDiag, ∀ d : ℤ, offCoeff s d ≠ 0 → (d : ℝ) < target) →
          (∀ d : ℤ, d ≠ d0 → coeff d = 0) ∧ coeff d0 = diagCoeff d0) := by
    intro Val _ coeff target hPinch
    constructor
    · intro hNonInt d
      by_contra hNe
      obtain ⟨hLe, hGe⟩ := hPinch d hNe
      exact hNonInt d (le_antisymm hLe hGe)
    · intro OffIdx offDiag d0 diagCoeff offCoeff hTarget hDecomp hOffStrict
      constructor
      · intro d hdNe
        by_contra hCoeffNe
        obtain ⟨hLe, hGe⟩ := hPinch d hCoeffNe
        have hCastEq : (d : ℝ) = (d0 : ℝ) := (le_antisymm hLe hGe).trans hTarget
        exact hdNe (Int.cast_injective hCastEq)
      · have hOffZero : ∑ s ∈ offDiag, offCoeff s d0 = 0 := by
          apply Finset.sum_eq_zero
          intro s hs
          by_contra hOffNe
          have hLt := hOffStrict s hs d0 hOffNe
          linarith
        rw [hDecomp, hOffZero, add_zero]
  -- [PDA Step 2] Prove nonvanishing of q^{n . w_aux / 2} - q^{-n . w_aux / 2} and primitive membership in WallLoc.
  have hStep2 :
      ∀ (WallLoc : Subalgebra F EndAlg) (n wAux : DimVec Q) (e rwCoeff : EndAlg),
        (∃ i : Q.V, 0 < n i) →
        (∀ i : Q.V, 0 < wAux i) →
        rwCoeff ∈ WallLoc →
        rwCoeff =
          (((pkg.rings.qHalf : F) ^ (dotInt n.toInt wAux.toInt) -
            (pkg.rings.qHalf : F) ^ (-(dotInt n.toInt wAux.toInt))) : F) • e →
        ((pkg.rings.qHalf : F) ^ (dotInt n.toInt wAux.toInt) -
          (pkg.rings.qHalf : F) ^ (-(dotInt n.toInt wAux.toInt))) ≠ 0 ∧
        e ∈ WallLoc := by
    intro WallLoc n wAux e rwCoeff hnPos hwPos hMem hEq
    let k : ℤ := dotInt n.toInt wAux.toInt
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
    have hScalarNe : (pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k) ≠ 0 := by
      intro hDiff0
      have hPowEq : (pkg.rings.qHalf : F) ^ k = (pkg.rings.qHalf : F) ^ (-k) :=
        sub_eq_zero.mp hDiff0
      have hTwoK : (pkg.rings.qHalf : F) ^ (2 * k) = 1 := by
        have h2k : 2 * k = k + k := by omega
        rw [h2k, zpow_add₀ (Units.ne_zero pkg.rings.qHalf)]
        conv_lhs =>
          arg 1
          rw [hPowEq]
        rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero k (Units.ne_zero pkg.rings.qHalf))]
      apply pkg.rings.one_sub_qHalf_zpow_ne_zero (2 * k) (by omega)
      rw [hTwoK, sub_self]
    refine ⟨hScalarNe, ?_⟩
    have hSmul := WallLoc.smul_mem hMem (((pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k))⁻¹ : F)
    rw [hEq, smul_smul, inv_mul_cancel₀ hScalarNe, one_smul] at hSmul
    exact hSmul
  -- [PDA Step 3] Construct the injective Hopf algebra inclusion pkg.bSlopeLoc m -> WallLoc.
  refine ⟨hStep1, hStep2, ?_⟩
  intro m WallLoc hLe
  exact ⟨Subalgebra.inclusion hLe, Subalgebra.inclusion_injective hLe, fun _ => rfl⟩

/-- Proof of Proposition 6.5 (`injeticivty-from-KHA-to-MO:label`). -/
theorem prop_6_5 : Prop_6_5_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hVV hNak hNegut hOS m hSlope hCartan
  -- [PDA Step 1] Reference upstream results (3.7, 4.13, 4.17, 5.23, 5.24, 6.3) and assemble half inclusions.
  have _hThm37 := thm_3_7 Q F EndAlg NilpEndAlg pkg hNegut
  have hThm413 := thm_4_13 Q F EndAlg NilpEndAlg pkg hNegut m
  have _hLem417 := @lem_4_17 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ
  have _hProp523 := prop_5_23 Q F EndAlg NilpEndAlg pkg hOS m
  have _hThm524 := thm_5_24 Q F EndAlg NilpEndAlg pkg
  have _hThm63 := thm_6_3 Q F EndAlg NilpEndAlg pkg hZZ hVV hNak hNegut hOS
  have hPosLe : pkg.aPosLoc ≤ pkg.moLoc.posHalf := by
    rw [← hThm413.1]
    exact iSup_le (fun r => (hSlope r).1)
  have hNegLe : pkg.aNegLoc ≤ pkg.moLoc.negHalf := by
    rw [← hThm413.2.1]
    exact iSup_le (fun r => (hSlope r).2)
  -- [PDA Step 2] Assemble triangular join inclusion pkg.aExt <= pkg.moLoc.carrier and its injective embedding.
  have hExtLe : pkg.aExt ≤ pkg.moLoc.carrier := by
    rw [← hNegut.ext_double_triangular_gen]
    exact sup_le
      (sup_le (hPosLe.trans pkg.moLoc.pos_le) (hCartan.trans pkg.moLoc.cartan_le))
      (hNegLe.trans pkg.moLoc.neg_le)
  exact ⟨hPosLe, hNegLe, hExtLe,
    ⟨Subalgebra.inclusion hExtLe, Subalgebra.inclusion_injective hExtLe, fun _ => rfl⟩⟩

end Paper.Proofs.Sec6
