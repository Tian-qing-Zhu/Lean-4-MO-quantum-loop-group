import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec3

/-!
# Section 3 Proofs: K-Theoretic Hall Algebras and Geometric Modules

Proves all 7 obligations in Section 3 (`thm_3_1`, `thm_3_2`, `prop_3_3`, `thm_3_4`,
`thm_3_6`, `thm_3_7`, `prop_3_8`) against the frozen specifications in `Paper/Statements/Sec3.lean`
using explicit `-- [PDA Step ...]` + `have` proof decomposition.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec3

namespace Paper.Proofs.Sec3

/-- Proof of Theorem 3.1 (`Kunneth-isomorphism-for-KHA:label`). -/
theorem thm_3_1 : Thm_3_1_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ26
  -- [PDA Step 1] Extract preprojective Künneth bijectivity and torsion-free lattice injectivity from [ZZ26].
  refine ⟨?_, ?_⟩
  · intro R _ M1 M2 P _ _ _ _ _ _ ts
    have hKun := hZZ26.preproj_kunneth_iso.1 M1 M2 ts
    exact hKun
  · intro V1 V2 _ _ _ _ A1 B1 hLe f hf
    -- [PDA Step 2] Combine submodule inclusion injectivity with F-linear lattice restriction injectivity.
    have hInc : Function.Injective (Submodule.inclusion hLe) := Submodule.inclusion_injective hLe
    exact ⟨hInc, hZZ26.preproj_kunneth_iso.2 f A1 hf⟩

/-- Proof of Theorem 3.2 (`freeness-of-nilpotent-KHA-and-isomorphism-after-localisation:theorem`). -/
theorem thm_3_2 : Thm_3_2_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hVV
  -- [PDA Step 1] Verify strictly positive contracting 1-PS weights +1 > 0 on all double-quiver arrows.
  have hWeights :
      ∀ (wQ : ℤ) (wT : Q.E → ℤ),
        wQ = -2 → (∀ e : Q.E, wT e = -1) →
        ∀ e : Q.E,
          -wT e = 1 ∧ -wQ + wT e = 1 ∧ (0 : ℤ) < -wT e ∧ (0 : ℤ) < -wQ + wT e := by
    intro wQ wT hwQ hwT e
    have he := hwT e
    omega
  -- [PDA Step 2] Apply equivariant Thomason localisation isomorphism over F from [VV22].
  have hLoc := hVV.nilp_loc_eq_preproj_loc
  exact ⟨hWeights, hLoc⟩

/-- Proof of Proposition 3.3 (`minimal-set-generators-KHA:proposition`). -/
theorem prop_3_3 : Prop_3_3_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut
  -- [PDA Step 1] Establish nonvanishing of mode-shift scalars q^{-1} - 1 and q - 1 in F.
  have hOneSubInvNe : (1 : F) - (pkg.rings.qHalf : F) ^ (-2 : ℤ) ≠ 0 :=
    pkg.rings.one_sub_qHalf_zpow_ne_zero (-2 : ℤ) (by omega)
  have hInvSubOneNe : (pkg.rings.qHalf : F) ^ (-2 : ℤ) - (1 : F) ≠ 0 := by
    intro hEq
    apply hOneSubInvNe
    have h1 : (pkg.rings.qHalf : F) ^ (-2 : ℤ) = 1 := sub_eq_zero.mp hEq
    rw [h1, sub_self]
  have hOneSubSqNe : (1 : F) - (pkg.rings.qHalf : F) ^ (2 : ℤ) ≠ 0 :=
    pkg.rings.one_sub_qHalf_zpow_ne_zero (2 : ℤ) (by omega)
  have hSqSubOneNe : (pkg.rings.qHalf : F) ^ (2 : ℤ) - (1 : F) ≠ 0 := by
    intro hEq
    apply hOneSubSqNe
    have h1 : (pkg.rings.qHalf : F) ^ (2 : ℤ) = 1 := sub_eq_zero.mp hEq
    rw [h1, sub_self]
  -- [PDA Step 2] Prove bidirectional mode-shift generation by commutator induction over Z.
  refine ⟨?_, hNegut.ext_double_triangular_gen⟩
  intro A _ _ eMode fMode aPos1 aNeg1 S hComm hBase i d
  have hStepUp : ∀ m : ℤ, eMode i m ∈ S ∧ fMode i m ∈ S →
      eMode i (m + 1) ∈ S ∧ fMode i (m + 1) ∈ S := by
    intro m ⟨heM, hfM⟩
    have haP : aPos1 i ∈ S := (hBase i).2.2.1
    have hCommE : eMode i m * aPos1 i - aPos1 i * eMode i m ∈ S :=
      S.sub_mem (S.mul_mem heM haP) (S.mul_mem haP heM)
    rw [(hComm i m).1] at hCommE
    have heNext : eMode i (m + 1) ∈ S := by
      have hSmul := S.smul_mem hCommE (((pkg.rings.qHalf : F) ^ (-2 : ℤ) - 1)⁻¹ : F)
      rwa [smul_smul, inv_mul_cancel₀ hInvSubOneNe, one_smul] at hSmul
    have hCommF : fMode i m * aPos1 i - aPos1 i * fMode i m ∈ S :=
      S.sub_mem (S.mul_mem hfM haP) (S.mul_mem haP hfM)
    rw [(hComm i m).2.2.1] at hCommF
    have hfNext : fMode i (m + 1) ∈ S := by
      have hSmul := S.smul_mem hCommF ((1 - (pkg.rings.qHalf : F) ^ (-2 : ℤ))⁻¹ : F)
      rwa [smul_smul, inv_mul_cancel₀ hOneSubInvNe, one_smul] at hSmul
    exact ⟨heNext, hfNext⟩
  have hStepDown : ∀ m : ℤ, eMode i m ∈ S ∧ fMode i m ∈ S →
      eMode i (m - 1) ∈ S ∧ fMode i (m - 1) ∈ S := by
    intro m ⟨heM, hfM⟩
    have haN : aNeg1 i ∈ S := (hBase i).2.2.2
    have hCommE : eMode i m * aNeg1 i - aNeg1 i * eMode i m ∈ S :=
      S.sub_mem (S.mul_mem heM haN) (S.mul_mem haN heM)
    rw [(hComm i m).2.1] at hCommE
    have hePrev : eMode i (m - 1) ∈ S := by
      have hSmul := S.smul_mem hCommE (((pkg.rings.qHalf : F) ^ (2 : ℤ) - 1)⁻¹ : F)
      rwa [smul_smul, inv_mul_cancel₀ hSqSubOneNe, one_smul] at hSmul
    have hCommF : fMode i m * aNeg1 i - aNeg1 i * fMode i m ∈ S :=
      S.sub_mem (S.mul_mem hfM haN) (S.mul_mem haN hfM)
    rw [(hComm i m).2.2.2] at hCommF
    have hfPrev : fMode i (m - 1) ∈ S := by
      have hSmul := S.smul_mem hCommF ((1 - (pkg.rings.qHalf : F) ^ (2 : ℤ))⁻¹ : F)
      rwa [smul_smul, inv_mul_cancel₀ hOneSubSqNe, one_smul] at hSmul
    exact ⟨hePrev, hfPrev⟩
  have hPosNat : ∀ n : ℕ, eMode i (n : ℤ) ∈ S ∧ fMode i (n : ℤ) ∈ S := by
    intro n
    induction n with
    | zero => exact ⟨(hBase i).1, (hBase i).2.1⟩
    | succ k ih =>
      have hCast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hCast]
      exact hStepUp (k : ℤ) ih
  have hNegNat : ∀ n : ℕ, eMode i (-(n : ℤ)) ∈ S ∧ fMode i (-(n : ℤ)) ∈ S := by
    intro n
    induction n with
    | zero => exact ⟨(hBase i).1, (hBase i).2.1⟩
    | succ k ih =>
      have hCast : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by omega
      rw [hCast]
      exact hStepDown (-(k : ℤ)) ih
  rcases le_or_gt 0 d with hdNonneg | hdNeg
  · have hdEq : d = (d.toNat : ℤ) := by omega
    rw [hdEq]
    exact hPosNat d.toNat
  · have hdEq : d = -((-d).toNat : ℤ) := by omega
    rw [hdEq]
    exact hNegNat (-d).toNat

/-- Proof of Theorem 3.4 (`perfect-pairing:label`). -/
theorem thm_3_4 : Thm_3_4_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg _hNak R _
  -- [PDA Step 1] Prove bijectivity of P.pairing.flip and P.pairing via explicit dual-basis reconstruction.
  have hDualBij :
      ∀ (KM KL : Type) [AddCommGroup KM] [Module R KM] [AddCommGroup KL] [Module R KL]
        (P : QuiverPerfectPairingDatum R KM KL),
        Function.Bijective P.pairing.flip ∧ Function.Bijective P.pairing := by
    intro KM KL _ _ _ _ P
    have hPairBasisL : ∀ (a : Fin P.rank) (y : KL),
        P.pairing (P.basisM a) y = P.basisL.repr y a := by
      intro a y
      conv_lhs => rw [← P.basisL.sum_repr y]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, P.orthonormal, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    have hPairBasisM : ∀ (x : KM) (b : Fin P.rank),
        P.pairing x (P.basisL b) = P.basisM.repr x b := by
      intro x b
      conv_lhs => rw [← P.basisM.sum_repr x]
      rw [map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, P.orthonormal, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq']
      simp
    constructor
    · refine Function.bijective_iff_has_inverse.mpr ?_
      refine ⟨fun phi => ∑ a : Fin P.rank, (phi (P.basisM a)) • P.basisL a, ?_, ?_⟩
      · intro y
        dsimp [LinearMap.flip_apply]
        simp_rw [hPairBasisL]
        exact P.basisL.sum_repr y
      · intro phi
        apply P.basisM.ext
        intro b
        dsimp [LinearMap.flip_apply]
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, P.orthonormal, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq]
        simp
    · refine Function.bijective_iff_has_inverse.mpr ?_
      refine ⟨fun psi => ∑ b : Fin P.rank, (psi (P.basisL b)) • P.basisM b, ?_, ?_⟩
      · intro x
        dsimp
        simp_rw [hPairBasisM]
        exact P.basisM.sum_repr x
      · intro psi
        apply P.basisL.ext
        intro a
        dsimp
        rw [map_sum, LinearMap.sum_apply]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, P.orthonormal, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp
  -- [PDA Step 2] Construct the adjoint transpose equivalence (KM1 ->_R KM2) ~= (KL2 ->_R KL1).
  refine ⟨hDualBij, ?_⟩
  intro KM1 KL1 KM2 KL2 _ _ _ _ _ _ _ _ P1 P2
  have hBij1 := hDualBij KM1 KL1 P1
  have hBij2 := hDualBij KM2 KL2 P2
  let toTransFun : (KM1 →ₗ[R] KM2) → (KL2 →ₗ[R] KL1) := fun f =>
    { toFun := fun y => ∑ a : Fin P1.rank, (P2.pairing (f (P1.basisM a)) y) • P1.basisL a
      map_add' := fun y1 y2 => by
        simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul, mul_comm c] }
  let fromTransFun : (KL2 →ₗ[R] KL1) → (KM1 →ₗ[R] KM2) := fun g =>
    { toFun := fun x => ∑ b : Fin P2.rank, (P1.pairing x (g (P2.basisL b))) • P2.basisM b
      map_add' := fun x1 x2 => by
        simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hAdjTo : ∀ (f : KM1 →ₗ[R] KM2) (x : KM1) (y : KL2),
      P2.pairing (f x) y = P1.pairing x (toTransFun f y) := by
    intro f x y
    conv_lhs => rw [← P1.basisM.sum_repr x]
    conv_rhs => rw [← P1.basisM.sum_repr x]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    dsimp [toTransFun]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, P1.orthonormal, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hAdjFrom : ∀ (g : KL2 →ₗ[R] KL1) (x : KM1) (y : KL2),
      P2.pairing (fromTransFun g x) y = P1.pairing x (g y) := by
    intro g x y
    conv_lhs => rw [← P2.basisL.sum_repr y]
    conv_rhs => rw [← P2.basisL.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    dsimp [fromTransFun]
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, P2.orthonormal, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine ⟨
    { toFun := toTransFun
      invFun := fromTransFun
      map_add' := fun f1 f2 => by
        ext y
        dsimp [toTransFun]
        simp only [LinearMap.add_apply, map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext y
        dsimp [toTransFun]
        simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, Finset.smul_sum, smul_smul]
      left_inv := fun f => by
        ext x
        apply hBij2.2.1
        ext y
        exact (hAdjFrom (toTransFun f) x y).trans (hAdjTo f x y).symm
      right_inv := fun g => by
        ext y
        apply hBij1.1.1
        ext x
        dsimp [LinearMap.flip_apply]
        exact (hAdjTo (fromTransFun g) x y).symm.trans (hAdjFrom g x y) },
    fun f x y => hAdjTo f x y⟩

/-- Proof of Theorem 3.6 (`surjectivity-noetherian-lemma-localised:theorem`). -/
theorem thm_3_6 : Thm_3_6_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak _hNegut Fw APos ANeg KM KL _ _ _ _ _ _ _ _ _ P actPos actNeg hSurjPos hSurjNeg
  -- [PDA Step 1] Obtain dual bijectivity of P.pairing.flip over Fw from Theorem 3.4.
  have hPairFlip : Function.Bijective P.pairing.flip :=
    ((thm_3_4 Q F EndAlg NilpEndAlg pkg hNak Fw).1 KM KL P).1
  -- [PDA Step 2] Lift every covector phi : KM -> Fw to KL via P.pairing.flip and then to ANeg via hSurjNeg.
  refine ⟨hSurjPos, ?_⟩
  intro phi
  rcases hPairFlip.2 phi with ⟨y, hy⟩
  rcases hSurjNeg y with ⟨g, hg⟩
  refine ⟨g, fun x => ?_⟩
  rw [hg]
  exact DFunLike.congr_fun hy x

/-- Proof of Theorem 3.7 (`injectivity-of-localised-double-KHA:theorem`). -/
theorem thm_3_7 : Thm_3_7_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut
  -- [PDA Step 1] Record triangular generation of A_Q^{ext} inside EndAlg from Negut's double KHA theorem.
  have _hGen := hNegut.ext_double_triangular_gen
  -- [PDA Step 2] Verify injectivity and multiplicativity of the faithful subalgebra embedding pkg.aExt.val.
  have hInj : Function.Injective pkg.aExt.val := Subtype.val_injective
  exact ⟨hInj, fun x y => map_mul pkg.aExt.val x y⟩

/-- Proof of Proposition 3.8 (`Integral-nilpotent-noetherian-lemam:label`). -/
theorem prop_3_8 : Prop_3_8_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hVV
  -- [PDA Step 1] Prove reduction of framed potential trace f_{W^f} to f_W when B_i = 0 for all i.
  have hTraceRed :
      ∀ (v w : DimVec Q) (R : Type) [CommRing R] (rep : Defn35FramedCubicPotential Q v w R),
        (∀ i : Q.V, rep.B i = 0) → rep.traceWf = rep.unframedTraceW := by
    intro v w R _ rep hB
    unfold Defn35FramedCubicPotential.traceWf Defn35FramedCubicPotential.unframedTraceW
    have hZero : ∑ i : Q.V, Matrix.trace (rep.B i * rep.omega i * rep.A i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [hB i]
    rw [hZero, add_zero]
  -- [PDA Step 2] Deduce surjectivity of p^* = j^* o tau^* from flat pullback bijectivity and G_0 restriction surjectivity.
  have _hLoc := hVV.nilp_loc_eq_preproj_loc
  refine ⟨hTraceRed, ?_⟩
  intro RTw ANilpTw TotG0 KTwL _ _ _ _ _ _ _ tauPull jPull hBijTau hSurjJ
  exact hSurjJ.comp hBijTau.2

end Paper.Proofs.Sec3
