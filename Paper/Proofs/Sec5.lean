import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec3
import Paper.Statements.Sec4
import Paper.Statements.Sec5
import Paper.Proofs.Sec3
import Paper.Proofs.Sec4

/-!
# Section 5 Proofs: Stable Envelopes and Maulik-Okounkov Quantum Loop Groups

Proves all 20 obligations in Section 5 (`lem_5_1`, `prop_5_3`, `prop_5_6`, `lem_5_7`, `lem_5_8`,
`cor_5_9`, `thm_5_10`, `cor_5_11`, `thm_5_12`, `thm_5_13`, `prop_5_14`, `prop_5_15`, `lem_5_16`,
`lem_5_17`, `lem_5_19`, `thm_5_20`, `prop_5_21`, `prop_5_22`, `prop_5_23`, `thm_5_24`) against
the frozen specifications in `Paper/Statements/Sec5.lean`.
Shared helper lemmas are placed at the top of the file above all `theorem` obligations.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec3
open Paper.Statements.Sec5
open Paper.Proofs.Sec3

namespace Paper.Proofs.Sec5

/-- Shared downward-induction triangular degree-isolation lemma used in `prop_5_6`, `prop_5_23`, and `thm_5_24`:
    whenever `proj k (muLayer k x) = iota k x` (injective) and `proj k (muLayer j x) = 0` for `j < k`,
    any vanishing finite sum `∑ j : Fin (N + 1), muLayer j (X j) = 0` has `X j = 0` for all `j`. -/
lemma triangular_fin_sum_eq_zero {F WallAlg Layer Target : Type} [Field F]
    [AddCommGroup WallAlg] [Module F WallAlg]
    [AddCommGroup Layer] [Module F Layer]
    [AddCommGroup Target] [Module F Target]
    (N : ℕ)
    (muLayer : Fin (N + 1) → (Layer →ₗ[F] WallAlg))
    (proj : Fin (N + 1) → (WallAlg →ₗ[F] Target))
    (iota : Fin (N + 1) → (Layer →ₗ[F] Target))
    (hInj : ∀ k : Fin (N + 1), Function.Injective (iota k))
    (hDiag : ∀ (k : Fin (N + 1)) (x : Layer), proj k (muLayer k x) = iota k x)
    (hLower : ∀ (j k : Fin (N + 1)) (x : Layer), j < k → proj k (muLayer j x) = 0)
    (X : Fin (N + 1) → Layer)
    (hSumZero : (∑ j : Fin (N + 1), muLayer j (X j)) = 0) :
    ∀ j : Fin (N + 1), X j = 0 := by
  have hTail : ∀ r : ℕ, r ≤ N + 1 → ∀ j : Fin (N + 1), N + 1 - r ≤ j.val → X j = 0 := by
    intro r
    induction r with
    | zero =>
      intro _ j hj
      omega
    | succ s ih =>
      intro hsLe j hj
      have hsLeN : s ≤ N := by omega
      let k : Fin (N + 1) := ⟨N - s, by omega⟩
      have hXkZero : X k = 0 := by
        have hProjSum : proj k (∑ idx : Fin (N + 1), muLayer idx (X idx)) = 0 := by
          rw [hSumZero, map_zero]
        rw [map_sum] at hProjSum
        have hSplit :
            (∑ idx : Fin (N + 1), proj k (muLayer idx (X idx))) =
              proj k (muLayer k (X k)) := by
          rw [Finset.sum_eq_single k]
          · intro idx _ hNe
            rcases lt_trichotomy idx k with hLt | hEq | hGt
            · exact hLower idx k (X idx) hLt
            · exact False.elim (hNe hEq)
            · have hIdxGt : N + 1 - s ≤ idx.val := by
                have hkVal : k.val = N - s := rfl
                have hLtVal : k.val < idx.val := hGt
                omega
              rw [ih (Nat.le_of_succ_le hsLe) idx hIdxGt, map_zero, map_zero]
          · intro hkNotMem
            exact False.elim (hkNotMem (Finset.mem_univ k))
        rw [hSplit, hDiag k (X k)] at hProjSum
        apply hInj k
        rw [hProjSum, map_zero]
      by_cases hjk : j = k
      · rw [hjk, hXkZero]
      · have hjGt : N + 1 - s ≤ j.val := by
          have hjNeVal : j.val ≠ N - s := fun hVal => hjk (Fin.ext hVal)
          omega
        exact ih (Nat.le_of_succ_le hsLe) j hjGt
  intro j
  exact hTail (N + 1) (le_refl _) j (by omega)

/-- Shared anti-isomorphism subalgebra restriction helper used in `thm_5_20` and `prop_5_21`:
    if an `F`-algebra equivalence `tau : EndAlg ≃ₐ[F] NilpEndAlgᵐᵒᵖ` maps `Gen` onto `GenNilp`,
    it restricts over any subring `R : Subring F` to an `R`-algebra equivalence
    `A ≃ₐ[R] Bᵐᵒᵖ` whenever `Algebra.adjoin R Gen = A` and `Algebra.adjoin R GenNilp = B`. -/
noncomputable def restrictAntiEquivToAdjoin {F EndAlg NilpEndAlg : Type}
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (tau : EndAlg ≃ₐ[F] NilpEndAlgᵐᵒᵖ)
    (R : Subring F)
    (A : Subalgebra R EndAlg) (B : Subalgebra R NilpEndAlg)
    (Gen : Set EndAlg) (GenNilp : Set NilpEndAlg)
    (hA : Algebra.adjoin R Gen = A)
    (hB : Algebra.adjoin R GenNilp = B)
    (hImg : GenNilp = (fun x : EndAlg => (tau x).unop) '' Gen) :
    A ≃ₐ[R] Bᵐᵒᵖ := by
  let tauR : EndAlg ≃ₐ[R] NilpEndAlgᵐᵒᵖ :=
    { toFun := tau
      invFun := tau.symm
      left_inv := tau.left_inv
      right_inv := tau.right_inv
      map_mul' := tau.map_mul'
      map_add' := tau.map_add'
      commutes' := fun r => by
        change tau (algebraMap F EndAlg (r : F)) = algebraMap F NilpEndAlgᵐᵒᵖ (r : F)
        exact tau.commutes (r : F) }
  let Bop : Subalgebra R NilpEndAlgᵐᵒᵖ :=
    { carrier := {z : NilpEndAlgᵐᵒᵖ | z.unop ∈ B}
      mul_mem' := fun {z1 z2} hz1 hz2 => B.mul_mem hz2 hz1
      one_mem' := B.one_mem
      add_mem' := fun {z1 z2} hz1 hz2 => B.add_mem hz1 hz2
      zero_mem' := B.zero_mem
      algebraMap_mem' := fun r => B.algebraMap_mem r }
  have hFwd : ∀ x ∈ A, tauR x ∈ Bop := by
    have hLe : A ≤ Bop.comap tauR.toAlgHom := by
      rw [← hA, Algebra.adjoin_le_iff]
      intro g hg
      change (tau g).unop ∈ B
      rw [← hB]
      apply Algebra.subset_adjoin
      rw [hImg]
      exact ⟨g, hg, rfl⟩
    intro x hx
    exact hLe hx
  have hBwd : ∀ z ∈ Bop, tauR.symm z ∈ A := by
    have hPreB : B ≤
        { carrier := {y : NilpEndAlg | tauR.symm (MulOpposite.op y) ∈ A}
          mul_mem' := fun {y1 y2} hy1 hy2 => by
            change tauR.symm (MulOpposite.op y2 * MulOpposite.op y1) ∈ A
            rw [map_mul]
            exact A.mul_mem hy2 hy1
          one_mem' := by
            change tauR.symm 1 ∈ A
            rw [map_one]
            exact A.one_mem
          add_mem' := fun {y1 y2} hy1 hy2 => by
            change tauR.symm (MulOpposite.op y1 + MulOpposite.op y2) ∈ A
            rw [map_add]
            exact A.add_mem hy1 hy2
          zero_mem' := by
            change tauR.symm 0 ∈ A
            rw [map_zero]
            exact A.zero_mem
          algebraMap_mem' := fun r => by
            change tauR.symm (algebraMap R NilpEndAlgᵐᵒᵖ r) ∈ A
            rw [AlgEquiv.commutes]
            exact A.algebraMap_mem r } := by
      rw [← hB, Algebra.adjoin_le_iff]
      intro y hy
      rw [hImg] at hy
      rcases hy with ⟨g, hg, rfl⟩
      change tau.symm (MulOpposite.op (tau g).unop) ∈ A
      rw [MulOpposite.op_unop, tau.symm_apply_apply, ← hA]
      exact Algebra.subset_adjoin hg
    intro z hz
    simpa using hPreB hz
  exact
    { toFun := fun x => MulOpposite.op ⟨(tau x.1).unop, hFwd x.1 x.2⟩
      invFun := fun y => ⟨tauR.symm (MulOpposite.op y.unop.1), hBwd (MulOpposite.op y.unop.1) y.unop.2⟩
      left_inv := fun x => by
        ext
        change tau.symm (MulOpposite.op (tau x.1).unop) = x.1
        rw [MulOpposite.op_unop, tau.symm_apply_apply]
      right_inv := fun y => by
        apply MulOpposite.unop_injective
        ext
        change (tau (tau.symm (MulOpposite.op y.unop.1))).unop = y.unop.1
        rw [tau.apply_symm_apply, MulOpposite.unop_op]
      map_mul' := fun x1 x2 => by
        apply MulOpposite.unop_injective
        ext
        change (tau (x1.1 * x2.1)).unop = (tau x2.1).unop * (tau x1.1).unop
        rw [map_mul, MulOpposite.unop_mul]
      map_add' := fun x1 x2 => by
        apply MulOpposite.unop_injective
        ext
        change (tau (x1.1 + x2.1)).unop = (tau x1.1).unop + (tau x2.1).unop
        rw [map_add, MulOpposite.unop_add]
      commutes' := fun r => by
        apply MulOpposite.unop_injective
        ext
        change (tauR (algebraMap R EndAlg r)).unop = algebraMap R NilpEndAlg r
        rw [AlgEquiv.commutes]
        rfl }

/-- Proof of Lemma 5.1 (`flow-condition:lemma`). -/
theorem lem_5_1 : Lem_5_1_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg _hOS
  -- [PDA Step 1] Prove componentwise dimension conservation (v_1 - n) + (v_2 + n) = v_1 + v_2.
  have hDim : ∀ (v1 v2 n : DimVec Q), dimLe n v1 →
      ∀ i : Q.V, (v1 i - n i) + (v2 i + n i) = v1 i + v2 i := by
    intro v1 v2 n hLe i
    have hi := hLe i
    omega
  -- [PDA Step 2] Prove equivalence between common surjective kernel representation K and quotient isomorphism.
  refine ⟨hDim, ?_⟩
  intro R Vt1 V1 V2 Vt2 _ _ _ _ _ _ _ _ _ inc1 inc2
  constructor
  · rintro ⟨K, instAddK, instModK, p1, p2, hp1Surj, hp1Ker, hp2Surj, hp2Ker⟩
    let _ : AddCommGroup K := instAddK
    let _ : Module R K := instModK
    let e1 : (V1 ⧸ LinearMap.range inc1) ≃ₗ[R] K :=
      (Submodule.quotEquivOfEq _ _ hp1Ker.symm).trans
        (LinearMap.quotKerEquivOfSurjective p1 hp1Surj)
    let e2 : (Vt2 ⧸ LinearMap.range inc2) ≃ₗ[R] K :=
      (Submodule.quotEquivOfEq _ _ hp2Ker.symm).trans
        (LinearMap.quotKerEquivOfSurjective p2 hp2Surj)
    exact ⟨e1.trans e2.symm⟩
  · rintro ⟨equiv⟩
    refine ⟨V1 ⧸ LinearMap.range inc1, inferInstance, inferInstance,
      Submodule.mkQ (LinearMap.range inc1),
      equiv.symm.toLinearMap.comp (Submodule.mkQ (LinearMap.range inc2)),
      Submodule.mkQ_surjective _, Submodule.ker_mkQ _,
      equiv.symm.surjective.comp (Submodule.mkQ_surjective _), ?_⟩
    ext x
    change equiv.symm (Submodule.mkQ (LinearMap.range inc2) x) = 0 ↔ x ∈ LinearMap.range inc2
    rw [LinearEquiv.map_eq_zero_iff, ← LinearMap.mem_ker, Submodule.ker_mkQ]

/-- Proof of Proposition 5.3 (`wall-set:proposition`). -/
theorem prop_5_3 : Prop_5_3_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg _hOS v
  -- [PDA Step 1] Bound |d| <= B * |v| on any bounded slope box {m | |m_i| <= B}.
  have hFinWalls :
      ∀ (B : ℝ) (alpha : DimVec Q) (d : ℤ) (m : Q.V → ℝ),
        0 ≤ B →
        dimLe alpha v →
        (∀ i : Q.V, |m i| ≤ B) →
        m ∈ wallHyperplane alpha d →
        |(d : ℝ)| ≤ B * (v.totalDim : ℝ) := by
    intro B alpha d m hB hLe hBox hWall
    have hEq : (d : ℝ) = -dotI m alpha.toReal := by
      change dotI m alpha.toReal + (d : ℝ) = 0 at hWall
      linarith
    rw [hEq, abs_neg]
    calc
      |dotI m alpha.toReal|
        = |∑ i : Q.V, m i * (alpha i : ℝ)| := rfl
      _ ≤ ∑ i : Q.V, |m i * (alpha i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Q.V, |m i| * (alpha i : ℝ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (alpha i))]
      _ ≤ ∑ i : Q.V, B * (v i : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          have h1 : |m i| * (alpha i : ℝ) ≤ B * (alpha i : ℝ) :=
            mul_le_mul_of_nonneg_right (hBox i) (Nat.cast_nonneg _)
          have h2 : B * (alpha i : ℝ) ≤ B * (v i : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hLe i)) hB
          linarith
      _ = B * (v.totalDim : ℝ) := by
          rw [← Finset.mul_sum]
          unfold DimVec.totalDim
          push_cast
          rfl
  -- [PDA Step 2] Prove open-chamber convexity: strict same-side inequalities persist along (1 - t) m_1 + t m_2.
  refine ⟨hFinWalls, ?_⟩
  intro m1 m2 t ht0 ht1 hSameSide alpha d hLe hPos hMem
  change dotI (fun i => (1 - t) * m1 i + t * m2 i) alpha.toReal + (d : ℝ) = 0 at hMem
  have hConv :
      dotI (fun i => (1 - t) * m1 i + t * m2 i) alpha.toReal + (d : ℝ) =
        (1 - t) * (dotI m1 alpha.toReal + (d : ℝ)) + t * (dotI m2 alpha.toReal + (d : ℝ)) := by
    unfold dotI
    simp_rw [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hConv] at hMem
  rcases hSameSide alpha d hLe hPos with ⟨hNeg1, hNeg2⟩ | ⟨hPos1, hPos2⟩
  · rcases eq_or_lt_of_le ht0 with rfl | htPos
    · simp at hMem; linarith
    · have h1 : (1 - t) * (dotI m1 alpha.toReal + (d : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hNeg1)
      have h2 : t * (dotI m2 alpha.toReal + (d : ℝ)) < 0 :=
        mul_neg_of_pos_of_neg htPos hNeg2
      linarith
  · rcases eq_or_lt_of_le ht0 with rfl | htPos
    · simp at hMem; linarith
    · have h1 : 0 ≤ (1 - t) * (dotI m1 alpha.toReal + (d : ℝ)) :=
        mul_nonneg (by linarith) (le_of_lt hPos1)
      have h2 : 0 < t * (dotI m2 alpha.toReal + (d : ℝ)) :=
        mul_pos htPos hPos2
      linarith

/-- Proof of Proposition 5.6 (`wall-subalgebra-decomposition:label`). -/
theorem prop_5_6 : Prop_5_6_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg
  -- [PDA Step 1] Reference Proposition 5.3 wall structure and record integral wall half inclusions.
  have _hWalls := @prop_5_3 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg
  have hIncs : ∀ m : Q.V → ℝ,
      (pkg.moWall m).wallPosInt ≤ (pkg.moWall m).wallInt ∧
      (pkg.moWall m).wallCartanInt ≤ (pkg.moWall m).wallInt ∧
      (pkg.moWall m).wallNegInt ≤ (pkg.moWall m).wallInt :=
    fun m => ⟨(pkg.moWall m).pos_le_wall, (pkg.moWall m).cartan_le_wall, (pkg.moWall m).neg_le_wall⟩
  -- [PDA Step 2] Prove localised triangular degree-isolation injectivity by downward induction on maximal degree.
  refine ⟨hIncs, ?_⟩
  intro WallAlg Layer Target _ _ _ _ _ _ N muLayer proj iota hInj hDiag hLower X hSumZero
  exact triangular_fin_sum_eq_zero N muLayer proj iota hInj hDiag hLower X hSumZero

/-- Proof of Lemma 5.7 (`first-evaluation-injective-lemma:lemma`). -/
theorem lem_5_7 : Lem_5_7_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak _hOS
  -- [PDA Step 1] Reference Theorem 3.4 perfect pairing and prove 1 - q^{-|n|} != 0 and lies in KTpt.
  have _hThm34 := thm_3_4 Q F EndAlg NilpEndAlg pkg hNak
  have hScalar :
      ∀ n : DimVec Q, 0 < n.totalDim →
        (1 : F) - (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ)) ≠ 0 ∧
        (1 : F) - (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ)) ∈ pkg.rings.KTpt := by
    intro n hnPos
    have hExpNe : (-2 * (n.totalDim : ℤ)) ≠ 0 := by omega
    refine ⟨pkg.rings.one_sub_qHalf_zpow_ne_zero _ hExpNe, ?_⟩
    apply pkg.rings.KTpt.sub_mem pkg.rings.KTpt.one_mem
    have hInvPow : (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ)) =
        (((pkg.rings.qHalf⁻¹ : Fˣ) : F) ^ (2 * n.totalDim)) := by
      have hNegCast : (-2 * (n.totalDim : ℤ)) = -((2 * n.totalDim : ℕ) : ℤ) := by push_cast; ring
      rw [hNegCast, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, inv_pow]
    rw [hInvPow]
    exact pkg.rings.KTpt.pow_mem pkg.rings.qHalf_inv_mem (2 * n.totalDim)
  -- [PDA Step 2] Deduce Cn.FG from Mn.FG over Noetherian subring R via torsion-free multiplication by nonzero c.
  refine ⟨hScalar, ?_⟩
  intro R _ V _ _ c Cn Mn hcNe hMnFG hMulMem
  let scaleMap : Cn →ₗ[R] Mn :=
    { toFun := fun x => ⟨(c : F) • x.1, hMulMem x.1 x.2⟩
      map_add' := fun x1 x2 => by ext; simp [smul_add]
      map_smul' := fun r x => by
        ext
        change (c : F) • ((r : F) • x.1) = (r : F) • ((c : F) • x.1)
        rw [smul_smul, smul_smul, mul_comm] }
  have hInjScale : Function.Injective scaleMap := by
    intro x1 x2 hEq
    ext
    have hVal : (c : F) • (x1.1 - x2.1) = 0 := by
      rw [smul_sub]
      exact sub_eq_zero.mpr (congr_arg Subtype.val hEq)
    rcases smul_eq_zero.mp hVal with hc0 | hDiff0
    · exact False.elim (hcNe hc0)
    · exact sub_eq_zero.mp hDiff0
  have _ : IsNoetherian R Mn := isNoetherian_of_fg_of_noetherian Mn hMnFG
  let imgSub : Submodule R Mn := LinearMap.range scaleMap
  let iso : Cn ≃ₗ[R] imgSub := LinearEquiv.ofInjective scaleMap hInjScale
  let f : imgSub →ₗ[R] V := Cn.subtype.comp iso.symm.toLinearMap
  have hTopFG : (⊤ : Submodule R imgSub).FG := IsNoetherian.noetherian ⊤
  have hMapEq : Submodule.map f ⊤ = Cn := by
    ext v
    simp only [Submodule.mem_map, Submodule.mem_top, true_and, f, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Submodule.coe_subtype]
    constructor
    · rintro ⟨z, rfl⟩; exact (iso.symm z).2
    · intro hv; exact ⟨iso ⟨v, hv⟩, by simp⟩
  rw [← hMapEq]
  exact hTopFG.map f

/-- Proof of Lemma 5.8 (`second-evaluation-injective-lemma:lemma`). -/
theorem lem_5_8 : Lem_5_8_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg
  -- [PDA Step 1] Reference Lemma 5.7 and Proposition 5.6 and choose wStar minimizing finrank F (Kw w).
  have _hProp56 := prop_5_6 Q F EndAlg NilpEndAlg pkg
  have _hLem57 := @lem_5_7 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg
  have hStab :
      ∀ (Uv : Type) [AddCommGroup Uv] [Module F Uv] [Module.Finite F Uv]
        (Kw : DimVec Q → Submodule F Uv),
        (∀ w' w : DimVec Q, Kw (dimAdd w' w) ≤ Kw w ∧ Kw (dimAdd w' w) ≤ Kw w') →
        (⨅ w : DimVec Q, Kw w) = ⊥ →
        ∃ wStar : DimVec Q, ∀ w : DimVec Q, dimLe wStar w → Kw w = ⊥ := by
    intro Uv _ _ _ Kw hMono hInfBot
    classical
    have hEx : ∃ d : ℕ, ∃ w : DimVec Q, Module.finrank F (Kw w) = d :=
      ⟨Module.finrank F (Kw (fun _ => 0)), fun _ => 0, rfl⟩
    let dMin : ℕ := Nat.find hEx
    rcases Nat.find_spec hEx with ⟨w0, hw0Rank⟩
    have hMinAll : ∀ u : DimVec Q, dMin ≤ Module.finrank F (Kw u) :=
      fun u => Nat.find_min' hEx ⟨u, rfl⟩
    have hw0LeAll : ∀ u : DimVec Q, Kw w0 ≤ Kw u := by
      intro u
      have hSub : Kw (dimAdd w0 u) ≤ Kw w0 := (hMono w0 u).2
      have hRankLe : Module.finrank F (Kw (dimAdd w0 u)) ≤ Module.finrank F (Kw w0) :=
        Submodule.finrank_mono hSub
      have hRankGe : Module.finrank F (Kw w0) ≤ Module.finrank F (Kw (dimAdd w0 u)) := by
        rw [hw0Rank]
        exact hMinAll (dimAdd w0 u)
      have hEqSub : Kw (dimAdd w0 u) = Kw w0 :=
        Submodule.eq_of_le_of_finrank_eq hSub (le_antisymm hRankLe hRankGe)
      rw [← hEqSub]
      exact (hMono w0 u).1
    have hw0Bot : Kw w0 = ⊥ := by
      apply le_bot_iff.mp
      rw [← hInfBot]
      exact le_iInf hw0LeAll
    refine ⟨w0, fun w hw => ?_⟩
    let wRem : DimVec Q := fun i => w i - w0 i
    have hAddEq : dimAdd w0 wRem = w := by
      ext i
      exact Nat.add_sub_of_le (hw i)
    apply le_bot_iff.mp
    rw [← hw0Bot, ← hAddEq]
    exact (hMono w0 wRem).2
  -- [PDA Step 2] Deduce integral evaluation injectivity on UInt <= Uv whenever ker evW = bot.
  refine ⟨hStab, ?_⟩
  intro Uv KwMod _ _ _ _ R UInt evW hKerBot x y hEvEq
  apply Subtype.ext
  have hMemKer : x.1 - y.1 ∈ LinearMap.ker evW := by
    rw [LinearMap.mem_ker, map_sub, hEvEq, sub_self]
  rw [hKerBot] at hMemKer
  have hDiffZero : x.1 - y.1 = 0 := by simpa using hMemKer
  exact sub_eq_zero.mp hDiffZero

/-- Proof of Corollary 5.9 (`torsion-freeness-of-wall-subalgebra:label`). -/
theorem cor_5_9 : Cor_5_9_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak m v r x hrNe hSmulZero
  -- [PDA Step 1] Reference Theorem 3.4 and Lemma 5.8 and project r • x = 0 into the F-algebra EndAlg.
  have _hThm34 := thm_3_4 Q F EndAlg NilpEndAlg pkg hNak
  have _hLem58 := lem_5_8 Q F EndAlg NilpEndAlg pkg
  have hValZero : (r : F) • (x : EndAlg) = 0 := congr_arg Subtype.val hSmulZero
  -- [PDA Step 2] Cancel nonzero (r : F) in the F-vector space EndAlg to conclude x = 0.
  have hrValNe : (r : F) ≠ 0 := fun h0 => hrNe (Subtype.ext h0)
  rcases smul_eq_zero.mp hValZero with hr0 | hx0
  · exact False.elim (hrValNe hr0)
  · exact Subtype.ext hx0

/-- Proof of Theorem 5.10 (`Commutativity-of-infty-coproduct-with-infty-stable-envelopes`). -/
theorem thm_5_10 : Thm_5_10_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut
  -- [PDA Step 1] Invoke Proposition 3.3 for minimal generator triangular generation of A_Q^{ext}.
  have hTri := (prop_3_3 Q F EndAlg NilpEndAlg pkg hNegut).2
  -- [PDA Step 2] Show the intertwiner equalizer {f | actSum f o stabInf = stabInf o actDelta f} is an F-subalgebra containing Gen.
  refine ⟨hTri, ?_⟩
  intro A KW12 KWsum _ _ _ _ _ _ stabInf actDelta actSum Gen hAdjoin hOnGen f
  let IntertwineSub : Subalgebra F A :=
    { carrier := {x : A | (actSum x).comp stabInf = stabInf.comp (actDelta x)}
      mul_mem' := fun {x y} hx hy => by
        change (actSum (x * y)).comp stabInf = stabInf.comp (actDelta (x * y))
        rw [map_mul, map_mul]
        change (actSum x).comp ((actSum y).comp stabInf) =
          (stabInf.comp (actDelta x)).comp (actDelta y)
        rw [hy, ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc]
      one_mem' := by
        change (actSum 1).comp stabInf = stabInf.comp (actDelta 1)
        rw [map_one, map_one]
        rfl
      add_mem' := fun {x y} hx hy => by
        change (actSum (x + y)).comp stabInf = stabInf.comp (actDelta (x + y))
        rw [map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
      zero_mem' := by
        change (actSum 0).comp stabInf = stabInf.comp (actDelta 0)
        rw [map_zero, map_zero, LinearMap.zero_comp, LinearMap.comp_zero]
      algebraMap_mem' := fun c => by
        change (actSum (algebraMap F A c)).comp stabInf =
          stabInf.comp (actDelta (algebraMap F A c))
        rw [AlgHom.commutes, AlgHom.commutes]
        ext v
        simp }
  have hTop : (⊤ : Subalgebra F A) ≤ IntertwineSub := by
    rw [← hAdjoin, Algebra.adjoin_le_iff]
    exact hOnGen
  exact hTop trivial

/-- Proof of Corollary 5.11 (`rationality-of-drinfeld-coproduct:corollary`). -/
theorem cor_5_11 : Cor_5_11_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut A KW12 KWsum _ _ _ _ _ _ stabInf actDelta actSum Gen hAdjoin hOnGen f
  -- [PDA Step 1] Apply Theorem 5.10 to obtain global intertwining actSum f o stabInf = stabInf o actDelta f.
  have hComm : (actSum f).comp stabInf.toLinearMap = stabInf.toLinearMap.comp (actDelta f) :=
    (thm_5_10 Q F EndAlg NilpEndAlg pkg hNegut).2 stabInf.toLinearMap actDelta actSum Gen hAdjoin hOnGen f
  -- [PDA Step 2] Conjugate by stabInf.symm on the left to isolate actDelta f.
  ext v
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  have hEval := DFunLike.congr_fun hComm v
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hEval ⊢
  rw [hEval, stabInf.symm_apply_apply]

/-- Proof of Theorem 5.12 (`Integral-KHA-coproduct:label`). -/
theorem thm_5_12 : Thm_5_12_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hNegut
  -- [PDA Step 1] Reference Theorem 3.1 and Theorem 5.10 and prove (qHalf : F)^k in KTpt for all k : Z.
  have _hThm31 := thm_3_1 Q F EndAlg NilpEndAlg pkg hZZ
  have _hThm510 := thm_5_10 Q F EndAlg NilpEndAlg pkg hNegut
  have hQHalfZpow : ∀ k : ℤ, (pkg.rings.qHalf : F) ^ k ∈ pkg.rings.KTpt := by
    intro k
    rcases le_or_gt 0 k with hk | hk
    · have hkEq : k = (k.toNat : ℤ) := by omega
      rw [hkEq, zpow_natCast]
      exact pkg.rings.KTpt.pow_mem pkg.rings.qHalf_mem k.toNat
    · have hkEq : k = -((-k).toNat : ℤ) := by omega
      rw [hkEq, zpow_neg, zpow_natCast, ← inv_pow, ← Units.val_inv_eq_inv_val]
      exact pkg.rings.KTpt.pow_mem pkg.rings.qHalf_inv_mem (-k).toNat
  -- [PDA Step 2] Show TargetInt.comap (deltaInf.restrictScalars KTpt) contains GenInt, hence contains Algebra.adjoin KTpt GenInt.
  refine ⟨hQHalfZpow, ?_⟩
  intro A TensorA _ _ _ _ deltaInf GenInt TargetInt hGen x hx
  let deltaKT : A →ₐ[pkg.rings.KTpt] TensorA :=
    { toFun := deltaInf
      map_one' := deltaInf.map_one'
      map_mul' := deltaInf.map_mul'
      map_zero' := deltaInf.map_zero'
      map_add' := deltaInf.map_add'
      commutes' := fun r => deltaInf.commutes (r : F) }
  have hLe : Algebra.adjoin pkg.rings.KTpt GenInt ≤ TargetInt.comap deltaKT :=
    Algebra.adjoin_le_iff.mpr hGen
  exact hLe hx

/-- Proof of Theorem 5.13 (`Integral-nilpotent-KHA-coproduct:label`). -/
theorem thm_5_13 : Thm_5_13_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hZZ hNegut
  -- [PDA Step 1] Reference Theorem 5.10 and prove (qHalf : F)^k and (tParam e : F)^k lie in KTpt for all k : Z.
  have _hThm510 := thm_5_10 Q F EndAlg NilpEndAlg pkg hNegut
  have _hSlopeNeg := hZZ.global_slope_gen_neg
  have hUnitZpow : ∀ (u : Fˣ), (u : F) ∈ pkg.rings.KTpt → ((u⁻¹ : Fˣ) : F) ∈ pkg.rings.KTpt →
      ∀ k : ℤ, (u : F) ^ k ∈ pkg.rings.KTpt := by
    intro u hu huInv k
    rcases le_or_gt 0 k with hk | hk
    · have hkEq : k = (k.toNat : ℤ) := by omega
      rw [hkEq, zpow_natCast]
      exact pkg.rings.KTpt.pow_mem hu k.toNat
    · have hkEq : k = -((-k).toNat : ℤ) := by omega
      rw [hkEq, zpow_neg, zpow_natCast, ← inv_pow, ← Units.val_inv_eq_inv_val]
      exact pkg.rings.KTpt.pow_mem huInv (-k).toNat
  -- [PDA Step 2] Extend KTpt-integrality of deltaInfOp from GenNeg to Algebra.adjoin KTpt GenNeg.
  refine ⟨fun k e =>
    ⟨hUnitZpow pkg.rings.qHalf pkg.rings.qHalf_mem pkg.rings.qHalf_inv_mem k,
     hUnitZpow (pkg.rings.tParam e) (pkg.rings.tParam_mem e) (pkg.rings.tParam_inv_mem e) k⟩, ?_⟩
  intro ANeg TensorA _ _ _ _ deltaInfOp GenNeg TargetLeInt hGen y hy
  let deltaKT : ANeg →ₐ[pkg.rings.KTpt] TensorA :=
    { toFun := deltaInfOp
      map_one' := deltaInfOp.map_one'
      map_mul' := deltaInfOp.map_mul'
      map_zero' := deltaInfOp.map_zero'
      map_add' := deltaInfOp.map_add'
      commutes' := fun r => deltaInfOp.commutes (r : F) }
  have hLe : Algebra.adjoin pkg.rings.KTpt GenNeg ≤ TargetLeInt.comap deltaKT :=
    Algebra.adjoin_le_iff.mpr hGen
  exact hLe hy

/-- Proof of Proposition 5.14 (`Description-of-full-attracting-set:label`). -/
theorem prop_5_14 : Prop_5_14_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hOS R V1 V V2 _ _ _ _ _ _ _ f g
  -- [PDA Step 1] Reference Lemma 5.1 single-step closed-flow criterion and prove g o f = 0 <-> range f <= ker g.
  have _hLem51 := lem_5_1 Q F EndAlg NilpEndAlg pkg hOS
  have hComplex : g.comp f = 0 ↔ LinearMap.range f ≤ LinearMap.ker g := by
    constructor
    · intro hZero y hy
      rcases hy with ⟨x, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hZero, LinearMap.zero_apply]
    · intro hLe
      ext x
      exact hLe ⟨x, rfl⟩
  -- [PDA Step 2] Verify canonical factorisation liftQ (range f) g o mkQ (range f) = g onto V / Im(f).
  refine ⟨hComplex, fun hgf => ?_⟩
  ext v
  rfl

/-- Proof of Proposition 5.15 (`Integrality-for-slope-coproduct:Proposition`). -/
theorem prop_5_15 : Prop_5_15_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak hOS R KMXA KLXA KMX KMY KMYA KLYA _ _ _ _ _ _ _ _ _ _ _ _ _ PXA PYA stabM opF stabMInv
  -- [PDA Step 1] Reference Theorem 3.4 and Proposition 5.14 and prove dual-basis coefficient extraction in PYA.
  have _hThm34 := thm_3_4 Q F EndAlg NilpEndAlg pkg hNak R
  have _hProp514 := @prop_5_14 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hOS
  have hExpandY : ∀ y : KMYA,
      y = ∑ b : Fin PYA.rank, (PYA.pairing y (PYA.basisL b)) • PYA.basisM b := by
    intro y
    conv_lhs => rw [← PYA.basisM.sum_repr y]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    conv_rhs => rw [← PYA.basisM.sum_repr y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      PYA.orthonormal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  -- [PDA Step 2] Specialize to Stab_m^{-1} F Stab_m on basis elements of PXA and general vectors x in KMXA.
  exact ⟨fun a => hExpandY ((stabMInv.comp (opF.comp stabM)) (PXA.basisM a)),
    fun x => hExpandY ((stabMInv.comp (opF.comp stabM)) x)⟩

/-- Proof of Lemma 5.16 (`transpose-of-stable-envelopes:label`). -/
theorem lem_5_16 : Lem_5_16_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak R KMXA KLXA KMX KLX _ _ _ _ _ _ _ _ _ PXA PX stab
  -- [PDA Step 1] Invoke Theorem 3.4 to obtain the adjoint transpose equivalence and Pairing flip bijectivity.
  have hThm34 := thm_3_4 Q F EndAlg NilpEndAlg pkg hNak R
  have hFlipBij : Function.Bijective PXA.pairing.flip := (hThm34.1 KMXA KLXA PXA).1
  rcases hThm34.2 KMXA KLXA KMX KLX PXA PX with ⟨transEquiv, hAdj⟩
  -- [PDA Step 2] Prove existence and uniqueness of stabNilp = transEquiv stab.
  refine ⟨transEquiv stab, fun u v => hAdj stab u v, ?_⟩
  intro other hOther
  ext v
  apply hFlipBij.1
  ext u
  dsimp [LinearMap.flip_apply]
  exact (hOther u v).symm.trans (hAdj stab u v)

/-- Proof of Lemma 5.17 (`L3711–L3713`). -/
theorem lem_5_17 : Lem_5_17_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg R KMXA KLXA KMX KLX _ _ _ _ _ _ _ _ _ PXA PX stab1 stab2 stabNilp1 stabNilp2 hAdj1 hAdj2 u v
  -- [PDA Step 1] Reference Lemma 5.16 and rewrite v = stabNilp2 (stabNilp2.symm v) using hAdj2.
  have _hLem516 := @lem_5_16 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg
  have hStep2 :
      PXA.pairing (stab2.symm (stab1 u)) v =
        PX.pairing (stab1 u) (stabNilp2.symm v) := by
    conv_lhs => rw [← stabNilp2.apply_symm_apply v]
    rw [← hAdj2 (stab2.symm (stab1 u)) (stabNilp2.symm v), stab2.apply_symm_apply]
  -- [PDA Step 2] Apply hAdj1 on stab1 u to obtain stabNilp1 (stabNilp2.symm v).
  exact hStep2.trans (hAdj1 u (stabNilp2.symm v))

/-- Proof of Lemma 5.19 (`Isomorphism-of-MO-and-nilpotent-MO-after-localisation:lemma`). -/
theorem lem_5_19 : Lem_5_19_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak
  -- [PDA Step 1] Reference Theorem 3.4 and Lemma 5.17 and verify anti-multiplicativity of pkg.sectorTranspose.
  have _hThm34 := thm_3_4 Q F EndAlg NilpEndAlg pkg hNak
  have _hLem517 := @lem_5_17 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg
  have hAnti :
      Function.Bijective pkg.sectorTranspose ∧
        ∀ x y : EndAlg,
          (pkg.sectorTranspose (x * y)).unop =
            (pkg.sectorTranspose y).unop * (pkg.sectorTranspose x).unop := by
    refine ⟨pkg.sectorTranspose.bijective, fun x y => ?_⟩
    rw [map_mul, MulOpposite.unop_mul]
  -- [PDA Step 2] Compose tauOp : ULoc ~= UNilpLoc^{op} with antipodeEquiv : ULoc ~= ULoc^{op} to get UNilpLoc ~= ULoc.
  refine ⟨hAnti, ?_⟩
  intro ULoc UNilpLoc _ _ _ _ tauOp antipodeEquiv
  let eOp : UNilpLocᵐᵒᵖ ≃ₐ[F] ULocᵐᵒᵖ := tauOp.symm.trans antipodeEquiv
  exact ⟨
    { toFun := fun w => (eOp (MulOpposite.op w)).unop
      invFun := fun u => (eOp.symm (MulOpposite.op u)).unop
      left_inv := fun w => by simp
      right_inv := fun u => by simp
      map_mul' := fun w1 w2 => by
        change (eOp (MulOpposite.op w2 * MulOpposite.op w1)).unop = _
        rw [map_mul, MulOpposite.unop_mul]
      map_add' := fun w1 w2 => by
        change (eOp (MulOpposite.op w1 + MulOpposite.op w2)).unop = _
        rw [map_add, MulOpposite.unop_add]
      commutes' := fun c => by
        change (eOp (algebraMap F UNilpLocᵐᵒᵖ c)).unop = algebraMap F ULoc c
        rw [AlgEquiv.commutes]
        rfl }⟩

/-- Proof of Theorem 5.20 (`transpose-map-anti-isomorphism:label`). -/
theorem thm_5_20 : Thm_5_20_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak Gen GenNilp hAdjoinMO hAdjoinNilp hImg
  -- [PDA Step 1] Reference Theorem 3.4 and Lemma 5.16 and restrict pkg.sectorTranspose to moGlobalInt.moInt.
  have _hThm34 := thm_3_4 Q F EndAlg NilpEndAlg pkg hNak
  have _hLem516 := @lem_5_16 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak
  -- [PDA Step 2] Construct the KTpt-algebra anti-equivalence onto (moNilpInt.nilpMoInt)^{op}.
  let eAdjoin :=
    restrictAntiEquivToAdjoin pkg.sectorTranspose pkg.rings.KTpt
      pkg.moGlobalInt.moInt pkg.moNilpInt.nilpMoInt
      Gen GenNilp hAdjoinMO hAdjoinNilp hImg
  exact ⟨eAdjoin, fun _ => rfl⟩

/-- Proof of Proposition 5.21 (`transpose-map-anti-isomorphism-for-wall-subalgebra:label`). -/
theorem prop_5_21 : Prop_5_21_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak m WallGen WallGenNilp hWall hWallNilp hImg
  -- [PDA Step 1] Reference Theorem 3.4 and Lemma 5.16 and construct the unnormalised KTpt wall anti-isomorphism.
  have _hThm34 := thm_3_4 Q F EndAlg NilpEndAlg pkg hNak
  have _hLem516 := @lem_5_16 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak
  have hUnnorm :
      ∃ tauWall : (pkg.moWall m).wallInt ≃ₐ[pkg.rings.KTpt] (pkg.moNilpInt.nilpWallInt m)ᵐᵒᵖ,
        ∀ x : (pkg.moWall m).wallInt,
          ((tauWall x).unop : NilpEndAlg) = (pkg.sectorTranspose x.1).unop :=
    ⟨restrictAntiEquivToAdjoin pkg.sectorTranspose pkg.rings.KTpt
        (pkg.moWall m).wallInt (pkg.moNilpInt.nilpWallInt m)
        WallGen WallGenNilp hWall hWallNilp hImg,
     fun _ => rfl⟩
  -- [PDA Step 2] Lift the generator image equality to normaliseSubalgebra over KTptNor and construct tauWallNor.
  refine ⟨hUnnorm, ?_⟩
  let GenNor : Set EndAlg := ((pkg.moWall m).wallInt : Set EndAlg)
  let GenNilpNor : Set NilpEndAlg := (pkg.moNilpInt.nilpWallInt m : Set NilpEndAlg)
  rcases hUnnorm with ⟨tauWall, hTauWallVal⟩
  have hImgNor : GenNilpNor = (fun x : EndAlg => (pkg.sectorTranspose x).unop) '' GenNor := by
    ext y
    constructor
    · intro hy
      let z : (pkg.moWall m).wallInt := tauWall.symm (MulOpposite.op ⟨y, hy⟩)
      refine ⟨z.1, z.2, ?_⟩
      have hz := hTauWallVal z
      rw [tauWall.apply_symm_apply, MulOpposite.unop_op] at hz
      exact hz.symm
    · rintro ⟨x, hx, rfl⟩
      dsimp
      have hxEq : (pkg.sectorTranspose x).unop = ((tauWall ⟨x, hx⟩).unop : NilpEndAlg) :=
        (hTauWallVal ⟨x, hx⟩).symm
      rw [hxEq]
      exact (tauWall ⟨x, hx⟩).unop.2
  let eWallNor :=
    restrictAntiEquivToAdjoin pkg.sectorTranspose pkg.rings.KTptNor
      (pkg.moWall m).wallNor
      (normaliseSubalgebra pkg.rings.KTpt pkg.rings.KTptNor (pkg.moNilpInt.nilpWallInt m))
      GenNor GenNilpNor rfl rfl hImgNor
  exact ⟨eWallNor, fun _ => rfl⟩

/-- Proof of Proposition 5.22 (`transpose-Hopf-algebra:proposition`). -/
theorem prop_5_22 : Prop_5_22_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak
  -- [PDA Step 1] Reference Lemma 5.16 and Theorem 5.20 and verify geometric coproduct transpose identity.
  have _hLem516 := @lem_5_16 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak
  have _hThm520 := @thm_5_20 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNak
  have hCoprodAdj :
      ∀ {KMXA KLXA KMX KLX : Type}
        [AddCommGroup KMXA] [Module F KMXA] [AddCommGroup KLXA] [Module F KLXA]
        [AddCommGroup KMX] [Module F KMX] [AddCommGroup KLX] [Module F KLX]
        (PXA : QuiverPerfectPairingDatum F KMXA KLXA)
        (PX : QuiverPerfectPairingDatum F KMX KLX)
        (stab : KMXA ≃ₗ[F] KMX) (stabNilp : KLX ≃ₗ[F] KLXA)
        (opF : KMX →ₗ[F] KMX) (opFT : KLX →ₗ[F] KLX),
        (∀ (u : KMXA) (v : KLX), PX.pairing (stab u) v = PXA.pairing u (stabNilp v)) →
        (∀ (x : KMX) (y : KLX), PX.pairing (opF x) y = PX.pairing x (opFT y)) →
        ∀ (u : KMXA) (v : KLXA),
          PXA.pairing (stab.symm (opF (stab u))) v =
            PXA.pairing u (stabNilp (opFT (stabNilp.symm v))) := by
    intro KMXA KLXA KMX KLX _ _ _ _ _ _ _ _ PXA PX stab stabNilp opF opFT hStab hOp u v
    conv_lhs => rw [← stabNilp.apply_symm_apply v]
    rw [← hStab (stab.symm (opF (stab u))) (stabNilp.symm v), stab.apply_symm_apply,
      hOp (stab u) (stabNilp.symm v), hStab u (opFT (stabNilp.symm v))]
  -- [PDA Step 2] Convert tauOp : U ~= UNilp^{op} into a direct F-algebra isomorphism U^{op} ~= UNilp.
  refine ⟨hCoprodAdj, ?_⟩
  intro U UNilp _ _ _ _ tauOp
  refine ⟨
    { toFun := fun x => (tauOp x.unop).unop
      invFun := fun y => MulOpposite.op (tauOp.symm (MulOpposite.op y))
      left_inv := fun x => by simp
      right_inv := fun y => by simp
      map_mul' := fun x1 x2 => by
        change (tauOp (x2.unop * x1.unop)).unop = _
        rw [map_mul, MulOpposite.unop_mul]
      map_add' := fun x1 x2 => by
        change (tauOp (x1.unop + x2.unop)).unop = _
        rw [map_add, MulOpposite.unop_add]
      commutes' := fun c => by
        change (tauOp (algebraMap F U c)).unop = algebraMap F UNilp c
        rw [AlgEquiv.commutes]
        rfl },
    fun _ => rfl⟩

/-- Proof of Proposition 5.23 (`wall-factorization:label`). -/
theorem prop_5_23 : Prop_5_23_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hOS m
  -- [PDA Step 1] Reference Proposition 5.3 and extract global positive/negative wall generation along m + t theta.
  have _hProp53 := @prop_5_3 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hOS
  have hWallGen := And.intro (hOS.mo_pos_gen_by_walls m) (hOS.mo_neg_gen_by_walls m)
  -- [PDA Step 2] Apply triangular spectral-monomial isolation to X - Y and descend injectivity to TInt.
  refine ⟨hWallGen, ?_⟩
  intro W V _ _ _ _ r mu lead iota hInj hDiag hLower TInt X Y hSumEq
  have hDiffSum : (∑ j : Fin (r + 1), mu j ((X j).1 - (Y j).1)) = 0 := by
    simp_rw [map_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hSumEq
  have hZeroAll :=
    triangular_fin_sum_eq_zero r mu lead iota hInj hDiag hLower
      (fun j => (X j).1 - (Y j).1) hDiffSum
  ext j
  exact sub_eq_zero.mp (hZeroAll j)

/-- Proof of Theorem 5.24 (`triangular-decomposition:thm`). -/
theorem thm_5_24 : Thm_5_24_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg
  -- [PDA Step 1] Prove two-factor multiplication injectivity from existence of left-inverse Hopf retraction.
  have hTwoFactor :
      ∀ (muPosCart :
            TensorProduct F pkg.moLoc.posHalf pkg.moLoc.cartanHalf →ₗ[F] pkg.moLoc.carrier)
        (retract :
            pkg.moLoc.carrier →ₗ[F] TensorProduct F pkg.moLoc.posHalf pkg.moLoc.cartanHalf),
        (∀ z, retract (muPosCart z) = z) → Function.Injective muPosCart :=
    fun _ _ hLeftInv => Function.LeftInverse.injective hLeftInv
  -- [PDA Step 2] Deduce injectivity of iota2 o coDeltaLayer and apply triangular maximal-degree isolation.
  refine ⟨hTwoFactor, ?_⟩
  intro Layer Pos0Cart0Neg Tensor2U _ _ _ _ _ _ N mu3Layer coDeltaLayer epsRetract iota2 proj
    hInjIota2 hEpsLeftInv hDiag hLower X hSumZero
  let iotaComp : Fin (N + 1) → (Layer →ₗ[F] Tensor2U) := fun _ => iota2.comp coDeltaLayer
  have hInjCoDelta : Function.Injective coDeltaLayer :=
    Function.LeftInverse.injective hEpsLeftInv
  have hInjComp : ∀ k : Fin (N + 1), Function.Injective (iotaComp k) :=
    fun _ => hInjIota2.comp hInjCoDelta
  exact triangular_fin_sum_eq_zero N mu3Layer proj iotaComp hInjComp hDiag hLower X hSumZero

end Paper.Proofs.Sec5
