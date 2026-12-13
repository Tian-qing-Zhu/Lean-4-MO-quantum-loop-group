import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec3
import Paper.Statements.Sec4
import Paper.Proofs.Sec3

/-!
# Section 4 Proofs: Slope Filtration and Shuffle Realisations of K-Theoretic Hall Algebras

Proves all 12 obligations in Section 4 (`prop_4_4`, `thm_4_6`, `lem_4_8`, `prop_4_7`, `lem_4_9`,
`prop_4_12`, `thm_4_13`, `lem_4_11`, `lem_4_15`, `thm_4_14`, `lem_4_17`, `thm_4_20`) against
the frozen specifications in `Paper/Statements/Sec4.lean`.
All shared helper lemmas are placed at the top of the file before the `theorem` declarations so
PDA slice checks remain strictly aligned.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec3
open Paper.Statements.Sec4
open Paper.Proofs.Sec3

namespace Paper.Proofs.Sec4

/-- Rewriting `arrowForm a b` as a direct sum over edges `e : Q.E`. -/
lemma arrowForm_eq_sum_edges {Q : FiniteMultiQuiver} (a b : Q.V → ℝ) :
    arrowForm a b = ∑ e : Q.E, a (Q.src e) * b (Q.tgt e) := by
  unfold arrowForm FiniteMultiQuiver.arrowCount
  have hCard : ∀ i j : Q.V,
      ((Finset.univ.filter fun e : Q.E => Q.src e = i ∧ Q.tgt e = j).card : ℝ) =
        ∑ e : Q.E, if Q.src e = i ∧ Q.tgt e = j then (1 : ℝ) else 0 := by
    intro i j
    rw [Finset.card_filter]
    push_cast
    rfl
  simp_rw [hCard, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mul_ite, mul_one, mul_zero]
  have hInner : ∀ j : Q.V,
      (∑ i : Q.V, if Q.src e = i ∧ Q.tgt e = j then a i * b j else 0) =
        if Q.tgt e = j then a (Q.src e) * b j else 0 := by
    intro j
    by_cases hj : Q.tgt e = j
    · simp [hj]
    · simp [hj]
  simp_rw [hInner]
  simp

/-- Cardinality of `{a : Fin m | a.val < k}` equals `k` whenever `k ≤ m`. -/
lemma card_fin_lt_eq (m k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter fun a : Fin m => a.val < k).card = k := by
  induction k with
  | zero => simp
  | succ r ih =>
    have hr : r < m := Nat.lt_of_succ_le hk
    have hEq :
        (Finset.univ.filter fun a : Fin m => a.val < r + 1) =
          insert (⟨r, hr⟩ : Fin m) (Finset.univ.filter fun a : Fin m => a.val < r) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hNotMem : (⟨r, hr⟩ : Fin m) ∉ (Finset.univ.filter fun a : Fin m => a.val < r) := by
      simp
    rw [hEq, Finset.card_insert_of_notMem hNotMem, ih (Nat.le_of_lt hr)]

/-- Subset-cocharacter unframed window width and pairing identities (shared by `prop_4_4` and `thm_7_2`). -/
lemma subset_unframed_window_identities (Q : FiniteMultiQuiver) (v : DimVec Q)
    (S : Finset (GaugeIndex Q v)) :
    let n : DimVec Q := subsetDimVec S
    unframedWindowWidth Q v (intToRealCochar (subsetIndicatorCochar S)) =
      arrowForm (dimSub v n) n.toReal + arrowForm n.toReal (dimSub v n) ∧
    (∀ delta : Q.V → ℝ,
      weightPairing (intToRealCochar (subsetIndicatorCochar S)) (vertexToRealWeight delta) =
        dotI delta n.toReal) ∧
    weightPairing (intToRealCochar (subsetIndicatorCochar S))
        (vertexToRealWeight (orientationShift Q v)) =
      ((1 : ℝ) / 2) * (arrowForm (dimSub v n) n.toReal - arrowForm n.toReal (dimSub v n)) := by
  intro n
  have hCountIn : ∀ i : Q.V,
      (∑ a : Fin (v i), if (⟨i, a⟩ : GaugeIndex Q v) ∈ S then (1 : ℝ) else 0) = (n i : ℝ) := by
    intro i
    dsimp [n, subsetDimVec]
    rw [Finset.card_filter]
    push_cast
    rfl
  have hCountOut : ∀ i : Q.V,
      (∑ a : Fin (v i), if (⟨i, a⟩ : GaugeIndex Q v) ∈ S then (0 : ℝ) else 1) =
        (v i : ℝ) - (n i : ℝ) := by
    intro i
    have hSum1 :
        (∑ a : Fin (v i),
          ((if (⟨i, a⟩ : GaugeIndex Q v) ∈ S then (1 : ℝ) else 0) +
           (if (⟨i, a⟩ : GaugeIndex Q v) ∈ S then (0 : ℝ) else 1))) = (v i : ℝ) := by
      have hEach : ∀ a : Fin (v i),
          (if (⟨i, a⟩ : GaugeIndex Q v) ∈ S then (1 : ℝ) else 0) +
          (if (⟨i, a⟩ : GaugeIndex Q v) ∈ S then (0 : ℝ) else 1) = 1 := by
        intro a
        split_ifs <;> norm_num
      simp_rw [hEach]
      simp
    rw [Finset.sum_add_distrib, hCountIn i] at hSum1
    linarith
  have hWidth :
      unframedWindowWidth Q v (intToRealCochar (subsetIndicatorCochar S)) =
        arrowForm (dimSub v n) n.toReal + arrowForm n.toReal (dimSub v n) := by
    unfold unframedWindowWidth
    rw [arrowForm_eq_sum_edges, arrowForm_eq_sum_edges, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hAbs : ∀ (a : Fin (v (Q.src e))) (b : Fin (v (Q.tgt e))),
        |intToRealCochar (subsetIndicatorCochar S) ⟨Q.src e, a⟩ -
          intToRealCochar (subsetIndicatorCochar S) ⟨Q.tgt e, b⟩| =
          (if (⟨Q.src e, a⟩ : GaugeIndex Q v) ∈ S then (0 : ℝ) else 1) *
            (if (⟨Q.tgt e, b⟩ : GaugeIndex Q v) ∈ S then (1 : ℝ) else 0) +
          (if (⟨Q.src e, a⟩ : GaugeIndex Q v) ∈ S then (1 : ℝ) else 0) *
            (if (⟨Q.tgt e, b⟩ : GaugeIndex Q v) ∈ S then (0 : ℝ) else 1) := by
      intro a b
      dsimp [intToRealCochar, subsetIndicatorCochar]
      by_cases ha : (⟨Q.src e, a⟩ : GaugeIndex Q v) ∈ S <;>
      by_cases hb : (⟨Q.tgt e, b⟩ : GaugeIndex Q v) ∈ S <;>
      simp [ha, hb]
    simp_rw [hAbs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hCountOut (Q.src e), hCountIn (Q.tgt e), hCountIn (Q.src e), hCountOut (Q.tgt e)]
    rfl
  have hPair : ∀ delta : Q.V → ℝ,
      weightPairing (intToRealCochar (subsetIndicatorCochar S)) (vertexToRealWeight delta) =
        dotI delta n.toReal := by
    intro delta
    unfold weightPairing dotI DimVec.toReal
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hTerm : ∀ a : Fin (v i),
        intToRealCochar (subsetIndicatorCochar S) ⟨i, a⟩ * vertexToRealWeight delta ⟨i, a⟩ =
          (if (⟨i, a⟩ : GaugeIndex Q v) ∈ S then (1 : ℝ) else 0) * delta i := by
      intro a
      dsimp [intToRealCochar, subsetIndicatorCochar, vertexToRealWeight]
      split_ifs <;> simp
    simp_rw [hTerm, ← Finset.sum_mul, hCountIn i]
    ring
  have hOrient :
      dotI (orientationShift Q v) n.toReal =
        ((1 : ℝ) / 2) * (arrowForm (dimSub v n) n.toReal - arrowForm n.toReal (dimSub v n)) := by
    unfold dotI orientationShift arrowForm dimSub DimVec.toReal
    have hLHS :
        (∑ i : Q.V, (∑ j : Q.V, (((Q.arrowCount j i : ℝ) - (Q.arrowCount i j : ℝ)) / 2) * (v j : ℝ)) * (n i : ℝ)) =
          ((1 : ℝ) / 2) *
            ((∑ j : Q.V, ∑ i : Q.V, (v j : ℝ) * (n i : ℝ) * (Q.arrowCount j i : ℝ)) -
             (∑ i : Q.V, ∑ j : Q.V, (n i : ℝ) * (v j : ℝ) * (Q.arrowCount i j : ℝ))) := by
      simp_rw [Finset.sum_mul]
      have hSplit : ∀ i j : Q.V,
          (((Q.arrowCount j i : ℝ) - (Q.arrowCount i j : ℝ)) / 2) * (v j : ℝ) * (n i : ℝ) =
            ((1 : ℝ) / 2) * ((v j : ℝ) * (n i : ℝ) * (Q.arrowCount j i : ℝ)) -
            ((1 : ℝ) / 2) * ((n i : ℝ) * (v j : ℝ) * (Q.arrowCount i j : ℝ)) := by
        intro i j
        ring
      simp_rw [hSplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← mul_sub]
      congr 2
      exact Finset.sum_comm
    rw [hLHS]
    congr 1
    have hSub1 :
        (∑ i : Q.V, ∑ j : Q.V, ((v i : ℝ) - (n i : ℝ)) * (n j : ℝ) * (Q.arrowCount i j : ℝ)) =
          (∑ i : Q.V, ∑ j : Q.V, (v i : ℝ) * (n j : ℝ) * (Q.arrowCount i j : ℝ)) -
          (∑ i : Q.V, ∑ j : Q.V, (n i : ℝ) * (n j : ℝ) * (Q.arrowCount i j : ℝ)) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hSub2 :
        (∑ i : Q.V, ∑ j : Q.V, (n i : ℝ) * ((v j : ℝ) - (n j : ℝ)) * (Q.arrowCount i j : ℝ)) =
          (∑ i : Q.V, ∑ j : Q.V, (n i : ℝ) * (v j : ℝ) * (Q.arrowCount i j : ℝ)) -
          (∑ i : Q.V, ∑ j : Q.V, (n i : ℝ) * (n j : ℝ) * (Q.arrowCount i j : ℝ)) := by
      have hExpand : ∀ i j : Q.V,
          (n i : ℝ) * ((v j : ℝ) - (n j : ℝ)) * (Q.arrowCount i j : ℝ) =
            (n i : ℝ) * (v j : ℝ) * (Q.arrowCount i j : ℝ) -
            (n i : ℝ) * (n j : ℝ) * (Q.arrowCount i j : ℝ) := fun _ _ => by ring
      simp_rw [hExpand, Finset.sum_sub_distrib]
    rw [hSub1, hSub2]
    ring
  exact ⟨hWidth, hPair, (hPair (orientationShift Q v)).trans hOrient⟩

/-- Membership of the `sup'` of a nonempty `Finset ℤ` inside that `Finset`. -/
lemma sup'_mem_finset_int (s : Finset ℤ) (hs : s.Nonempty) :
    s.sup' hs (fun d : ℤ => d) ∈ s := by
  by_contra hNotMem
  have hLePred : s.sup' hs (fun d : ℤ => d) ≤ s.sup' hs (fun d : ℤ => d) - 1 := by
    apply Finset.sup'_le hs (fun d : ℤ => d)
    intro x hx
    have hxLe : x ≤ s.sup' hs (fun d : ℤ => d) :=
      Finset.le_sup' (f := fun d : ℤ => d) hx
    have hxNe : x ≠ s.sup' hs (fun d : ℤ => d) := fun hEq => hNotMem (hEq ▸ hx)
    omega
  omega

/-- Dual space `finrank` equality `finrank F (V →ₗ[F] F) = finrank F V` over a field `F`. -/
lemma finrank_dual_eq_self (F V : Type) [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] :
    Module.finrank F (V →ₗ[F] F) = Module.finrank F V := by
  let b := Module.finBasis F V
  exact (b.equivFun.trans (b.constr F)).symm.finrank_eq

/-- Proof of Proposition 4.4 (`quasi-BPS=slope:prop`). -/
theorem prop_4_4 : Prop_4_4_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg _hPT _hZZ m v
  -- [PDA Step 1] Identify blockCochar k with subsetIndicatorCochar of the block Finset S_k and verify subsetDimVec S_k = k.
  have hBlock :
      ∀ k : DimVec Q, dimLe k v →
        let Sk : Finset (GaugeIndex Q v) :=
          Finset.univ.filter fun idx : GaugeIndex Q v => idx.2.val < k idx.1
        blockCochar (n := v) k = subsetIndicatorCochar Sk ∧ subsetDimVec Sk = k := by
    intro k hk
    dsimp
    constructor
    · ext idx
      simp [blockCochar, subsetIndicatorCochar]
    · ext i
      simpa [subsetDimVec] using card_fin_lt_eq (v i) (k i) (hk i)
  -- [PDA Step 2] Deduce window width, orientation shift pairing, and slope interval bounds from subset_unframed_window_identities.
  have hPart1 :
      ∀ k : DimVec Q, dimLe k v →
        unframedWindowWidth Q v (intToRealCochar (blockCochar (n := v) k)) =
          arrowForm (dimSub v k) k.toReal + arrowForm k.toReal (dimSub v k) ∧
        weightPairing (intToRealCochar (blockCochar (n := v) k))
            (vertexToRealWeight (orientationShift Q v)) =
          ((1 : ℝ) / 2) * (arrowForm (dimSub v k) k.toReal - arrowForm k.toReal (dimSub v k)) ∧
        -(1 / (2 : ℝ)) * unframedWindowWidth Q v (intToRealCochar (blockCochar (n := v) k)) +
            weightPairing (intToRealCochar (blockCochar (n := v) k))
              (vertexToRealWeight (fun i => m i + orientationShift Q v i)) =
          dotI m k.toReal - arrowForm k.toReal (dimSub v k) ∧
        (1 / (2 : ℝ)) * unframedWindowWidth Q v (intToRealCochar (blockCochar (n := v) k)) +
            weightPairing (intToRealCochar (blockCochar (n := v) k))
              (vertexToRealWeight (fun i => m i + orientationShift Q v i)) =
          dotI m k.toReal + arrowForm (dimSub v k) k.toReal := by
    intro k hk
    let Sk : Finset (GaugeIndex Q v) :=
      Finset.univ.filter fun idx : GaugeIndex Q v => idx.2.val < k idx.1
    obtain ⟨hCo, hDim⟩ := hBlock k hk
    obtain ⟨hW, hP, hO⟩ := subset_unframed_window_identities Q v Sk
    rw [hDim] at hW hP hO
    rw [hCo, hW, hO, hP (fun i => m i + orientationShift Q v i)]
    have hAddDot : dotI (fun i => m i + orientationShift Q v i) k.toReal =
        dotI m k.toReal + dotI (orientationShift Q v) k.toReal := by
      unfold dotI
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hODot : dotI (orientationShift Q v) k.toReal =
        ((1 : ℝ) / 2) * (arrowForm (dimSub v k) k.toReal - arrowForm k.toReal (dimSub v k)) := by
      rw [← hP (orientationShift Q v), hO]
    rw [hAddDot, hODot]
    refine ⟨rfl, rfl, by ring, by ring⟩
  -- [PDA Step 3] Specialize Defn41MagicWindow to blockCochar k to obtain Defn43IntegralSlopeSubalgebra and subalgebra inclusions.
  refine ⟨hPart1, ?_, ⟨pkg.bSlopePosInt_le m, pkg.bSlopeNilpPosInt_le m⟩⟩
  intro chi hMagic k hk d hd
  rw [Set.mem_singleton_iff] at hd
  subst hd
  have hSpec := hMagic (blockCochar (n := v) k)
  obtain ⟨_, _, hLow, hHigh⟩ := hPart1 k hk
  have hCastPair :
      ((∑ idx : GaugeIndex Q v, blockCochar (n := v) k idx * chi idx : ℤ) : ℝ) =
        weightPairing (intToRealCochar (blockCochar (n := v) k)) (intToRealWeight chi) := by
    unfold weightPairing intToRealCochar intToRealWeight
    push_cast
    rfl
  rw [hCastPair, ← hLow, ← hHigh]
  exact hSpec

/-- Proof of Theorem 4.6 (`wheel-shuffle-theorem:theorem`). -/
theorem thm_4_6 : Thm_4_6_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hVV hNegut
  -- [PDA Step 1] Invoke Theorem 3.2 to identify (A_Q^{+, Z})_{loc} = A_Q^+ over F.
  have hLocPos : Algebra.adjoin F (pkg.aPosInt : Set EndAlg) = pkg.aPosLoc :=
    (thm_3_2 Q F EndAlg NilpEndAlg pkg hVV).2.1
  -- [PDA Step 2] Prove nonvanishing and additivity-to-multiplicativity of loopEulerFactor on self-loops.
  refine ⟨?_, ⟨hLocPos, fun _ _ _ Y => Y.bijective⟩⟩
  intro q t hLoop
  have _hExt := hNegut.ext_double_triangular_gen
  constructor
  · intro n
    unfold loopEulerFactor
    rw [Finset.prod_ne_zero_iff]
    intro i _
    apply pow_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hSelf : Q.src e = Q.tgt e := he.1.trans he.2.symm
    exact mul_ne_zero (hLoop e hSelf).2.1 (hLoop e hSelf).2.2
  · intro n1 n2
    unfold loopEulerFactor dimAdd
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact pow_add _ (n1 i) (n2 i)

/-- Proof of Lemma 4.8 (`L1871–L1881`). -/
theorem lem_4_8 : Lem_4_8_Spec := by
  intro Q n
  -- [PDA Step 1] Prove interior-pole wheel cancellation directly from Defn45WheelShuffleAlgebra.wheel_second.
  have hWheelCancel :
      ∀ {R : Type} [CommRing R] (q : R) (t : Q.E → R) (evalF : (GaugeIndex Q n → R) → R),
        Defn45WheelShuffleAlgebra Q n q t evalF →
        ∀ (e : Q.E) (a c : Fin (n (Q.tgt e))) (b : Fin (n (Q.src e))) (z : GaugeIndex Q n → R),
          a ≠ c →
          (⟨Q.tgt e, a⟩ : GaugeIndex Q n) ≠ ⟨Q.src e, b⟩ →
          (⟨Q.src e, b⟩ : GaugeIndex Q n) ≠ ⟨Q.tgt e, c⟩ →
          z ⟨Q.tgt e, a⟩ = t e * z ⟨Q.src e, b⟩ →
          z ⟨Q.tgt e, a⟩ = q * z ⟨Q.tgt e, c⟩ →
          evalF z = 0 := by
    intro R _ q t evalF hW e a c b z hNe h1 h2 ht hq
    exact hW.wheel_second e a c b z hNe h1 h2 ht hq
  -- [PDA Step 2] Verify colored-partition profile factorial identities and stepwise contour-sweeping invariance.
  refine ⟨hWheelCancel, ⟨?_, ?_⟩, ?_⟩
  · intro k
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hkNe : (k : ℝ) + 1 ≠ 0 := by positivity
    have hfNe : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp
  · intro k l hk
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hmNe : (m : ℝ) + 1 ≠ 0 := by positivity
    have hlNe : (l : ℝ) + 1 ≠ 0 := by positivity
    have hfmNe : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hflNe : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    field_simp
  · intro Val N X hStep
    induction N with
    | zero => exact hStep 0 (le_refl 0)
    | succ k ih =>
      have hTop : X (k + 1 + 1) = X (k + 1) := hStep (k + 1) (le_refl (k + 1))
      exact hTop.trans (ih (fun m hm => hStep m (Nat.le_succ_of_le hm)))

/-- Proof of Proposition 4.7 (`closed-formula-for-Hopf-pairing:prop`). -/
theorem prop_4_7 : Prop_4_7_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hVV hNegut n
  -- [PDA Step 1] Reference Theorem 4.6 shuffle realisation and prove reversibility of gamma_i^{n_i} rescaling.
  have _hShuf := thm_4_6 Q F EndAlg NilpEndAlg pkg hVV hNegut
  have hRescale :
      ∀ gamma : Q.V → F, (∀ i : Q.V, gamma i ≠ 0) →
        (∏ i : Q.V, (gamma i) ^ (n i)) ≠ 0 ∧
        ∀ drinfeldVal : F,
          (∏ i : Q.V, (gamma i) ^ (n i)) *
            ((∏ i : Q.V, (gamma i) ^ (-(n i : ℤ))) * drinfeldVal) = drinfeldVal := by
    intro gamma hGamma
    have hProdNe : (∏ i : Q.V, (gamma i) ^ (n i)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact pow_ne_zero (n i) (hGamma i)
    refine ⟨hProdNe, fun drinfeldVal => ?_⟩
    rw [← mul_assoc]
    have hCancel :
        (∏ i : Q.V, (gamma i) ^ (n i)) * (∏ i : Q.V, (gamma i) ^ (-(n i : ℤ))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro i _
      rw [zpow_neg, zpow_natCast]
      exact mul_inv_cancel₀ (pow_ne_zero (n i) (hGamma i))
    rw [hCancel, one_mul]
  -- [PDA Step 2] Apply Lemma 4.8 contour-sweeping invariance on word generators and extend by F-linearity.
  refine ⟨hRescale, ?_⟩
  intro GSpace _ _ N contourStep resPairWithF closedProfileSum Words hSpan hInit hSweep hZero g
  have hWordsEq : ∀ w ∈ Words, resPairWithF w = closedProfileSum w := by
    intro w hw
    have hChain : contourStep (N + 1) w = contourStep 0 w :=
      (lem_4_8 Q n).2.2 N (fun m => contourStep m w) (hSweep w hw)
    exact (hInit w hw).trans (hChain.trans (hZero w hw))
  have hEqLocus : (⊤ : Submodule F GSpace) ≤ LinearMap.eqLocus resPairWithF closedProfileSum := by
    rw [← hSpan, Submodule.span_le]
    exact hWordsEq
  exact hEqLocus trivial

/-- Proof of Lemma 4.9 (`nonzero-pairing-result:lem`). -/
theorem lem_4_9 : Lem_4_9_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hVV hNegut n
  -- [PDA Step 1] Prove parameter involution q / (q / t_e) = t_e and real string-factor positivity c_d(q) > 0.
  have hInv : ∀ (q te : F), q ≠ 0 → te ≠ 0 → q / (q / te) = te := by
    intro q te hq hte
    field_simp
  have hStringPos :
      ∀ (q : ℝ) (d : ℕ), 0 < q → q < 1 → 1 ≤ d → 0 < (1 - q) ^ d / (1 - q ^ d) := by
    intro q d hq0 hq1 hd
    have hNum : 0 < (1 - q) ^ d := pow_pos (by linarith) d
    have hPowLt : q ^ d < 1 := pow_lt_one₀ (le_of_lt hq0) hq1 (Nat.ne_of_gt hd)
    exact div_pos hNum (by linarith)
  -- [PDA Step 2] Combine singleton-profile strict real positivity with Proposition 4.7 gamma-rescaling.
  refine ⟨hInv, hStringPos, ?_⟩
  intro Prof _ _ lam0 wgt torusL2 Rspec specHom resVal gamma hNonneg hWgt0 hL20 hSpecEq hGamma
  have hLam0Pos : 0 < wgt lam0 * torusL2 lam0 := mul_pos hWgt0 hL20
  have hSumPos : 0 < ∑ p : Prof, wgt p * torusL2 p := by
    have hLeSum : wgt lam0 * torusL2 lam0 ≤ ∑ p : Prof, wgt p * torusL2 p :=
      Finset.single_le_sum (fun p _ => hNonneg p) (Finset.mem_univ lam0)
    linarith
  have hResNe : (resVal : F) ≠ 0 := by
    intro hZero
    have hSubZero : resVal = 0 := Subtype.ext hZero
    rw [hSubZero, map_zero] at hSpecEq
    linarith
  have hGammaProdNe : (∏ i : Q.V, (gamma i) ^ (n i)) ≠ 0 :=
    ((prop_4_7 Q F EndAlg NilpEndAlg pkg hVV hNegut n).1 gamma hGamma).1
  exact ⟨hResNe, mul_ne_zero hGammaProdNe hResNe⟩

/-- Proof of Proposition 4.12 (`Drinfeld-pairing-to-slope-subalgebra:prop`). -/
theorem prop_4_12 : Prop_4_12_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ _pkg _hNegut BPos BNeg _ _ _ _ _ _ pair hLeft hRight
  -- [PDA Step 1] Prove injectivity of pair and pair.flip, deduce finrank BPos = finrank BNeg, and conclude bijectivity.
  have hInjPair : Function.Injective pair := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    exact hLeft x (fun y => DFunLike.congr_fun hx y)
  have hInjFlip : Function.Injective pair.flip := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    exact hRight y (fun x => DFunLike.congr_fun hy x)
  have hLe1 : Module.finrank F BPos ≤ Module.finrank F BNeg := by
    calc
      Module.finrank F BPos ≤ Module.finrank F (BNeg →ₗ[F] F) :=
        LinearMap.finrank_le_finrank_of_injective hInjPair
      _ = Module.finrank F BNeg := finrank_dual_eq_self F BNeg
  have hLe2 : Module.finrank F BNeg ≤ Module.finrank F BPos := by
    calc
      Module.finrank F BNeg ≤ Module.finrank F (BPos →ₗ[F] F) :=
        LinearMap.finrank_le_finrank_of_injective hInjFlip
      _ = Module.finrank F BPos := finrank_dual_eq_self F BPos
  have hRankEq : Module.finrank F BPos = Module.finrank F BNeg := le_antisymm hLe1 hLe2
  have hRankDual : Module.finrank F BPos = Module.finrank F (BNeg →ₗ[F] F) :=
    hRankEq.trans (finrank_dual_eq_self F BNeg).symm
  have hBij : Function.Bijective pair :=
    ⟨hInjPair, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRankDual).mp hInjPair⟩
  -- [PDA Step 2] Prove Hopf-adjointness annihilator characterization of reduced coproduct vanishing.
  refine ⟨⟨hBij, hRankEq⟩, ?_⟩
  intro TensorPos TensorNeg _ _ _ _ pairTensor deltaRed mulNegSpan hTensorLeft _hSurjMul hAdj e
  constructor
  · intro hAnn
    apply hTensorLeft
    intro u
    rw [hAdj e u]
    exact hAnn u
  · intro hZero u
    rw [← hAdj e u, hZero, map_zero, LinearMap.zero_apply]

/-- Proof of Theorem 4.13 (`Main-theorem-on-slope-factorisation:Theorem`). -/
theorem thm_4_13 : Thm_4_13_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut m
  -- [PDA Step 1] Reference Proposition 4.12 slope Drinfeld pairing nondegeneracy and extract localised slope generation.
  have _hPairRef := @prop_4_12 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut
  have hPos := hNegut.loc_slope_gen_pos m
  have hNeg := hNegut.loc_slope_gen_neg m
  -- [PDA Step 2] Combine positive and negative localised slope generation with triangular generation of A_Q^{ext}.
  have hExt :
      (⨆ r : ℝ, pkg.bSlopePosLoc (fun i => m i + r * stabilityTheta Q i)) ⊔
        pkg.aCartanExtLoc ⊔
        (⨆ r : ℝ, pkg.bSlopeNegLoc (fun i => m i + r * stabilityTheta Q i)) = pkg.aExt := by
    rw [hPos, hNeg]
    exact hNegut.ext_double_triangular_gen
  exact ⟨hPos, hNeg, hExt⟩

/-- Proof of Lemma 4.11 (`L2097–L2099`). -/
theorem lem_4_11 : Lem_4_11_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hPT hZZ hVV hNegut m n
  -- [PDA Step 1] Reference Proposition 4.4, Theorem 4.6, and Theorem 4.13 and prove supremum degree bound.
  have _hProp44 := prop_4_4 Q F EndAlg NilpEndAlg pkg hPT hZZ m n
  have _hThm46 := thm_4_6 Q F EndAlg NilpEndAlg pkg hVV hNegut
  have _hThm413 := thm_4_13 Q F EndAlg NilpEndAlg pkg hNegut m
  have hSupBound :
      ∀ (finDeg : DimVec Q → Finset ℤ) (hNe : ∀ k : DimVec Q, (finDeg k).Nonempty),
        Defn42SlopeFiltration Q m n (fun k => (finDeg k : Set ℤ)) →
        Defn410ShuffleSlopeBound Q m n true
          (fun k => (((finDeg k).sup' (hNe k) (fun d : ℤ => d) : ℤ) : ℝ)) := by
    intro finDeg hNe hFilt
    refine ⟨fun k hk => ?_⟩
    simp only [↓reduceIte]
    have hMem : (finDeg k).sup' (hNe k) (fun d : ℤ => d) ∈ (finDeg k : Set ℤ) :=
      sup'_mem_finset_int (finDeg k) (hNe k)
    exact hFilt k hk _ hMem
  -- [PDA Step 2] Prove slope monotonicity r <= m preserves Defn410ShuffleSlopeBound.
  refine ⟨hSupBound, ?_⟩
  intro r scalingDeg hLe hBoundR
  refine ⟨fun k hk => ?_⟩
  simp only [↓reduceIte]
  have hRk := hBoundR.bound_holds k hk
  simp only [↓reduceIte] at hRk
  have hDotLe : dotI r k.toReal ≤ dotI m k.toReal := by
    unfold dotI DimVec.toReal
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hLe i) (Nat.cast_nonneg (k i))
  linarith

/-- Proof of Lemma 4.15 (`L2365–L2367`). -/
theorem lem_4_15 : Lem_4_15_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hVV hNegut m n
  -- [PDA Step 1] Reference Lemma 4.9 and Proposition 4.12 and verify degree-interval reflection under J.
  have _hLem49 := lem_4_9 Q F EndAlg NilpEndAlg pkg hVV hNegut n
  have _hProp412 := @prop_4_12 Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hNegut
  have hReflect :
      ∀ (k : DimVec Q) (d : ℝ),
        (dotI m k.toReal - arrowForm k.toReal (dimSub n k) ≤ d ∧
         d ≤ dotI m k.toReal + arrowForm (dimSub n k) k.toReal) ↔
        (-(dotI m k.toReal) - arrowForm k.toReal (dimSub n k) ≤
          arrowForm (dimSub n k) k.toReal - arrowForm k.toReal (dimSub n k) - d ∧
         arrowForm (dimSub n k) k.toReal - arrowForm k.toReal (dimSub n k) - d ≤
          -(dotI m k.toReal) + arrowForm (dimSub n k) k.toReal) := by
    intro k d
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  -- [PDA Step 2] Deduce left- and right-nondegeneracy on DPos x DNeg from <F, J(F)> != 0 and J(DPos) = DNeg.
  refine ⟨hReflect, ?_⟩
  intro BPos BNeg _ _ _ _ pair DPos DNeg Jmap hJ0 hMap hSelfPair
  constructor
  · intro x hx hOrth
    by_contra hxNe
    exact hSelfPair x hxNe (hOrth (Jmap x) ((hMap x).mp hx))
  · intro y hy hOrth
    let x : BPos := Jmap.symm y
    have hxMem : x ∈ DPos := (hMap x).mpr (by simpa [x] using hy)
    have hxZero : x = 0 := by
      by_contra hxNe
      have hPairZero : pair x (Jmap x) = 0 := by
        simpa [x] using hOrth x hxMem
      exact hSelfPair x hxNe hPairZero
    calc
      y = Jmap x := (Jmap.apply_symm_apply y).symm
      _ = Jmap 0 := by rw [hxZero]
      _ = 0 := hJ0

/-- Proof of Theorem 4.14 (`primitivity:Theorem`). -/
theorem thm_4_14 : Thm_4_14_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg hVV hNegut
  -- [PDA Step 1] Reference Lemma 4.15 and apply Proposition 4.12 on (DPos, DNeg) to prove BPos = PrimPos (+) DPos.
  have _hLem415 := lem_4_15 Q F EndAlg NilpEndAlg pkg hVV hNegut
  have hDirectSum :
      ∀ (BPos BNeg : Type) [AddCommGroup BPos] [Module F BPos]
        [AddCommGroup BNeg] [Module F BNeg]
        (pair : BPos →ₗ[F] BNeg →ₗ[F] F)
        (DPos : Submodule F BPos) (DNeg : Submodule F BNeg)
        [Module.Finite F DPos] [Module.Finite F DNeg],
        (∀ x ∈ DPos, (∀ y ∈ DNeg, pair x y = 0) → x = 0) →
        (∀ y ∈ DNeg, (∀ x ∈ DPos, pair x y = 0) → y = 0) →
        let PrimPos : Submodule F BPos := ⨅ y : DNeg, LinearMap.ker (pair.flip y.1)
        PrimPos ⊓ DPos = ⊥ ∧ PrimPos ⊔ DPos = ⊤ := by
    intro BPos BNeg _ _ _ _ pair DPos DNeg _ _ hLeftD hRightD PrimPos
    let res : BPos →ₗ[F] (DNeg →ₗ[F] F) :=
      { toFun := fun x => (pair x).comp DNeg.subtype
        map_add' := fun x1 x2 => by ext y; simp
        map_smul' := fun c x => by ext y; simp }
    have hKerRes : ∀ x : BPos, x ∈ PrimPos ↔ res x = 0 := by
      intro x
      simp only [PrimPos, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.flip_apply]
      constructor
      · intro h; ext y; exact h y
      · intro h y; exact DFunLike.congr_fun h y
    have hDisj : PrimPos ⊓ DPos = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x ⟨hxP, hxD⟩
      have hRes0 : res x = 0 := (hKerRes x).mp hxP
      exact hLeftD x hxD (fun y hy => DFunLike.congr_fun hRes0 ⟨y, hy⟩)
    let pairD : DPos →ₗ[F] DNeg →ₗ[F] F := res.comp DPos.subtype
    have hBijD : Function.Bijective pairD :=
      ((prop_4_12 Q F EndAlg NilpEndAlg pkg hNegut DPos DNeg pairD
        (fun x hx => Subtype.ext (hLeftD x.1 x.2 (fun y hy => hx ⟨y, hy⟩)))
        (fun y hy => Subtype.ext (hRightD y.1 y.2 (fun x hx => hy ⟨x, hx⟩)))).1).1
    have hSpan : PrimPos ⊔ DPos = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro x
      rcases hBijD.2 (res x) with ⟨d, hd⟩
      have hSubMem : x - d.1 ∈ PrimPos := by
        rw [hKerRes, map_sub]
        change res x - pairD d = 0
        rw [hd, sub_self]
      have hSum : x = (x - d.1) + d.1 := (sub_add_cancel x d.1).symm
      rw [hSum]
      exact Submodule.add_mem_sup hSubMem d.2
    exact ⟨hDisj, hSpan⟩
  -- [PDA Step 2] Prove inductive generation by primitive elements across total horizontal degree |n|.
  refine ⟨hDirectSum, ?_⟩
  intro Alg _ _ piece prim hZeroPiece hDecomp
  let S : Subalgebra F Alg :=
    Algebra.adjoin F (⋃ (m : DimVec Q) (_ : m ≠ fun _ => 0), prim m)
  have hByTotal : ∀ (M : ℕ) (n : DimVec Q), n.totalDim ≤ M → ∀ x ∈ piece n, x ∈ S := by
    intro M
    induction M with
    | zero =>
      intro n hn0 x hx
      have hEqZero : n = fun _ => 0 := by
        ext i
        have hi : n i ≤ n.totalDim :=
          Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
        omega
      subst hEqZero
      exact (bot_le : (⊥ : Subalgebra F Alg) ≤ S) (hZeroPiece x hx)
    | succ k ih =>
      intro n hnLe x hx
      by_cases hnZero : n = fun _ => 0
      · subst hnZero
        exact (bot_le : (⊥ : Subalgebra F Alg) ≤ S) (hZeroPiece x hx)
      · have hMemSpan := hDecomp n hnZero x hx
        have hSub :
            prim n ∪
              {z : Alg | ∃ (a b : DimVec Q),
                dimAdd a b = n ∧ a.totalDim < n.totalDim ∧ b.totalDim < n.totalDim ∧
                ∃ u ∈ piece a, ∃ v ∈ piece b, z = u * v} ⊆ (S : Set Alg) := by
          intro z hz
          rcases hz with hzPrim | ⟨a, b, _, haLt, hbLt, u, hu, v, hv, rfl⟩
          · apply Algebra.subset_adjoin
            exact Set.mem_iUnion₂.mpr ⟨n, hnZero, hzPrim⟩
          · have huS : u ∈ S := ih a (by omega) u hu
            have hvS : v ∈ S := ih b (by omega) v hv
            exact S.mul_mem huS hvS
        have hSpanLe :
            Submodule.span F
              (prim n ∪
                {z : Alg | ∃ (a b : DimVec Q),
                  dimAdd a b = n ∧ a.totalDim < n.totalDim ∧ b.totalDim < n.totalDim ∧
                  ∃ u ∈ piece a, ∃ v ∈ piece b, z = u * v}) ≤ S.toSubmodule :=
          Submodule.span_le.mpr hSub
        exact hSpanLe hMemSpan
  intro n x hx
  exact hByTotal n.totalDim n (le_refl _) x hx

/-- Proof of Lemma 4.17 (`generic-path-slope-factorization:label`). -/
theorem lem_4_17 : Lem_4_17_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg _hZZ thetaNat m hThetaPos hLinInd t n n' d d' hnPos hn'Pos hDotN hDotN'
  -- [PDA Step 1] Eliminate t between (m + t theta) . n = d and (m + t theta) . n' = d' and invoke Q-linear independence.
  let A : ℕ := ∑ i : Q.V, thetaNat i * n i
  let B : ℕ := ∑ i : Q.V, thetaNat i * n' i
  have hAPos : 0 < A := by
    rcases hnPos with ⟨i0, hi0⟩
    have hTerm : 0 < thetaNat i0 * n i0 := Nat.mul_pos (hThetaPos i0) hi0
    have hLe : thetaNat i0 * n i0 ≤ A :=
      Finset.single_le_sum (f := fun j => thetaNat j * n j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i0)
    omega
  have hBPos : 0 < B := by
    rcases hn'Pos with ⟨i0, hi0⟩
    have hTerm : 0 < thetaNat i0 * n' i0 := Nat.mul_pos (hThetaPos i0) hi0
    have hLe : thetaNat i0 * n' i0 ≤ B :=
      Finset.single_le_sum (f := fun j => thetaNat j * n' j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i0)
    omega
  have hExpandN :
      dotI m n.toReal + t * (A : ℝ) = (d : ℝ) := by
    have hEq : dotI (fun i => m i + t * (thetaNat i : ℝ)) n.toReal =
        dotI m n.toReal + t * (A : ℝ) := by
      unfold dotI DimVec.toReal
      dsimp [A]
      push_cast
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    linarith
  have hExpandN' :
      dotI m n'.toReal + t * (B : ℝ) = (d' : ℝ) := by
    have hEq : dotI (fun i => m i + t * (thetaNat i : ℝ)) n'.toReal =
        dotI m n'.toReal + t * (B : ℝ) := by
      unfold dotI DimVec.toReal
      dsimp [B]
      push_cast
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    linarith
  have hRel :
      (((A : ℤ) * d' - (B : ℤ) * d : ℤ) : ℝ) +
        (∑ i : Q.V, (((B : ℤ) * (n i : ℤ) - (A : ℤ) * (n' i : ℤ) : ℤ) : ℝ) * m i) = 0 := by
    have hComb : (B : ℝ) * (dotI m n.toReal + t * (A : ℝ)) -
        (A : ℝ) * (dotI m n'.toReal + t * (B : ℝ)) =
        (B : ℝ) * (d : ℝ) - (A : ℝ) * (d' : ℝ) := by
      rw [hExpandN, hExpandN']
    unfold dotI DimVec.toReal at hComb
    have hSum :
        (∑ i : Q.V, ((B : ℝ) * (n i : ℝ) - (A : ℝ) * (n' i : ℝ)) * m i) =
          (B : ℝ) * (∑ i : Q.V, m i * (n i : ℝ)) - (A : ℝ) * (∑ i : Q.V, m i * (n' i : ℝ)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    push_cast
    rw [hSum]
    linarith
  have hCoeffZero := (hLinInd ((A : ℤ) * d' - (B : ℤ) * d)
    (fun i => (B : ℤ) * (n i : ℤ) - (A : ℤ) * (n' i : ℤ)) hRel).2
  have hProp : ∀ j : Q.V, B * n j = A * n' j := by
    intro j
    have hj := hCoeffZero j
    omega
  -- [PDA Step 2] Extract primitive gcd-normalised direction alpha and verify Defn416RootSubalgebraAndGeneric.
  let g : ℕ := Finset.univ.gcd n
  let g' : ℕ := Finset.univ.gcd n'
  have hgPos : 0 < g := by
    rcases hnPos with ⟨i0, hi0⟩
    have hNe : g ≠ 0 := by
      intro hg0
      have hDvd : g ∣ n i0 := Finset.gcd_dvd (Finset.mem_univ i0)
      rw [hg0, zero_dvd_iff] at hDvd
      omega
    omega
  have hg'Pos : 0 < g' := by
    rcases hn'Pos with ⟨i0, hi0⟩
    have hNe : g' ≠ 0 := by
      intro hg0
      have hDvd : g' ∣ n' i0 := Finset.gcd_dvd (Finset.mem_univ i0)
      rw [hg0, zero_dvd_iff] at hDvd
      omega
    omega
  let alpha : DimVec Q := fun i => n i / g
  let alpha' : DimVec Q := fun i => n' i / g'
  have hnScale : n = scaleDimVec g alpha := by
    ext i
    exact (Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm
  have hn'Scale0 : n' = scaleDimVec g' alpha' := by
    ext i
    exact (Nat.mul_div_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm
  have hAlphaGcd : Finset.univ.gcd alpha = 1 := by
    have hMul : g * Finset.univ.gcd alpha = g := by
      calc
        g * Finset.univ.gcd alpha
          = normalize g * Finset.univ.gcd alpha := by rw [normalize_eq]
        _ = Finset.univ.gcd (fun i => g * alpha i) := (Finset.gcd_mul_left).symm
        _ = g := congr_arg Finset.univ.gcd hnScale.symm
    have hMul1 : g * Finset.univ.gcd alpha = g * 1 := by simpa using hMul
    exact Nat.eq_of_mul_eq_mul_left hgPos hMul1
  have hAlpha'Gcd : Finset.univ.gcd alpha' = 1 := by
    have hMul : g' * Finset.univ.gcd alpha' = g' := by
      calc
        g' * Finset.univ.gcd alpha'
          = normalize g' * Finset.univ.gcd alpha' := by rw [normalize_eq]
        _ = Finset.univ.gcd (fun i => g' * alpha' i) := (Finset.gcd_mul_left).symm
        _ = g' := congr_arg Finset.univ.gcd hn'Scale0.symm
    have hMul1 : g' * Finset.univ.gcd alpha' = g' * 1 := by simpa using hMul
    exact Nat.eq_of_mul_eq_mul_left hg'Pos hMul1
  have hAlphaEq : alpha = alpha' := by
    have hVecEq : (fun j : Q.V => (B * g) * alpha j) = (fun j : Q.V => (A * g') * alpha' j) := by
      ext j
      have hj := hProp j
      have hnJ : n j = g * alpha j := congr_fun hnScale j
      have hn'J : n' j = g' * alpha' j := congr_fun hn'Scale0 j
      rw [hnJ, hn'J] at hj
      linarith
    have hScalarEq : B * g = A * g' := by
      have hGcdEq := congr_arg (Finset.univ.gcd) hVecEq
      rw [Finset.gcd_mul_left, Finset.gcd_mul_left, hAlphaGcd, hAlpha'Gcd,
        normalize_eq, normalize_eq, mul_one, mul_one] at hGcdEq
      exact hGcdEq
    ext j
    have hj := congr_fun hVecEq j
    rw [← hScalarEq] at hj
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hBPos hgPos) hj
  have hPrim : IsPrimitiveDimVec alpha := by
    refine ⟨?_, hAlphaGcd⟩
    rcases hnPos with ⟨i0, hi0⟩
    refine ⟨i0, ?_⟩
    have hnI0 : n i0 = g * alpha i0 := congr_fun hnScale i0
    by_contra hNotPos
    have hZeroA : alpha i0 = 0 := by omega
    rw [hZeroA, mul_zero] at hnI0
    omega
  have hn'Scale : n' = scaleDimVec g' alpha := by
    rw [hAlphaEq]
    exact hn'Scale0
  refine ⟨hProp, ⟨alpha, g, g', hPrim, hgPos, hg'Pos, hnScale, hn'Scale, ?_⟩⟩
  refine
    { alpha_primitive := hPrim
      wall_integral_on_support := fun u hu => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact ⟨d, hDotN⟩
        · exact ⟨d', hDotN'⟩
      is_generic_support := fun u hu => by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl
        · exact ⟨g, hnScale⟩
        · exact ⟨g', hn'Scale⟩ }

/-- Proof of Theorem 4.20 (`general-integral-slope-factorisation:thm`). -/
theorem thm_4_20 : Thm_4_20_Spec := by
  intro Q F EndAlg NilpEndAlg _ _ _ _ _ pkg _hZZ _hNegut
  -- [PDA Step 1] Prove bounded-interval monotonicity along any catty-corner curve mu on [t1, t2].
  have hIntervalMono :
      ∀ (mu : ℝ → Q.V → ℝ) (t1 t2 t : ℝ) (n : DimVec Q) (degSet : DimVec Q → Set ℤ),
        Defn418CattyCornerCurve Q mu →
        t1 < t2 →
        t1 ≤ t → t ≤ t2 →
        Defn43IntegralSlopeSubalgebra Q (mu t) n degSet →
        Defn419SlopeIntervalSubmodule Q (mu t1) (mu t2) n degSet := by
    intro mu t1 t2 t n degSet hCurve ht12 ht1 ht2 hSlope
    refine ⟨fun i => hCurve.strictMono_coord i ht12, fun k hk d hd => ?_⟩
    obtain ⟨hLow, hHigh⟩ := hSlope k hk d hd
    have hDot1 : dotI (mu t1) k.toReal ≤ dotI (mu t) k.toReal := by
      unfold dotI DimVec.toReal
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right ((hCurve.strictMono_coord i).monotone ht1) (Nat.cast_nonneg _)
    have hDot2 : dotI (mu t) k.toReal ≤ dotI (mu t2) k.toReal := by
      unfold dotI DimVec.toReal
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right ((hCurve.strictMono_coord i).monotone ht2) (Nat.cast_nonneg _)
    exact ⟨by linarith, by linarith⟩
  -- [PDA Step 2] Deduce Mint = Ainterval from KTpt-direct-summand saturation inside AF.
  refine ⟨hIntervalMono, ?_⟩
  intro AF _ _ AZ Ainterval Mint CZ hSup hMintLe hIntLe hSpanEq hDisjSpan
  apply le_antisymm hMintLe
  intro x hxInt
  have hxAZ : x ∈ Mint ⊔ CZ := by
    rw [← hSup]
    exact hIntLe hxInt
  rcases Submodule.mem_sup.mp hxAZ with ⟨m0, hm0, c0, hc0, hSum⟩
  have hc0Int : c0 ∈ Ainterval := by
    have hEq : c0 = x - m0 := eq_sub_of_add_eq' hSum
    rw [hEq]
    exact Ainterval.sub_mem hxInt (hMintLe hm0)
  have hc0SpanM : c0 ∈ Submodule.span F (Mint : Set AF) := by
    rw [hSpanEq]
    exact Submodule.subset_span hc0Int
  have hc0SpanC : c0 ∈ Submodule.span F (CZ : Set AF) := Submodule.subset_span hc0
  have hc0Bot : c0 ∈ (⊥ : Submodule F AF) := by
    rw [← hDisjSpan]
    exact ⟨hc0SpanM, hc0SpanC⟩
  have hc0Zero : c0 = 0 := by simpa using hc0Bot
  rw [← hSum, hc0Zero, add_zero]
  exact hm0

end Paper.Proofs.Sec4
