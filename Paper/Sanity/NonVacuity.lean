import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec3
import Paper.Statements.Sec4
import Paper.Statements.Sec5
import Paper.Statements.Sec6
import Paper.Statements.Sec7
import Paper.Statements.Sec1

/-!
# Constructive Non-Vacuity Witnesses Across Sections 1 and 3–7 (Gate 3 Sanity Suite)

Constructs an explicit multi-loop, parallel-arrow quiver `twoVertexMultiLoopQuiver` (1 self-loop,
2 parallel forward arrows, 1 reverse arrow), rational parameters `q^{1/2} = 2 ∈ ℚˣ` and
`t_0 = 3, t_e = 5 ∈ ℚˣ` satisfying `1 - q^{k/2} ≠ 0` for all `k ∈ ℤ \ {0}`, a concrete
`MOQuantumLoopPackage` jointly inhabiting all 6 external literature structures, nonzero wheel-shuffle
polynomials in degree `(2, 1)`, nonzero orientation shift and framed cubic potential traces,
Crawley-Boevey framed window widths, and continuous catty-corner curves.
Zero `sorry`s, zero axioms beyond standard Lean kernel axioms.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec3
open Paper.Statements.Sec4
open Paper.Statements.Sec5
open Paper.Statements.Sec6
open Paper.Statements.Sec7
open Paper.Statements.Sec1

namespace Paper.Sanity

/-- Concrete 2-vertex multi-quiver `Q = (Bool, Fin 4)` explicitly exercising both self-loops
    and multiple parallel arrows (§1.1.2, §2.1):
    - edge `0`: self-loop `false → false`,
    - edges `1, 2`: two parallel arrows `false → true`,
    - edge `3`: reverse arrow `true → false`. -/
abbrev twoVertexMultiLoopQuiver : FiniteMultiQuiver where
  V := Bool
  E := Fin 4
  src := fun e => if e.val = 3 then true else false
  tgt := fun e => if e.val = 1 ∨ e.val = 2 then true else false
  instFintypeV := inferInstance
  instDecidableEqV := inferInstance
  instFintypeE := inferInstance
  instDecidableEqE := inferInstance

/-- Sample dimension vector `v = (2, 1)` (`v false = 2`, `v true = 1`). -/
abbrev sampleDimVec : DimVec twoVertexMultiLoopQuiver :=
  fun b => if b = true then 1 else 2

/-- Proof that `(1 : ℚ) - (2 : ℚ) ^ k ≠ 0` for every nonzero integer `k ∈ ℤ \ {0}`. -/
theorem one_sub_two_zpow_ne_zero (k : ℤ) (hk : k ≠ 0) : (1 : ℚ) - (2 : ℚ) ^ k ≠ 0 := by
  intro hEq
  have hPow : (2 : ℚ) ^ k = 1 := (sub_eq_zero.mp hEq).symm
  rcases lt_trichotomy k 0 with hLt | hZero | hGt
  · have hPosNat : ∃ m : ℕ, 0 < m ∧ -k = (m : ℤ) := by
      refine ⟨(-k).toNat, ?_, ?_⟩
      · omega
      · omega
    rcases hPosNat with ⟨m, hmPos, hmEq⟩
    have hInv : (2 : ℚ) ^ (-k) = 1 := by
      rw [zpow_neg, hPow, inv_one]
    rw [hmEq, zpow_natCast] at hInv
    have hGtOne : (1 : ℚ) < (2 : ℚ) ^ m := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hmPos)
    linarith
  · exact hk hZero
  · have hPosNat : ∃ m : ℕ, 0 < m ∧ k = (m : ℤ) := by
      refine ⟨k.toNat, ?_, ?_⟩
      · omega
      · omega
    rcases hPosNat with ⟨m, hmPos, hmEq⟩
    rw [hmEq, zpow_natCast] at hPow
    have hGtOne : (1 : ℚ) < (2 : ℚ) ^ m := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt hmPos)
    linarith

/-- Concrete `NormalisedEquivariantRingDatum` over `ℚ` with `q^{1/2} = 2`, `t_0 = 3`, `t_{1,2,3} = 5`. -/
def sampleRings : NormalisedEquivariantRingDatum twoVertexMultiLoopQuiver ℚ where
  qHalf := Units.mk0 (2 : ℚ) (by norm_num)
  tParam := fun e =>
    if e.val = 0 then Units.mk0 (3 : ℚ) (by norm_num) else Units.mk0 (5 : ℚ) (by norm_num)
  KTpt := ⊤
  KTptNor := ⊤
  kt_le_nor := le_rfl
  qHalf_mem := trivial
  qHalf_inv_mem := trivial
  tParam_mem := fun _ => trivial
  tParam_inv_mem := fun _ => trivial
  one_sub_qHalf_zpow_ne_zero := one_sub_two_zpow_ne_zero
  one_sub_qHalf_zpow_inv_mem := fun _ _ => trivial

/-- Explicit anti-isomorphism `ℚ ≃ₐ[ℚ] ℚᵐᵒᵖ`. -/
def ratOpAlgEquiv : ℚ ≃ₐ[ℚ] ℚᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  left_inv := MulOpposite.unop_op
  right_inv := MulOpposite.op_unop
  map_mul' := fun x y => by simp [mul_comm]
  map_add' := MulOpposite.op_add
  commutes' := fun _ => rfl

/-- Concrete `Defn52MOQuantumLoopGroup ℚ ℚ`. -/
def sampleMOLoc : Defn52MOQuantumLoopGroup ℚ ℚ where
  carrier := ⊤
  posHalf := ⊤
  cartanHalf := ⊤
  negHalf := ⊤
  pos_le := le_rfl
  cartan_le := le_rfl
  neg_le := le_rfl
  counit :=
    { toFun := fun x => x.1
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  antipodeOp :=
    { toFun := fun x => MulOpposite.op x
      map_one' := rfl
      map_mul' := fun x y => by
        apply MulOpposite.unop_injective
        ext
        exact mul_comm x.1 y.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

/-- Concrete `Defn54NormalisedWallSubalgebra` on `sampleRings`. -/
def sampleMOWall : Defn54NormalisedWallSubalgebra twoVertexMultiLoopQuiver ℚ ℚ sampleRings where
  wallInt := ⊤
  wallPosInt := ⊤
  wallCartanInt := ⊤
  wallNegInt := ⊤
  wallPosPiece := fun _ => ⊤
  wallNegPiece := fun _ => ⊤
  pos_le_wall := le_rfl
  cartan_le_wall := le_rfl
  neg_le_wall := le_rfl

/-- Concrete `Defn55IntegralMOQuantumLoopGroup` on `sampleRings`. -/
def sampleMOGlobalInt :
    Defn55IntegralMOQuantumLoopGroup twoVertexMultiLoopQuiver ℚ ℚ sampleRings where
  moInt := ⊤
  moPosInt := ⊤
  moCartanInt := ⊤
  moNegInt := ⊤
  pos_le_mo := le_rfl
  cartan_le_mo := le_rfl
  neg_le_mo := le_rfl

/-- Concrete `Defn518IntegralNilpotentMOQuantumLoopGroup` on `sampleRings`. -/
def sampleMONilpInt :
    Defn518IntegralNilpotentMOQuantumLoopGroup twoVertexMultiLoopQuiver ℚ ℚ sampleRings where
  nilpMoInt := ⊤
  nilpMoPosInt := ⊤
  nilpMoCartanInt := ⊤
  nilpMoNegInt := ⊤
  nilpWallInt := fun _ => ⊤
  nilpWallPosInt := fun _ => ⊤
  pos_le_nilpMo := le_rfl
  cartan_le_nilpMo := le_rfl
  neg_le_nilpMo := le_rfl
  wall_le_nilpMo := fun _ => le_rfl
  wallPos_le_nilpWall := fun _ => le_rfl

/-- Concrete `MOQuantumLoopPackage` over `twoVertexMultiLoopQuiver` and `𝔽 = ℚ`. -/
def samplePkg : MOQuantumLoopPackage twoVertexMultiLoopQuiver ℚ ℚ ℚ where
  rings := sampleRings
  aExt := ⊤
  aPosLoc := ⊤
  aCartanExtLoc := ⊤
  aNegLoc := ⊤
  aPos_le_ext := le_rfl
  aCartan_le_ext := le_rfl
  aNeg_le_ext := le_rfl
  aPosInt := ⊤
  aNegNilpOpInt := ⊤
  aPosNilpInt := ⊤
  bSlopeLoc := fun _ => ⊤
  bSlopePosLoc := fun _ => ⊤
  bSlopeNegLoc := fun _ => ⊤
  bSlopePosInt := fun _ => ⊤
  bSlopeNegInt := fun _ => ⊤
  bSlopeNilpPosInt := fun _ => ⊤
  bSlopePosInt_le := fun _ => le_rfl
  bSlopeNegInt_le := fun _ => le_rfl
  bSlopeNilpPosInt_le := fun _ => le_rfl
  moLoc := sampleMOLoc
  moWall := fun _ => sampleMOWall
  moGlobalInt := sampleMOGlobalInt
  moNilpInt := sampleMONilpInt
  sectorTranspose := ratOpAlgEquiv

/-- Helper: `Algebra.adjoin ℚ ((⊤ : Subalgebra sampleRings.KTpt ℚ) : Set ℚ) = ⊤`. -/
theorem adjoin_top_eq_top :
    Algebra.adjoin ℚ ((⊤ : Subalgebra sampleRings.KTpt ℚ) : Set ℚ) = (⊤ : Subalgebra ℚ ℚ) := by
  rw [eq_top_iff]
  intro x _
  exact Algebra.subset_adjoin trivial

/-- Joint inhabitance of all 6 external literature hypothesis structures on `samplePkg`. -/
theorem sample_zz26 : ZZ26KunnethAndSlopeLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg :=
  { preproj_kunneth_iso :=
      ⟨by
        intro _ _ _ _ _ _ _ _ _ _ _ ts
        exact ts.bijective,
       by
        intro _ _ _ _ _ _ f _ hf _ _ hxy
        exact Subtype.ext (hf hxy)⟩
    global_slope_gen_pos := fun _ => ciSup_const
    global_slope_gen_nilp := fun _ => ciSup_const
    global_slope_gen_neg := fun _ => ciSup_const }

theorem sample_vv22 : VV22KoszulThomasonLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg :=
  { nilp_loc_eq_preproj_loc := ⟨adjoin_top_eq_top, adjoin_top_eq_top⟩
    open_g0_restriction_surjective := by
      intro _ _ _ _ _ _ _ _ Z equiv
      exact equiv.surjective.comp (Submodule.mkQ_surjective Z) }

theorem sample_nak01 : Nak01QuiverVarietyLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg :=
  { transpose_preserves_kt_rings :=
      ⟨by
        change ((2 : ℚ) ≠ 0)
        norm_num,
       fun _ _ => trivial,
       fun _ _ => trivial⟩ }

theorem sample_negut : NegutShuffleAndDoubleKHALiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg :=
  { loc_slope_gen_pos := fun _ => ciSup_const
    loc_slope_gen_neg := fun _ => ciSup_const
    ext_double_triangular_gen := by simp [samplePkg] }

theorem sample_pt25 : PT25PadurariuHLSWindowLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg :=
  { single_wall_sod_pos_inclusion := fun _ _ => le_rfl }

theorem sample_os22 :
    OkounkovSmirnovStableEnvelopeLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg :=
  { mo_pos_gen_by_walls := fun _ => ciSup_const
    mo_neg_gen_by_walls := fun _ => ciSup_const
    mo_nilp_pos_gen_by_walls := fun _ => ciSup_const
    mo_loc_from_int := ⟨adjoin_top_eq_top, adjoin_top_eq_top, by simp [samplePkg, sampleMOLoc]⟩ }

/-- Concrete rank-2 `QuiverPerfectPairingDatum` over `ℚ` on `(Fin 2 → ℚ)`. -/
noncomputable def sampleRank2Pairing :
    QuiverPerfectPairingDatum ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) where
  rank := 2
  basisM := Pi.basisFun ℚ (Fin 2)
  basisL := Pi.basisFun ℚ (Fin 2)
  pairing :=
    { toFun := fun f =>
        { toFun := fun g => ∑ i : Fin 2, f i * g i
          map_add' := fun g1 g2 => by simp [Fin.sum_univ_two, mul_add]; ring
          map_smul' := fun c g => by simp [Fin.sum_univ_two]; ring }
      map_add' := fun f1 f2 => by
        ext g
        simp [Fin.sum_univ_two, add_mul]
        ring
      map_smul' := fun c f => by
        ext g
        simp [Fin.sum_univ_two]
        ring }
  orthonormal := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [Pi.basisFun_apply, Fin.sum_univ_two]

/-- Concrete `(1, 1)` framed cubic potential representation with nonzero trace `traceWf = 1 ≠ 0`. -/
def sampleFramedRep :
    Defn35FramedCubicPotential twoVertexMultiLoopQuiver (fun _ => 1) (fun _ => 1) ℚ where
  X := fun _ => 0
  Y := fun _ => 0
  omega := fun b => if b = false then 1 else 0
  A := fun _ => 1
  B := fun b => if b = false then 1 else 0

/-- Gate 3 Non-Vacuity Witness for Section 3:
    multi-loop parallel-arrow quiver (`#_{false, false} = 1`, `#_{false, true} = 2`, `#_{true, false} = 1`),
    rank-2 perfect pairing, nonzero framed cubic potential trace (`traceWf = 1 ≠ 0`), and all 6
    literature bundles jointly inhabited. -/
theorem nonvacuity_sec3_kha_and_quiver :
    twoVertexMultiLoopQuiver.arrowCount false false = 1 ∧
    twoVertexMultiLoopQuiver.arrowCount false true = 2 ∧
    twoVertexMultiLoopQuiver.arrowCount true false = 1 ∧
    sampleRank2Pairing.rank = 2 ∧
    sampleFramedRep.traceWf = 1 ∧
    ZZ26KunnethAndSlopeLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg ∧
    VV22KoszulThomasonLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg ∧
    Nak01QuiverVarietyLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg := by
  refine ⟨by decide, by decide, by decide, rfl, ?_, sample_zz26, sample_vv22, sample_nak01⟩
  simp [Defn35FramedCubicPotential.traceWf, sampleFramedRep, Matrix.trace]

/-- Explicit nonzero wheel-shuffle polynomial in degree `sampleDimVec = (2, 1)` at `q = 4`:
    `F(z) = (z_{false, 0} - 4 z_{false, 1}) (z_{false, 1} - 4 z_{false, 0})`. -/
def sampleWheelEval (z : GaugeIndex twoVertexMultiLoopQuiver sampleDimVec → ℚ) : ℚ :=
  (z ⟨false, 0⟩ - (4 : ℚ) * z ⟨false, 1⟩) *
  (z ⟨false, 1⟩ - (4 : ℚ) * z ⟨false, 0⟩)

/-- Proof that `sampleWheelEval` satisfies `Defn45WheelShuffleAlgebra` on `twoVertexMultiLoopQuiver`
    in degree `(2, 1)` AND evaluates to `9 ≠ 0` at `z ≡ 1`. -/
theorem sampleWheelEval_valid :
    Defn45WheelShuffleAlgebra twoVertexMultiLoopQuiver sampleDimVec (4 : ℚ)
      (fun e => (sampleRings.tParam e : ℚ)) sampleWheelEval ∧
    sampleWheelEval (fun _ => 1) = 9 := by
  refine ⟨?_, by norm_num [sampleWheelEval]⟩
  refine
    { color_symm := ?_
      wheel_first := ?_
      wheel_second := ?_ }
  · intro sigma z
    dsimp [sampleWheelEval]
    have hNe : sigma false 0 ≠ sigma false 1 := (sigma false).injective.ne (by decide)
    generalize h0 : sigma false 0 = s0 at hNe ⊢
    generalize h1 : sigma false 1 = s1 at hNe ⊢
    fin_cases s0 <;> fin_cases s1
    · exact False.elim (hNe rfl)
    · rfl
    · exact mul_comm _ _
    · exact False.elim (hNe rfl)
  · intro e a c _ z hNe _ _ _ hq
    fin_cases e
    · dsimp [twoVertexMultiLoopQuiver, sampleDimVec] at a c hNe hq
      fin_cases a <;> fin_cases c
      · exact False.elim (hNe rfl)
      · dsimp at hq
        change (z ⟨false, 0⟩ - 4 * z ⟨false, 1⟩) * (z ⟨false, 1⟩ - 4 * z ⟨false, 0⟩) = 0
        rw [hq]; ring
      · dsimp at hq
        change (z ⟨false, 0⟩ - 4 * z ⟨false, 1⟩) * (z ⟨false, 1⟩ - 4 * z ⟨false, 0⟩) = 0
        rw [hq]; ring
      · exact False.elim (hNe rfl)
    · dsimp [twoVertexMultiLoopQuiver, sampleDimVec] at a c hNe hq
      fin_cases a <;> fin_cases c
      · exact False.elim (hNe rfl)
      · dsimp at hq
        change (z ⟨false, 0⟩ - 4 * z ⟨false, 1⟩) * (z ⟨false, 1⟩ - 4 * z ⟨false, 0⟩) = 0
        rw [hq]; ring
      · dsimp at hq
        change (z ⟨false, 0⟩ - 4 * z ⟨false, 1⟩) * (z ⟨false, 1⟩ - 4 * z ⟨false, 0⟩) = 0
        rw [hq]; ring
      · exact False.elim (hNe rfl)
    · dsimp [twoVertexMultiLoopQuiver, sampleDimVec] at a c hNe hq
      fin_cases a <;> fin_cases c
      · exact False.elim (hNe rfl)
      · dsimp at hq
        change (z ⟨false, 0⟩ - 4 * z ⟨false, 1⟩) * (z ⟨false, 1⟩ - 4 * z ⟨false, 0⟩) = 0
        rw [hq]; ring
      · dsimp at hq
        change (z ⟨false, 0⟩ - 4 * z ⟨false, 1⟩) * (z ⟨false, 1⟩ - 4 * z ⟨false, 0⟩) = 0
        rw [hq]; ring
      · exact False.elim (hNe rfl)
    · dsimp [twoVertexMultiLoopQuiver, sampleDimVec] at a c hNe
      exact False.elim (hNe (Subsingleton.elim a c))
  · intro e a c _ z hNe _ _ _ hq
    fin_cases e
    · dsimp [twoVertexMultiLoopQuiver, sampleDimVec] at a c hNe hq
      fin_cases a <;> fin_cases c
      · exact False.elim (hNe rfl)
      · dsimp at hq
        change (z ⟨false, 0⟩ - 4 * z ⟨false, 1⟩) * (z ⟨false, 1⟩ - 4 * z ⟨false, 0⟩) = 0
        rw [hq]; ring
      · dsimp at hq
        change (z ⟨false, 0⟩ - 4 * z ⟨false, 1⟩) * (z ⟨false, 1⟩ - 4 * z ⟨false, 0⟩) = 0
        rw [hq]; ring
      · exact False.elim (hNe rfl)
    · dsimp [twoVertexMultiLoopQuiver, sampleDimVec] at a c hNe
      exact False.elim (hNe (Subsingleton.elim a c))
    · dsimp [twoVertexMultiLoopQuiver, sampleDimVec] at a c hNe
      exact False.elim (hNe (Subsingleton.elim a c))
    · dsimp [twoVertexMultiLoopQuiver, sampleDimVec] at a c hNe hq
      fin_cases a <;> fin_cases c
      · exact False.elim (hNe rfl)
      · dsimp at hq
        change (z ⟨false, 0⟩ - 4 * z ⟨false, 1⟩) * (z ⟨false, 1⟩ - 4 * z ⟨false, 0⟩) = 0
        rw [hq]; ring
      · dsimp at hq
        change (z ⟨false, 0⟩ - 4 * z ⟨false, 1⟩) * (z ⟨false, 1⟩ - 4 * z ⟨false, 0⟩) = 0
        rw [hq]; ring
      · exact False.elim (hNe rfl)

/-- Explicit continuous catty-corner curve `μ(t) = (t, t + 1)` on `twoVertexMultiLoopQuiver`. -/
def sampleCattyCorner (t : ℝ) : twoVertexMultiLoopQuiver.V → ℝ :=
  fun b => if b = true then t + 1 else t

/-- Gate 3 Non-Vacuity Witness for Section 4:
    nonzero orientation shift `δ(v)_{false} = -1/2 ≠ 0`, nonzero wheel-shuffle polynomial in degree `(2, 1)`,
    nonzero loop-Euler character, primitive dimension vector `gcd(2, 1) = 1`, and continuous catty-corner curve. -/
theorem nonvacuity_sec4_shuffle_and_slope :
    orientationShift twoVertexMultiLoopQuiver sampleDimVec false = -(1 / (2 : ℝ)) ∧
    sampleWheelEval (fun _ => 1) = 9 ∧
    Defn45WheelShuffleAlgebra twoVertexMultiLoopQuiver sampleDimVec (4 : ℚ)
      (fun e => (sampleRings.tParam e : ℚ)) sampleWheelEval ∧
    loopEulerFactor (4 : ℚ) (fun e => (sampleRings.tParam e : ℚ)) sampleDimVec ≠ 0 ∧
    IsPrimitiveDimVec sampleDimVec ∧
    Defn418CattyCornerCurve twoVertexMultiLoopQuiver sampleCattyCorner := by
  refine ⟨?_, sampleWheelEval_valid.2, sampleWheelEval_valid.1, ?_, ?_, ?_⟩
  · have h0 : twoVertexMultiLoopQuiver.arrowCount false false = 1 := by decide
    have h1 : twoVertexMultiLoopQuiver.arrowCount false true = 2 := by decide
    have h2 : twoVertexMultiLoopQuiver.arrowCount true false = 1 := by decide
    simp [orientationShift, sampleDimVec, h0, h1, h2]
    norm_num
  · unfold loopEulerFactor
    rw [Finset.prod_ne_zero_iff]
    intro b _
    apply pow_ne_zero
    rw [Finset.prod_ne_zero_iff]
    intro e he
    fin_cases e
    · simp [sampleRings] at he ⊢; norm_num
    · simp at he
    · simp at he
    · simp at he
  · refine ⟨⟨false, by decide⟩, ?_⟩
    have hUniv : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [hUniv, Finset.gcd_insert, Finset.gcd_singleton]
    rfl
  · refine
      { continuous_coord := fun b => by
          cases b <;> dsimp [sampleCattyCorner]
          · exact continuous_id
          · exact continuous_id.add continuous_const
        strictMono_coord := fun b => by
          cases b <;> intro x y hxy <;> dsimp [sampleCattyCorner] <;> linarith
        tendsto_atTop := fun b => by
          cases b <;> dsimp [sampleCattyCorner]
          · exact Filter.tendsto_id
          · exact Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id
        tendsto_atBot := fun b => by
          cases b <;> dsimp [sampleCattyCorner]
          · exact Filter.tendsto_id
          · exact Filter.tendsto_atBot_add_const_right Filter.atBot 1 Filter.tendsto_id }

/-- Gate 3 Non-Vacuity Witness for Section 5:
    nontrivial Kähler wall `w_{(2, 1), -3}` hit at `m = (1, 1)` and avoided at `m' = (2, 1)`,
    nonzero YBE recursion scalar `1 - q^{-|v|} = 63/64 ≠ 0` at `v = (2, 1)` (`q = 4`),
    anti-multiplicative transpose `ratOpAlgEquiv`, and `OkounkovSmirnovStableEnvelopeLiterature`. -/
theorem nonvacuity_sec5_stable_envelopes_and_mo :
    (fun _ : Bool => (1 : ℝ)) ∈ wallHyperplane sampleDimVec (-3 : ℤ) ∧
    (fun b : Bool => if b = true then (1 : ℝ) else 2) ∉ wallHyperplane sampleDimVec (-3 : ℤ) ∧
    (1 : ℚ) - (samplePkg.rings.qHalf : ℚ) ^ (-2 * (sampleDimVec.totalDim : ℤ)) = 63 / 64 ∧
    Function.Bijective samplePkg.sectorTranspose ∧
    OkounkovSmirnovStableEnvelopeLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg := by
  refine ⟨?_, ?_, ?_, ratOpAlgEquiv.bijective, sample_os22⟩
  · simp [wallHyperplane, dotI, sampleDimVec, DimVec.toReal]
    norm_num
  · simp [wallHyperplane, dotI, sampleDimVec, DimVec.toReal]
    norm_num
  · have hTot : sampleDimVec.totalDim = 3 := by decide
    rw [hTot]
    change (1 : ℚ) - (2 : ℚ) ^ (-6 : ℤ) = 63 / 64
    norm_num

/-- Gate 3 Non-Vacuity Witness for Section 6:
    concrete positive and negative `Defn410ShuffleSlopeBound` witnesses on `sampleDimVec = (2, 1)`,
    nonzero primitive quantum-integer factor `q^{v · w_aux / 2} - q^{-v · w_aux / 2} = 63 / 8 ≠ 0`,
    and `NegutShuffleAndDoubleKHALiterature`. -/
theorem nonvacuity_sec6_degree_bounds_and_hopf :
    Defn410ShuffleSlopeBound twoVertexMultiLoopQuiver (fun _ => 1) sampleDimVec true
      (fun k => dotI (fun _ => 1) k.toReal) ∧
    Defn410ShuffleSlopeBound twoVertexMultiLoopQuiver (fun _ => 1) sampleDimVec false
      (fun k => -dotI (fun _ => 1) k.toReal) ∧
    ((samplePkg.rings.qHalf : ℚ) ^ (dotInt sampleDimVec.toInt (fun _ => 1)) -
      (samplePkg.rings.qHalf : ℚ) ^ (-(dotInt sampleDimVec.toInt (fun _ => 1)))) = 63 / 8 ∧
    NegutShuffleAndDoubleKHALiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg := by
  have hArrowNonneg : ∀ k : DimVec twoVertexMultiLoopQuiver, dimLe k sampleDimVec →
      0 ≤ arrowForm (dimSub sampleDimVec k) k.toReal ∧
      0 ≤ arrowForm k.toReal (dimSub sampleDimVec k) := by
    intro k hk
    constructor
    · apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg
      · apply mul_nonneg
        · dsimp [dimSub]; exact sub_nonneg.mpr (Nat.cast_le.mpr (hk i))
        · dsimp [DimVec.toReal]; positivity
      · positivity
    · apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      apply mul_nonneg
      · apply mul_nonneg
        · dsimp [DimVec.toReal]; positivity
        · dsimp [dimSub]; exact sub_nonneg.mpr (Nat.cast_le.mpr (hk j))
      · positivity
  refine ⟨⟨?_⟩, ⟨?_⟩, ?_, sample_negut⟩
  · intro k hk
    simp only [ ↓reduceIte ]
    linarith [(hArrowNonneg k hk).1]
  · intro k hk
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith [(hArrowNonneg k hk).2]
  · have hDot : dotInt sampleDimVec.toInt (fun _ => 1) = 3 := by decide
    rw [hDot]
    change (2 : ℚ) ^ (3 : ℤ) - (2 : ℚ) ^ (-3 : ℤ) = 63 / 8
    norm_num

/-- Gate 3 Non-Vacuity Witness for Section 7:
    strict positivity of framing contribution `framedWindowWidth > unframedWindowWidth`,
    invertibility of `q^{k/2} - q^{-k/2}` in `sampleRings.KTptNor`, unique `A_i = 1` open-chart
    coframing witness, and `PT25PadurariuHLSWindowLiterature`. -/
theorem nonvacuity_sec7_integral_isomorphisms :
    unframedWindowWidth twoVertexMultiLoopQuiver (fun _ => 1) (fun _ => 1) <
      framedWindowWidth twoVertexMultiLoopQuiver (fun _ => 1) (fun _ => 1) (fun _ => 1) ∧
    (((samplePkg.rings.qHalf : ℚ) ^ (3 : ℤ) - (samplePkg.rings.qHalf : ℚ) ^ (-3 : ℤ))⁻¹ : ℚ) ∈
      samplePkg.rings.KTptNor ∧
    (((samplePkg.rings.qHalf : ℚ) ^ (3 : ℤ) - (samplePkg.rings.qHalf : ℚ) ^ (-3 : ℤ))⁻¹ : ℚ) =
      8 / 63 ∧
    PT25PadurariuHLSWindowLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg := by
  refine ⟨?_, trivial, ?_, sample_pt25⟩
  · unfold framedWindowWidth
    have hPos : (0 : ℝ) <
        ∑ i : twoVertexMultiLoopQuiver.V, ((1 : ℕ) : ℝ) * ∑ _a : Fin 1, |(1 : ℝ)| := by
      simp
    linarith
  · change ((2 : ℚ) ^ (3 : ℤ) - (2 : ℚ) ^ (-3 : ℤ))⁻¹ = 8 / 63
    norm_num

/-- Gate 3 Master Non-Vacuity Witness for Section 1 (bundling all section witnesses and all 6
    external literature hypothesis structures). -/
theorem nonvacuity_sec1_main_results :
    ZZ26KunnethAndSlopeLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg ∧
    VV22KoszulThomasonLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg ∧
    Nak01QuiverVarietyLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg ∧
    NegutShuffleAndDoubleKHALiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg ∧
    PT25PadurariuHLSWindowLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg ∧
    OkounkovSmirnovStableEnvelopeLiterature twoVertexMultiLoopQuiver ℚ ℚ ℚ samplePkg ∧
    sampleWheelEval (fun _ => 1) = 9 ∧
    orientationShift twoVertexMultiLoopQuiver sampleDimVec false = -(1 / (2 : ℝ)) :=
  ⟨sample_zz26, sample_vv22, sample_nak01, sample_negut, sample_pt25, sample_os22,
    sampleWheelEval_valid.2, nonvacuity_sec4_shuffle_and_slope.1⟩

end Paper.Sanity
