import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec3
import Paper.Statements.Sec4
import Paper.Statements.Sec5

/-!
# Section 6 Statements: Injective Map as the Localised Form

FROZEN FILE (locked at Gate 3 Sign-Off).
Formalizes all 5 proved items in Section 6 of Tianqing Zhu's manuscript:
`Lemma 6.1`, `Lemma 6.2`, `Lemma 6.4`, `Theorem 6.3`, and `Proposition 6.5`.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses

namespace Paper.Statements.Sec6

/-- [Paper Lemma 6.1 (`positive-half-infinite-degree-bounding:lemma`, L4131–L4141)]
    Standing assumptions (§6.2): `F ∈ ℬ_{m, n}^+`, torus action `w = w_1 + a w_2` shifting `(n - k)`
    variables on the second factor (`0 ≤ k ≤ n`).
    Dependencies: `Definition 4.10`, `Corollary 5.11`.
    Claim: Suppose `F` has total homogeneous degree `m · n`, its upper `ξ`-degree on the complementary
    `n - k` variables satisfies `upperRemDeg ≤ m · (n - k) + ⟨k, n - k⟩`, and its upper `ξ`-degree
    on the first `k` variables satisfies `Defn410ShuffleSlopeBound Q m n true upperFirstDeg`
    (`upperFirstDeg k ≤ m · k + ⟨n - k, k⟩`). Subtracting the `ζ(ξ Z_{n - k} / Z_k)` upper degree
    `⟨k, n - k⟩` as `ξ → ∞` and lower degree `-⟨n - k, k⟩` as `ξ → 0` yields:
    `maxDeg_A ≤ m · (n - k)` and `minDeg_A ≥ m · (n - k)` (pinching both bounds to `m · (n - k)`). -/
def Lem_6_1_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ) (n k : DimVec Q)
    (upperFirstDeg : DimVec Q → ℝ) (upperRemDeg : ℝ),
    dimLe k n →
    Defn410ShuffleSlopeBound Q m n true upperFirstDeg →
    upperRemDeg ≤ dotI m (dimSub n k) + arrowForm k.toReal (dimSub n k) →
    upperRemDeg - arrowForm k.toReal (dimSub n k) ≤ dotI m (dimSub n k) ∧
    dotI m (dimSub n k) ≤
      (dotI m n.toReal - upperFirstDeg k) - (-arrowForm (dimSub n k) k.toReal)

/-- [Paper Lemma 6.2 (`L4194–L4202`)]
    Standing assumptions (§6.2): `G ∈ ℬ_{m, -n}^-`, torus action `w = a w_1 + w_2` shifting `k`
    variables on the first factor (`0 ≤ k ≤ n`).
    Dependencies: `Definition 4.10`, `Corollary 5.11`, `Lemma 6.1`.
    Claim: Suppose `G` has total homogeneous degree `-m · n`, its lower `ξ`-degree on the first `k`
    variables satisfies `Defn410ShuffleSlopeBound Q m n false lowerFirstDeg`
    (`lowerFirstDeg k ≥ -m · k - ⟨k, n - k⟩`), and its lower degree on the remaining `n - k` variables
    satisfies `lowerRemDeg ≥ -m · (n - k) - ⟨n - k, k⟩`. Subtracting the `ζ(ξ Z_k / Z_{n - k})`
    upper degree `⟨n - k, k⟩` as `ξ → ∞` and lower degree `-⟨k, n - k⟩` as `ξ → 0` yields:
    `maxDeg_A ≤ -m · k` and `minDeg_A ≥ -m · k`. -/
def Lem_6_2_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ) (n k : DimVec Q)
    (lowerFirstDeg : DimVec Q → ℝ) (lowerRemDeg : ℝ),
    dimLe k n →
    Defn410ShuffleSlopeBound Q m n false lowerFirstDeg →
    -(dotI m (dimSub n k)) - arrowForm (dimSub n k) k.toReal ≤ lowerRemDeg →
    (-dotI m n.toReal - lowerRemDeg) - arrowForm (dimSub n k) k.toReal ≤ -(dotI m k.toReal) ∧
    -(dotI m k.toReal) ≤ lowerFirstDeg k - (-arrowForm k.toReal (dimSub n k))

/-- [Paper Lemma 6.4 (`block-diagonal-lemma:lemma`, L4391–L4397)]
    Standing assumptions (§6.3): generic slope `m' ∈ ℝ^I` on a finite dimension sector `Idx`.
    External dependency: `OkounkovSmirnovStableEnvelopeLiterature` (`[O15, Ex. 10.2.14]`).
    Claim: On a finite fixed-component sector `Idx`, if the rescaled transition matrix
    `a^{-⟨m', -⟩} (i^* Stab_∞)^{-1} i^* Stab_{m'}` has Laurent expansion `blockCoeff : Idx → Idx → ℤ → EndBlock`
    whose diagonal blocks (`α = β`) are pure degree-`0` identity (`blockCoeff α α 0 = 1` and
    `∀ d ≠ 0, blockCoeff α α d = 0`) and whose off-diagonal blocks (`α ≠ β`) are supported strictly in
    negative `a`-degrees (`∀ d : ℤ, 0 ≤ d → blockCoeff α β d = 0`), then extracting the asymptotic
    `a → ∞` degree-`0` leading operator (`d = 0`) yields the exact block-diagonal identity
    `if α = β then 1 else 0`. -/
def Lem_6_4_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    {Idx EndBlock : Type} [DecidableEq Idx] [Ring EndBlock]
    (blockCoeff : Idx → Idx → ℤ → EndBlock),
    (∀ a : Idx, blockCoeff a a 0 = 1 ∧ ∀ d : ℤ, d ≠ 0 → blockCoeff a a d = 0) →
    (∀ a b : Idx, a ≠ b → ∀ d : ℤ, 0 ≤ d → blockCoeff a b d = 0) →
    ∀ a b : Idx, blockCoeff a b 0 = if a = b then 1 else 0

/-- [Paper Theorem 6.3 (`Hopf-embedding`, L4308–L4313, eqs. 180–191)]
    Standing assumptions (§6.3): slope `m ∈ ℝ^I` lying generically on a single wall `w` (`Lemma 4.17`).
    Dependencies: `Theorem 3.7`, `Theorem 4.14`, `Lemma 4.17`, `Theorem 5.10`, `Proposition 5.15`,
    `Lemma 6.1`, `Lemma 6.2`, `Lemma 6.4`.
    Claim:
    (1) Step I pure-monomial & diagonal-survival coproduct matching (`L4328–L4428`):
        for any Laurent polynomial `coeff : ℤ → Val` (`Proposition 5.15`) pinched between
        `minDeg_A ≥ target` and `maxDeg_A ≤ target` (`Lemmas 6.1–6.2`, i.e.
        `∀ d : ℤ, coeff d ≠ 0 → (d : ℝ) ≤ target ∧ target ≤ (d : ℝ)`):
        - if `∀ d : ℤ, (d : ℝ) ≠ target` (`m · (n - k) ∉ ℤ`), then `∀ d : ℤ, coeff d = 0`;
        - if `target = (d0 : ℝ)` and `coeff d0 = diagCoeff d0 + ∑ s ∈ offDiag, offCoeff s d0`
          where every off-diagonal summand `s ∈ offDiag` satisfies
          `∀ d : ℤ, offCoeff s d ≠ 0 → (d : ℝ) < target`, then `∀ d ≠ d0, coeff d = 0` and
          `coeff d0 = diagCoeff d0` (so `Δ_m(F) = Δ_m^{MO}(F)` via `Lemma 6.4` and `Theorem 5.10`);
    (2) Step II primitive `R_w^±` matrix-coefficient extraction (`L4616–L4625`):
        for every nonzero degree `n : DimVec Q` (`∃ i, 0 < n i`) and positive auxiliary framing
        `wAux : DimVec Q` (`∀ i, 0 < wAux i`), the scalar
        `c_n := (pkg.rings.qHalf : F) ^ (dotInt n.toInt wAux.toInt) -
                (pkg.rings.qHalf : F) ^ (-(dotInt n.toInt wAux.toInt))`
        is nonzero in `𝔽`, so any primitive generator `e ∈ EndAlg` (`Theorem 4.14`) satisfying
        `rwCoeff ∈ WallLoc` with `rwCoeff = c_n • e` belongs to `WallLoc : Subalgebra F EndAlg`;
    (3) Global Hopf algebra embedding: whenever `(pkg.bSlopeLoc m : Set EndAlg) ⊆ WallLoc`,
        the inclusion induces an injective `𝔽`-algebra homomorphism `pkg.bSlopeLoc m →ₐ[F] WallLoc`
        (`Theorem 3.7`). -/
def Thm_6_3_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg),
    (∀ {Val : Type} [AddCommGroup Val] (coeff : ℤ → Val) (target : ℝ),
      (∀ d : ℤ, coeff d ≠ 0 → (d : ℝ) ≤ target ∧ target ≤ (d : ℝ)) →
      ((∀ d : ℤ, (d : ℝ) ≠ target) → ∀ d : ℤ, coeff d = 0) ∧
      (∀ {OffIdx : Type} (offDiag : Finset OffIdx) (d0 : ℤ)
        (diagCoeff : ℤ → Val) (offCoeff : OffIdx → ℤ → Val),
        target = (d0 : ℝ) →
        coeff d0 = diagCoeff d0 + ∑ s ∈ offDiag, offCoeff s d0 →
        (∀ s ∈ offDiag, ∀ d : ℤ, offCoeff s d ≠ 0 → (d : ℝ) < target) →
        (∀ d : ℤ, d ≠ d0 → coeff d = 0) ∧ coeff d0 = diagCoeff d0)) ∧
    (∀ (WallLoc : Subalgebra F EndAlg) (n wAux : DimVec Q) (e rwCoeff : EndAlg),
      (∃ i : Q.V, 0 < n i) →
      (∀ i : Q.V, 0 < wAux i) →
      rwCoeff ∈ WallLoc →
      rwCoeff =
        (((pkg.rings.qHalf : F) ^ (dotInt n.toInt wAux.toInt) -
          (pkg.rings.qHalf : F) ^ (-(dotInt n.toInt wAux.toInt))) : F) • e →
      ((pkg.rings.qHalf : F) ^ (dotInt n.toInt wAux.toInt) -
        (pkg.rings.qHalf : F) ^ (-(dotInt n.toInt wAux.toInt))) ≠ 0 ∧
      e ∈ WallLoc) ∧
    (∀ (m : Q.V → ℝ) (WallLoc : Subalgebra F EndAlg),
      pkg.bSlopeLoc m ≤ WallLoc →
      ∃ emb : pkg.bSlopeLoc m →ₐ[F] WallLoc,
        Function.Injective emb ∧ ∀ x : pkg.bSlopeLoc m, (emb x : EndAlg) = x.1)

/-- [Paper Proposition 6.5 (`injeticivty-from-KHA-to-MO:label`, L4631–L4636, eq. 191)]
    Standing assumptions (§6.3): `𝔽 = ℚ(q^{1/2}, t_e)_{e ∈ E}`.
    Dependencies: `Theorem 3.7`, `Theorem 4.13`, `Lemma 4.17`, `Proposition 5.23`,
    `Theorem 5.24`, `Theorem 6.3`.
    Claim: Whenever along a generic slope line `m + r θ` (`Lemma 4.17`), each localised slope piece
    satisfies `pkg.bSlopePosLoc (m + r θ) ≤ pkg.moLoc.posHalf` and
    `pkg.bSlopeNegLoc (m + r θ) ≤ pkg.moLoc.negHalf` (`Theorem 6.3` & `Proposition 5.23`), and
    `pkg.aCartanExtLoc ≤ pkg.moLoc.cartanHalf`, combining `Theorem 4.13` with `Theorem 3.7` and
    `Theorem 5.24` yields `pkg.aPosLoc ≤ pkg.moLoc.posHalf`, `pkg.aNegLoc ≤ pkg.moLoc.negHalf`,
    `pkg.aExt ≤ pkg.moLoc.carrier`, and an injective `𝔽`-algebra homomorphism
    `pkg.aExt →ₐ[F] pkg.moLoc.carrier`. -/
def Prop_6_5_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ),
    (∀ r : ℝ,
      pkg.bSlopePosLoc (fun i => m i + r * stabilityTheta Q i) ≤ pkg.moLoc.posHalf ∧
      pkg.bSlopeNegLoc (fun i => m i + r * stabilityTheta Q i) ≤ pkg.moLoc.negHalf) →
    pkg.aCartanExtLoc ≤ pkg.moLoc.cartanHalf →
    pkg.aPosLoc ≤ pkg.moLoc.posHalf ∧
    pkg.aNegLoc ≤ pkg.moLoc.negHalf ∧
    pkg.aExt ≤ pkg.moLoc.carrier ∧
    ∃ embExt : pkg.aExt →ₐ[F] pkg.moLoc.carrier,
      Function.Injective embExt ∧ ∀ x : pkg.aExt, (embExt x : EndAlg) = x.1

end Paper.Statements.Sec6
