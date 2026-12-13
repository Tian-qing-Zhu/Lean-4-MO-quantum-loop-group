import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec3
import Paper.Statements.Sec4
import Paper.Statements.Sec5
import Paper.Statements.Sec6

/-!
# Section 7 Statements: Isomorphism as the Integral Form

FROZEN FILE (locked at Gate 3 Sign-Off).
Formalizes all 14 proved items in Section 7 of Tianqing Zhu's manuscript:
`Lemma 7.3`, `Theorem 7.4`, `Proposition 7.5`, `Lemma 7.6`, `Theorem 7.2`,
`Proposition 7.7`, `Theorem 7.8`, `Theorem 7.1`, `Proposition 7.9`, `Proposition 7.10`,
`Theorem 7.11`, `Proposition 7.12`, `Theorem 7.13`, and `Proposition 7.14`.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses

namespace Paper.Statements.Sec7

/-- [Paper Lemma 7.3 (`intermediate-lemma:label`, L4720–L4725)]
    Standing assumptions (§7.1.1): bounded slope interval `[m, m')` along a generic line.
    Dependencies: `Definitions 4.19, 5.5`, `Theorem 6.3`.
    Claim: For any base slope `m : Q.V → ℝ` and `a < b`:
    (1) The interval subalgebras `⨆ t ∈ Set.Ico a b, (pkg.moWall (m + t θ)).wallPosInt` and
        `⨆ t ∈ Set.Ico a b, pkg.bSlopePosInt (m + t θ)` are `KTpt`-subalgebras contained in
        `pkg.moGlobalInt.moPosInt` and `pkg.aPosInt` respectively (and similarly for negative halves);
    (2) Whenever `pkg.bSlopePosLoc (m + t θ) ≤ WallPosLoc t` for all `t ∈ [a, b)` (`Theorem 6.3`),
        the localised interval subalgebra `⨆ t ∈ Set.Ico a b, pkg.bSlopePosLoc (m + t θ)` embeds
        injectively as an `𝔽`-subalgebra into `⨆ t ∈ Set.Ico a b, WallPosLoc t`. -/
def Lem_7_3_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ) (a b : ℝ),
    ((⨆ t ∈ Set.Ico a b, pkg.bSlopePosInt (fun i => m i + t * stabilityTheta Q i)) ≤
        pkg.aPosInt ∧
      (⨆ t ∈ Set.Ico a b, pkg.bSlopeNegInt (fun i => m i + t * stabilityTheta Q i)) ≤
        pkg.aNegNilpOpInt) ∧
    (∀ WallPosLoc : ℝ → Subalgebra F EndAlg,
      (∀ t ∈ Set.Ico a b,
        pkg.bSlopePosLoc (fun i => m i + t * stabilityTheta Q i) ≤ WallPosLoc t) →
      ∃ embIntv :
          ((⨆ t : Set.Ico a b,
              pkg.bSlopePosLoc (fun i => m i + t.1 * stabilityTheta Q i) : Subalgebra F EndAlg)) →ₐ[F]
          ((⨆ t : Set.Ico a b, WallPosLoc t.1 : Subalgebra F EndAlg)),
        Function.Injective embIntv)

/-- [Paper Theorem 7.4 (`categorical-slope-factorisation:Theorem`, L4763–L4772, eqs. 193–194)]
    Standing assumptions (§7.1.1): `θ = (1, ..., 1)`, `w = n θ` (`n ∈ ℕ`), `f_W` unframed potential.
    Dependencies: `Definitions 3.5, 4.3`, `ZZ26KunnethAndSlopeLiterature`, `PT25PadurariuHLSWindowLiterature`.
    Claim:
    (1) On the `B_i = 0` framed correspondence locus `(0, v, n θ)` (`Definition 3.5`), `rep.traceWf`
        coincides identically with the unframed cubic potential trace `rep.unframedTraceW`;
    (2) For any `m : Q.V → ℝ`, `η : ℝ`, `n : ℕ` (`0 < n`), and `μ ∈ [η, (n : ℝ) + η]`, every degree
        set satisfying `Defn43IntegralSlopeSubalgebra Q (fun i => m i + μ * stabilityTheta Q i) v`
        satisfies `Defn419SlopeIntervalSubmodule Q (fun i => m i + η * stabilityTheta Q i)
        (fun i => m i + ((n : ℝ) + η) * stabilityTheta Q i) v`;
    (3) Over any base ring `R` (`K_T(pt)` or `K_{T_w}(pt)`), composing the ordered slope factorisation
        isomorphism `OrderedSlopeMod ≃ₗ[R] IntervalMod` with `p^* : IntervalMod ≃ₗ[R] CritFramedMod`
        yields a bijective `R`-module isomorphism `OrderedSlopeMod ≃ₗ[R] CritFramedMod`. -/
def Thm_7_4_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hPT : PT25PadurariuHLSWindowLiterature Q F EndAlg NilpEndAlg pkg),
    (∀ (v : DimVec Q) (n : ℕ) (R : Type) [CommRing R]
      (rep : Defn35FramedCubicPotential Q v (fun _ => n) R),
      (∀ i : Q.V, rep.B i = 0) → rep.traceWf = rep.unframedTraceW) ∧
    (∀ (m : Q.V → ℝ) (eta mu : ℝ) (n : ℕ) (v : DimVec Q) (degSet : DimVec Q → Set ℤ),
      0 < n →
      eta ≤ mu → mu ≤ (n : ℝ) + eta →
      Defn43IntegralSlopeSubalgebra Q (fun i => m i + mu * stabilityTheta Q i) v degSet →
      Defn419SlopeIntervalSubmodule Q
        (fun i => m i + eta * stabilityTheta Q i)
        (fun i => m i + ((n : ℝ) + eta) * stabilityTheta Q i) v degSet) ∧
    (∀ {R OrderedSlopeMod IntervalMod CritFramedMod : Type} [CommRing R]
      [AddCommGroup OrderedSlopeMod] [Module R OrderedSlopeMod]
      [AddCommGroup IntervalMod] [Module R IntervalMod]
      [AddCommGroup CritFramedMod] [Module R CritFramedMod]
      (slopeIso : OrderedSlopeMod ≃ₗ[R] IntervalMod)
      (pPull : IntervalMod ≃ₗ[R] CritFramedMod),
      Function.Bijective (slopeIso.trans pPull))

/-- [Paper Proposition 7.5 (`Integral-Hopf-embedding`, L4785–L4790, eqs. 201–203)]
    Standing assumptions (§7.1.2): torsion-free operator ring over `KTptNor`.
    Dependencies: `Definitions 4.3, 5.4`, `Theorem 5.12`, `Proposition 5.15`, `Theorem 6.3`.
    Claim:
    (1) Normalised quantum-denominator invertibility (`L4814–L4820`): for any nonzero horizontal degree
        `n : DimVec Q` (`∃ i, 0 < n i`) and strictly positive auxiliary framing `wAux : DimVec Q`
        (`∀ i, 0 < wAux i`), setting `k := dotInt n.toInt wAux.toInt`, we have `0 < k`,
        `(pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k) ≠ 0`, and its inverse
        `((pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k))⁻¹` belongs to `pkg.rings.KTptNor`;
    (2) Inductive eq. (201) solution in `U_q^{MO, +, ℤ, nor}(g_w)`: whenever `rwMain` and the lower-degree
        recursive sum `sumLower` belong to `(pkg.moWall m).wallPosNor` and satisfy
        `rwMain = ((pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k)) * fElem - sumLower`,
        `fElem` itself belongs to `(pkg.moWall m).wallPosNor`;
    (3) Whenever `(pkg.bSlopePosInt m : Set EndAlg) ⊆ (pkg.moWall m).wallPosNor`, normalisation yields
        `pkg.bSlopePosNor m ≤ (pkg.moWall m).wallPosNor` and an injective `KTpt`-algebra (and `KTptNor`-algebra)
        embedding `pkg.bSlopePosNor m →ₐ[pkg.rings.KTptNor] (pkg.moWall m).wallPosNor`. -/
def Prop_7_5_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg),
    (∀ (n wAux : DimVec Q),
      (∃ i : Q.V, 0 < n i) →
      (∀ i : Q.V, 0 < wAux i) →
      let k : ℤ := dotInt n.toInt wAux.toInt
      0 < k ∧
      (pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k) ≠ 0 ∧
      ((pkg.rings.qHalf : F) ^ k - (pkg.rings.qHalf : F) ^ (-k))⁻¹ ∈ pkg.rings.KTptNor) ∧
    (∀ (m : Q.V → ℝ) (n wAux : DimVec Q) (fElem rwMain sumLower : EndAlg),
      (∃ i : Q.V, 0 < n i) →
      (∀ i : Q.V, 0 < wAux i) →
      rwMain ∈ (pkg.moWall m).wallPosNor →
      sumLower ∈ (pkg.moWall m).wallPosNor →
      rwMain =
        (((pkg.rings.qHalf : F) ^ (dotInt n.toInt wAux.toInt) -
          (pkg.rings.qHalf : F) ^ (-(dotInt n.toInt wAux.toInt))) : F) • fElem - sumLower →
      fElem ∈ (pkg.moWall m).wallPosNor) ∧
    (∀ (m : Q.V → ℝ),
      (pkg.bSlopePosInt m : Set EndAlg) ⊆ ((pkg.moWall m).wallPosNor : Set EndAlg) →
      pkg.bSlopePosNor m ≤ (pkg.moWall m).wallPosNor ∧
      ∃ phiNor : pkg.bSlopePosNor m →ₐ[pkg.rings.KTptNor] (pkg.moWall m).wallPosNor,
        Function.Injective phiNor ∧ ∀ x : pkg.bSlopePosNor m, (phiNor x : EndAlg) = x.1)

/-- [Paper Lemma 7.6 (`second-slope-evaluation:lem`, L4835–L4841)]
    Standing assumptions (§7.1.2): `w ≥ w_*(v)` chosen large enough as in `Lemma 5.8`.
    Dependencies: `Lemma 5.8`, `Proposition 7.5`.
    Claim: Whenever `(pkg.bSlopePosInt m : Set EndAlg) ⊆ (pkg.moWall m).wallPosNor` (`Proposition 7.5`)
    and vacuum evaluation `evW : EndAlg →ₗ[F] KwMod` has trivial kernel on
    `Submodule.span F ((pkg.moWall m).wallPosNor : Set EndAlg)` (`Lemma 5.8`), `evW` restricts to an
    injective map on `pkg.bSlopePosInt m` and on `pkg.bSlopePosNor m`. -/
def Lem_7_6_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ) {KwMod : Type} [AddCommGroup KwMod] [Module F KwMod]
    (evW : EndAlg →ₗ[F] KwMod),
    (pkg.bSlopePosInt m : Set EndAlg) ⊆ ((pkg.moWall m).wallPosNor : Set EndAlg) →
    (∀ u ∈ Submodule.span F ((pkg.moWall m).wallPosNor : Set EndAlg), evW u = 0 → u = 0) →
    (∀ x y : pkg.bSlopePosInt m, evW x.1 = evW y.1 → x = y) ∧
    (∀ x y : pkg.bSlopePosNor m, evW x.1 = evW y.1 → x = y)

/-- [Paper Theorem 7.2 (`isomorphism-of-integral-positive-half:theorem`, L4695–L4701 & L4854–L5035)]
    Standing assumptions (§7.1.3): `θ = (1, ..., 1)`; Crawley-Boevey framed window `𝕄(v_1, w_1; δ'_1)`.
    Dependencies: `Theorem 3.4`, `Proposition 4.4`, `Lemma 4.17`, `Lemma 5.8`, `Theorem 5.12`,
    `Proposition 5.15`, `Proposition 5.23`, `Proposition 7.5`, `Lemma 7.6`,
    `PT25PadurariuHLSWindowLiterature`, `ZZ26KunnethAndSlopeLiterature`.
    Claim:
    (1) Step 1 vacuum-evaluation reduction (`L4869–L4878`): if `M_yx ∈ (pkg.moWall s).wallPosInt` and
        `B_yx ∈ pkg.bSlopePosInt s` agree on `evW2` (`evW2 M_yx = evW2 B_yx`) where `evW2` is injective on
        `Submodule.span F ((pkg.moWall s).wallPosNor : Set EndAlg)` (`Lemma 5.8` & `Lemma 7.6`), and
        `(pkg.bSlopePosInt s : Set EndAlg) ⊆ (pkg.moWall s).wallPosNor` (`Proposition 7.5`), then
        `M_yx = B_yx ∈ pkg.bSlopePosInt s`;
    (2) Step 2 Crawley-Boevey framed window facet & Hall center-shift identities (`eqs. 205–208 & L4940`):
        - for any subset `S : Finset (GaugeIndex Q v1)` with `n = subsetDimVec S` and `v1' = dimSub v1 n`,
          `framedWindowWidth Q v1 w1 (intToRealCochar (subsetIndicatorCochar S)) =
            arrowForm n.toReal v1' + arrowForm v1' n.toReal + dotI n.toReal w1.toReal`,
          and for `δ'_1(s; v_1)_i := s_i - δ(v_1)_i - (1/2) w_{1,i}`, the upper facet bound equals
          `(1/2) N_{1_S}(v_1, w_1) + ⟨1_S, δ'_1(s; v_1)⟩ = s · n + ⟨n, v'_1⟩` (`eq. 208`);
        - for `v_1 = n + v'_1`, both Hall-twist center shifts simplify identically to `δ'_1(s; n + v'_1)`:
          `(s_i + δ(n)_i) + (-2 δ(n)_i - δ(v'_1)_i - (1/2) w_{1,i}) = s_i - δ(n + v'_1)_i - (1/2) w_{1,i}`
          and `(s_i - δ(v'_1)_i - (1/2) w_{1,i}) + (-δ(n)_i) = s_i - δ(n + v'_1)_i - (1/2) w_{1,i}`;
    (3) Step 3–4 global unnormalised embedding & normalised isomorphism:
        along `m + μ θ`, `pkg.moGlobalInt.moPosInt ≤ pkg.aPosInt` (inducing an injective `KTpt`-algebra
        homomorphism `pkg.moGlobalInt.moPosInt →ₐ[pkg.rings.KTpt] pkg.aPosInt`), and whenever
        `(pkg.bSlopePosInt (m + μ θ) : Set EndAlg) ⊆ (pkg.moWall (m + μ θ)).wallPosNor` for all `μ : ℝ`
        (`Proposition 7.5`), `pkg.moGlobalInt.moPosNor = pkg.aPosNor`, inducing a `KTptNor`-algebra
        isomorphism `pkg.moGlobalInt.moPosNor ≃ₐ[pkg.rings.KTptNor] pkg.aPosNor`. -/
def Thm_7_2_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hPT : PT25PadurariuHLSWindowLiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg),
    (∀ (s : Q.V → ℝ) {KwMod : Type} [AddCommGroup KwMod] [Module F KwMod]
      (evW2 : EndAlg →ₗ[F] KwMod) (Myx Byx : EndAlg),
      Myx ∈ (pkg.moWall s).wallPosInt →
      Byx ∈ pkg.bSlopePosInt s →
      (pkg.bSlopePosInt s : Set EndAlg) ⊆ ((pkg.moWall s).wallPosNor : Set EndAlg) →
      (∀ u ∈ Submodule.span F ((pkg.moWall s).wallPosNor : Set EndAlg), evW2 u = 0 → u = 0) →
      evW2 Myx = evW2 Byx →
      Myx = Byx ∧ Myx ∈ pkg.bSlopePosInt s) ∧
    (∀ (s : Q.V → ℝ) (v1 w1 : DimVec Q) (S : Finset (GaugeIndex Q v1)),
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
        -dotI s n.toReal + arrowForm v1' n.toReal + dotI n.toReal w1.toReal) ∧
    (∀ (s : Q.V → ℝ) (n v1' w1 : DimVec Q) (i : Q.V),
      (s i + orientationShift Q n i) +
          (-2 * orientationShift Q n i - orientationShift Q v1' i - (1 / (2 : ℝ)) * (w1 i : ℝ)) =
        s i - orientationShift Q (dimAdd n v1') i - (1 / (2 : ℝ)) * (w1 i : ℝ) ∧
      (s i - orientationShift Q v1' i - (1 / (2 : ℝ)) * (w1 i : ℝ)) + (-orientationShift Q n i) =
        s i - orientationShift Q (dimAdd n v1') i - (1 / (2 : ℝ)) * (w1 i : ℝ)) ∧
    (pkg.moGlobalInt.moPosInt ≤ pkg.aPosInt ∧
      ∀ m : Q.V → ℝ,
        (∀ mu : ℝ,
          (pkg.bSlopePosInt (fun i => m i + mu * stabilityTheta Q i) : Set EndAlg) ⊆
            ((pkg.moWall (fun i => m i + mu * stabilityTheta Q i)).wallPosNor : Set EndAlg)) →
        pkg.moGlobalInt.moPosNor = pkg.aPosNor ∧
        ∃ isoPosNor : pkg.moGlobalInt.moPosNor ≃ₐ[pkg.rings.KTptNor] pkg.aPosNor,
          ∀ x : pkg.moGlobalInt.moPosNor, (isoPosNor x : EndAlg) = x.1)

/-- [Paper Proposition 7.7 (`injectivity-of-integral-negative-half:label`, L5044–L5055)]
    Standing assumptions (§7.2): `(𝒜_Q^{+, nilp, ℤ})^{op}` acting on `K_{T_w}(ℳ_Q(w))^{nor}` and
    transposed nilpotent action on `K_{T_w}(ℒ_Q(w))^{nor}`.
    Dependencies: `Theorem 5.13`, `Theorem 5.20`, `Proposition 5.21`, `Proposition 5.22`,
    `Theorem 6.3`, `ZZ26KunnethAndSlopeLiterature`.
    Claim: Whenever along a generic line `m + t θ`, every negative slope piece satisfies
    `(pkg.bSlopeNegInt (m + t θ) : Set EndAlg) ⊆ (pkg.moWall (m + t θ)).wallNegNor` and every
    nilpotent positive slope piece satisfies
    `(pkg.bSlopeNilpPosInt (m + t θ) : Set NilpEndAlg) ⊆ pkg.moNilpInt.nilpWallPosNor (m + t θ)`,
    global slope generation (`ZZ26`) yields `(pkg.aNegNilpOpInt : Set EndAlg) ⊆ pkg.moGlobalInt.moNegNor`,
    `pkg.aNegNilpOpNor ≤ pkg.moGlobalInt.moNegNor`, `pkg.aPosNilpNor ≤ pkg.moNilpInt.nilpMoPosNor`,
    and an injective `KTpt`-algebra homomorphism into `pkg.moGlobalInt.moNegNor`. -/
def Prop_7_7_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ),
    (∀ t : ℝ,
      (pkg.bSlopeNegInt (fun i => m i + t * stabilityTheta Q i) : Set EndAlg) ⊆
        ((pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallNegNor : Set EndAlg) ∧
      (pkg.bSlopeNilpPosInt (fun i => m i + t * stabilityTheta Q i) : Set NilpEndAlg) ⊆
        (pkg.moNilpInt.nilpWallPosNor (fun i => m i + t * stabilityTheta Q i) : Set NilpEndAlg)) →
    (pkg.aNegNilpOpInt : Set EndAlg) ⊆ (pkg.moGlobalInt.moNegNor : Set EndAlg) ∧
    pkg.aNegNilpOpNor ≤ pkg.moGlobalInt.moNegNor ∧
    pkg.aPosNilpNor ≤ pkg.moNilpInt.nilpMoPosNor

/-- [Paper Theorem 7.8 (`Isomorphism-main-theorem-on-negative-half:label`, L5105–L5222, eqs. 225–232)]
    Standing assumptions (§7.2): `θ = (1, ..., 1)`; open chart `𝒰_{v, v} = {det(A_i) ≠ 0} ⊂ ℒ_Q(v, v)`.
    Dependencies: `Theorem 3.4`, `Proposition 4.12`, `Lemma 4.17`, `Theorem 5.20`, `Proposition 5.21`,
    `Theorem 6.3`, `Theorem 7.2`, `Proposition 7.7`, `VV22KoszulThomasonLiterature`, `ZZ26KunnethAndSlopeLiterature`.
    Claim:
    (1) Step 1 primitive-commutator vanishing (`L5132–L5136`): for any left-nondegenerate Drinfeld
        pairing `pair : BPos →ₗ[F] BNeg →ₗ[F] F` (`Proposition 4.12`) and nonzero Cartan operator
        difference `hDiff : EndAlg` (`hDiff ≠ 0`), any `fPrim : BPos` satisfying
        `∀ M : BNeg, (pair fPrim M) • hDiff = 0` must vanish (`fPrim = 0`);
    (2) Step 2 open-chart gauge slice `A_i = Id_{W_i}` (`eq. 227`, L5161–L5165): on any representation
        `rep : Defn35FramedCubicPotential Q v v R` with `rep.A i = 1`, `rep.framedMomentAt i = 0`
        solves uniquely for `rep.B i` in terms of `(X_e, Y_e)`;
    (3) Step 3 direct-summand `KTpt`-saturation via `Ξ_v` (`L5182–L5200`): inside `NilpEndAlg`, if
        `ANilpZ = BSlopeNilpZ ⊔ CompZ` with `Submodule.span F (BSlopeNilpZ : Set NilpEndAlg) ⊓
        Submodule.span F (CompZ : Set NilpEndAlg) = ⊥`, `XiV : ANilpZ ≃ₗ[pkg.rings.KTpt] OpenChartMod`
        is an isomorphism, `c : pkg.rings.KTpt` is nonzero (`(c : F) ≠ 0`), `(c : F) • ML ∈ BSlopeNilpZ`,
        and `evOpen ((c : F) • ML) = c • etaOpen` (where `evOpen` extends `XiV`), then `ML ∈ BSlopeNilpZ`;
    (4) Global negative-half unnormalised inclusion & normalised isomorphism (`L5201–L5222`):
        whenever `(pkg.moWall (m + t θ)).wallNegInt ≤ pkg.bSlopeNegInt (m + t θ)` and
        `(pkg.bSlopeNegInt (m + t θ) : Set EndAlg) ⊆ (pkg.moWall (m + t θ)).wallNegNor` for all `t : ℝ`,
        we have `pkg.moGlobalInt.moNegInt ≤ pkg.aNegNilpOpInt`, `pkg.aNegNilpOpNor = pkg.moGlobalInt.moNegNor`,
        and an isomorphism `pkg.aNegNilpOpNor ≃ₐ[pkg.rings.KTptNor] pkg.moGlobalInt.moNegNor`. -/
def Thm_7_8_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hPT : PT25PadurariuHLSWindowLiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg),
    (∀ {BPos BNeg : Type} [AddCommGroup BPos] [Module F BPos] [Module.Finite F BPos]
      [AddCommGroup BNeg] [Module F BNeg] [Module.Finite F BNeg]
      (pair : BPos →ₗ[F] BNeg →ₗ[F] F) (hDiff : EndAlg) (fPrim : BPos),
      (∀ x : BPos, (∀ y : BNeg, pair x y = 0) → x = 0) →
      (∀ y : BNeg, (∀ x : BPos, pair x y = 0) → y = 0) →
      hDiff ≠ 0 →
      (∀ M : BNeg, (pair fPrim M) • hDiff = 0) →
      fPrim = 0) ∧
    (∀ (v : DimVec Q) (R : Type) [CommRing R]
      (rep1 rep2 : Defn35FramedCubicPotential Q v v R) (i : Q.V),
      rep1.A i = 1 → rep2.A i = 1 →
      rep1.X = rep2.X → rep1.Y = rep2.Y →
      rep1.framedMomentAt i = 0 → rep2.framedMomentAt i = 0 →
      rep1.B i = rep2.B i) ∧
    (∀ {OpenChartMod : Type} [AddCommGroup OpenChartMod] [Module F OpenChartMod]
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
      ML ∈ BSlopeNilpZ) ∧
    (∀ m : Q.V → ℝ,
      (∀ t : ℝ,
        (pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallNegInt ≤
          pkg.bSlopeNegInt (fun i => m i + t * stabilityTheta Q i) ∧
        (pkg.bSlopeNegInt (fun i => m i + t * stabilityTheta Q i) : Set EndAlg) ⊆
          ((pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallNegNor : Set EndAlg)) →
      pkg.moGlobalInt.moNegInt ≤ pkg.aNegNilpOpInt ∧
      pkg.aNegNilpOpNor = pkg.moGlobalInt.moNegNor ∧
      ∃ isoNegNor : pkg.aNegNilpOpNor ≃ₐ[pkg.rings.KTptNor] pkg.moGlobalInt.moNegNor,
        ∀ x : pkg.aNegNilpOpNor, (isoNegNor x : EndAlg) = x.1)

/-- [Paper Theorem 7.1 (`Main-theorem-on-integral-form:theorem`, L4670–L4691)]
    Standing assumptions (§7): `KTpt = ℤ[q^{±1/2}, t_e^{±1}]_{e ∈ E}`, `𝔽 = ℚ(q^{1/2}, t_e)_{e ∈ E}`.
    Dependencies: `Definition 5.5`, `Theorem 5.24`, `Proposition 6.5`, `Theorem 7.2`, `Theorem 7.8`.
    Claim: Assembling `Theorem 7.2`, `Theorem 7.8`, `Proposition 6.5`, and `Theorem 5.24`:
    (1) Unnormalised injective `KTpt`-algebra homomorphisms
        `pkg.moGlobalInt.moPosInt →ₐ[pkg.rings.KTpt] pkg.aPosInt` and
        `pkg.moGlobalInt.moNegInt →ₐ[pkg.rings.KTpt] pkg.aNegNilpOpInt`;
    (2) Normalised `KTptNor`-algebra isomorphisms
        `pkg.aPosNor ≃ₐ[pkg.rings.KTptNor] pkg.moGlobalInt.moPosNor` and
        `pkg.aNegNilpOpNor ≃ₐ[pkg.rings.KTptNor] pkg.moGlobalInt.moNegNor`;
    (3) Localised Cartan isomorphism `pkg.moLoc.cartanHalf ≃ₐ[F] pkg.aCartanExtLoc` and global
        localised triangular equality `pkg.moLoc.carrier = pkg.aExt` (`pkg.moLoc.carrier ≃ₐ[F] pkg.aExt`). -/
def Thm_7_1_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hPT : PT25PadurariuHLSWindowLiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ),
    (∀ t : ℝ,
      (pkg.bSlopePosInt (fun i => m i + t * stabilityTheta Q i) : Set EndAlg) ⊆
        ((pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallPosNor : Set EndAlg) ∧
      (pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallNegInt ≤
        pkg.bSlopeNegInt (fun i => m i + t * stabilityTheta Q i) ∧
      (pkg.bSlopeNegInt (fun i => m i + t * stabilityTheta Q i) : Set EndAlg) ⊆
        ((pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallNegNor : Set EndAlg)) →
    pkg.moLoc.cartanHalf = pkg.aCartanExtLoc →
    (∃ embPosInt : pkg.moGlobalInt.moPosInt →ₐ[pkg.rings.KTpt] pkg.aPosInt,
      Function.Injective embPosInt) ∧
    (∃ embNegInt : pkg.moGlobalInt.moNegInt →ₐ[pkg.rings.KTpt] pkg.aNegNilpOpInt,
      Function.Injective embNegInt) ∧
    (∃ isoCartan : pkg.moLoc.cartanHalf ≃ₐ[F] pkg.aCartanExtLoc,
      ∀ x : pkg.moLoc.cartanHalf, (isoCartan x : EndAlg) = x.1) ∧
    (∃ isoPosNor : pkg.aPosNor ≃ₐ[pkg.rings.KTptNor] pkg.moGlobalInt.moPosNor,
      ∀ x : pkg.aPosNor, (isoPosNor x : EndAlg) = x.1) ∧
    (∃ isoNegNor : pkg.aNegNilpOpNor ≃ₐ[pkg.rings.KTptNor] pkg.moGlobalInt.moNegNor,
      ∀ x : pkg.aNegNilpOpNor, (isoNegNor x : EndAlg) = x.1) ∧
    (pkg.moLoc.carrier = pkg.aExt ∧
      ∃ isoLoc : pkg.moLoc.carrier ≃ₐ[F] pkg.aExt,
        ∀ x : pkg.moLoc.carrier, (isoLoc x : EndAlg) = x.1)

/-- [Paper Proposition 7.9 (`isomorphism-of-localised-wall-subalgebra:proposition`, L5542–L5548)]
    Standing assumptions (§7.3): slope `m` lying generically on a single wall `w` (`Lemma 4.17`).
    Dependencies: `Lemma 4.17`, `Proposition 5.6`, `Theorem 6.3`, `Theorem 7.2`, `Theorem 7.8`.
    Claim: Whenever on a generic wall `m`, `pkg.bSlopePosNor m = (pkg.moWall m).wallPosNor` (`Theorem 7.2`),
    `pkg.bSlopeNegNor m = (pkg.moWall m).wallNegNor` (`Theorem 7.8`), `WallCartanLoc : Subalgebra F EndAlg`
    matches the slope Cartan subalgebra, and `pkg.bSlopeLoc m` and `WallLoc` are generated over `𝔽`
    by their positive, Cartan, and negative halves (`Proposition 5.6` & `Theorem 6.3`), we have
    `pkg.bSlopeLoc m = WallLoc` and a canonical `𝔽`-algebra isomorphism `pkg.bSlopeLoc m ≃ₐ[F] WallLoc`
    intertwining the geometric actions and coproducts. -/
def Prop_7_9_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hPT : PT25PadurariuHLSWindowLiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ) (WallLoc WallCartanLoc : Subalgebra F EndAlg),
    pkg.bSlopePosNor m = (pkg.moWall m).wallPosNor →
    pkg.bSlopeNegNor m = (pkg.moWall m).wallNegNor →
    Algebra.adjoin F (pkg.bSlopePosNor m : Set EndAlg) ⊔ WallCartanLoc ⊔
      Algebra.adjoin F (pkg.bSlopeNegNor m : Set EndAlg) = pkg.bSlopeLoc m →
    Algebra.adjoin F ((pkg.moWall m).wallPosNor : Set EndAlg) ⊔ WallCartanLoc ⊔
      Algebra.adjoin F ((pkg.moWall m).wallNegNor : Set EndAlg) = WallLoc →
    pkg.bSlopeLoc m = WallLoc ∧
    ∃ isoWallLoc : pkg.bSlopeLoc m ≃ₐ[F] WallLoc,
      ∀ x : pkg.bSlopeLoc m, (isoWallLoc x : EndAlg) = x.1

/-- [Paper Proposition 7.10 (`identification-of-wall-R-matrices:label`, L5556–L5562)]
    Standing assumptions (§7.3): slope `m` lying generically on a single wall `w`.
    Dependencies: `Proposition 4.12`, `Theorem 4.14`, `Theorem 6.3`, `Proposition 7.9`,
    `OkounkovSmirnovStableEnvelopeLiterature` (`[OS22, Prop. 4]`).
    Claim: Let `RwMinus, RmReduced : ℕ → TensorVal` be the horizontal-degree decompositions of the
    reduced wall `R`-matrix `R_w^-` and reduced slope universal `R`-matrix `R_m^{+, '}` with
    `RwMinus 0 = RmReduced 0` (`= Id`). If at each degree `n ≥ 1`, under the induction hypothesis
    `∀ k < n, RwMinus k = RmReduced k`, their difference `RwMinus n - RmReduced n` is controlled by
    primitive coefficients `F_i ∈ BPos` satisfying `(pair F_i M) • hDiff = 0` for all `M ∈ BNeg`
    (with `hDiff ≠ 0` and `pair` nondegenerate by `Proposition 4.12`), then `RwMinus n = RmReduced n`
    for all `n : ℕ`, and multiplying by any diagonal Gaussian operator `qOmegaInv` yields
    `RwMinus_tot * qOmegaInv = RmReduced_tot * qOmegaInv`. -/
def Prop_7_10_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hPT : PT25PadurariuHLSWindowLiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    {BPos BNeg TensorAlg : Type}
    [AddCommGroup BPos] [Module F BPos] [Module.Finite F BPos]
    [AddCommGroup BNeg] [Module F BNeg] [Module.Finite F BNeg]
    [Ring TensorAlg] [Algebra F TensorAlg]
    (pair : BPos →ₗ[F] BNeg →ₗ[F] F) (hDiff : EndAlg)
    (RwMinus RmReduced : ℕ → TensorAlg)
    (primCoeff : ℕ → BPos)
    (embedPrim : ℕ → (BPos →ₗ[F] TensorAlg))
    (qOmegaInv : TensorAlg),
    (∀ x : BPos, (∀ y : BNeg, pair x y = 0) → x = 0) →
    (∀ y : BNeg, (∀ x : BPos, pair x y = 0) → y = 0) →
    hDiff ≠ 0 →
    RwMinus 0 = RmReduced 0 →
    (∀ n : ℕ, 0 < n →
      (∀ k : ℕ, k < n → RwMinus k = RmReduced k) →
      RwMinus n - RmReduced n = embedPrim n (primCoeff n) ∧
      ∀ M : BNeg, (pair (primCoeff n) M) • hDiff = 0) →
    (∀ n : ℕ, RwMinus n = RmReduced n) ∧
    (∀ N : ℕ,
      (∑ n ∈ Finset.range N, RwMinus n) * qOmegaInv =
        (∑ n ∈ Finset.range N, RmReduced n) * qOmegaInv)

/-- [Paper Theorem 7.11 (`isomorphism-of-slope-wall-quasi-triangular:label`, L5605–L5611)]
    Standing assumptions (§7.3): slope `m ∈ ℝ^I` lying generically on a single wall `w`.
    Dependencies: `Proposition 7.9`, `Proposition 7.10`.
    Claim: Combining the localised wall Hopf isomorphism of `Proposition 7.9` with the universal
    `R`-matrix identity `R_w^- q^{-Ω} = R_m^+` of `Proposition 7.10` yields a quasi-triangular
    `𝔽`-Hopf algebra isomorphism `(ℬ_m, R_m^+) ≅ (U_q^{MO}(g_w), R_w^- q^{-Ω})` intertwining
    actions over `K(w)`. -/
def Thm_7_11_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hPT : PT25PadurariuHLSWindowLiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ) (WallLoc WallCartanLoc : Subalgebra F EndAlg)
    {TensorRep : Type} [Ring TensorRep] (RmPlus RwMinus qOmegaInv : TensorRep),
    pkg.bSlopePosNor m = (pkg.moWall m).wallPosNor →
    pkg.bSlopeNegNor m = (pkg.moWall m).wallNegNor →
    Algebra.adjoin F (pkg.bSlopePosNor m : Set EndAlg) ⊔ WallCartanLoc ⊔
      Algebra.adjoin F (pkg.bSlopeNegNor m : Set EndAlg) = pkg.bSlopeLoc m →
    Algebra.adjoin F ((pkg.moWall m).wallPosNor : Set EndAlg) ⊔ WallCartanLoc ⊔
      Algebra.adjoin F ((pkg.moWall m).wallNegNor : Set EndAlg) = WallLoc →
    RmPlus = RwMinus * qOmegaInv →
    (∃ isoQT : pkg.bSlopeLoc m ≃ₐ[F] WallLoc,
      (∀ x : pkg.bSlopeLoc m, (isoQT x : EndAlg) = x.1) ∧ RmPlus = RwMinus * qOmegaInv)

/-- [Paper Proposition 7.12 (`integrality-for-R-matrix:label`, L5616–L5618 & L5631–L5675)]
    Standing assumptions (§7.3.1): arbitrary slope `m ∈ ℝ^I` (possibly on multiple resonant walls).
    Dependencies: `Theorem 4.20`, `Theorem 7.11`, `NegutShuffleAndDoubleKHALiterature` (`[N22, N26]`).
    Claim:
    (1) Broken-line catty-corner single-resonance lemma (`L5631–L5649`): let `K : Subring ℝ` contain
        the endpoint coordinates `p : Q.V → K` (`p ∈ {a, b}`, e.g. `K = ℚ(a_i, b_i)`), and let
        `c : Q.V → ℝ` lie on no nontrivial `K`-affine hyperplane through `p`
        (`∀ v : Q.V → K, dotI v (c - p) = 0 → ∀ i, v i = 0`).
        Then at any point `x = p + s (c - p)` (`0 < s ≤ 1`), if two degree vectors `k, l ∈ ℕ^I` satisfy
        `dotI x k.toReal = (d : ℝ)` and `dotI x l.toReal = (e : ℝ)`, they must be proportional:
        `((d : ℝ) - dotI p k.toReal) * (l i : ℝ) = ((e : ℝ) - dotI p l.toReal) * (k i : ℝ)` for all `i ∈ I`;
    (2) Integral `K`-theory lattice preservation under ordered wall factorisation (`L5670–L5675`):
        for any `𝔽`-vector space `KW12` and integral `KTpt`-lattice `LatInt : Submodule pkg.rings.KTpt KW12`,
        if every generic wall factor `R_r : KW12 →ₗ[F] KW12` (`r : List (KW12 →ₗ[F] KW12)`) preserves
        `LatInt` (`Theorem 7.11`) and `qOmegaInv : KW12 →ₗ[F] KW12` preserves `LatInt`, then the
        ordered composite `(r.foldr LinearMap.comp LinearMap.id).comp qOmegaInv` preserves `LatInt`. -/
def Prop_7_12_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hPT : PT25PadurariuHLSWindowLiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg),
    (∀ (K : Subring ℝ) (p : Q.V → K) (c : Q.V → ℝ) (s : ℝ) (k l : DimVec Q) (d e : ℤ),
      0 < s →
      (∀ v : Q.V → K,
        dotI (fun i => (v i : ℝ)) (fun i => c i - (p i : ℝ)) = 0 → ∀ i : Q.V, v i = 0) →
      dotI (fun i => (p i : ℝ) + s * (c i - (p i : ℝ))) k.toReal = (d : ℝ) →
      dotI (fun i => (p i : ℝ) + s * (c i - (p i : ℝ))) l.toReal = (e : ℝ) →
      ∀ i : Q.V,
        ((d : ℝ) - dotI (fun j => (p j : ℝ)) k.toReal) * (l i : ℝ) =
          ((e : ℝ) - dotI (fun j => (p j : ℝ)) l.toReal) * (k i : ℝ)) ∧
    (∀ {KW12 : Type} [AddCommGroup KW12] [Module F KW12]
      (LatInt : Submodule pkg.rings.KTpt KW12)
      (wallFactors : List (KW12 →ₗ[F] KW12))
      (qOmegaInv : KW12 →ₗ[F] KW12),
      (∀ op ∈ wallFactors, ∀ z ∈ LatInt, op z ∈ LatInt) →
      (∀ z ∈ LatInt, qOmegaInv z ∈ LatInt) →
      ∀ z ∈ LatInt,
        ((wallFactors.foldr LinearMap.comp LinearMap.id).comp qOmegaInv) z ∈ LatInt)

/-- [Paper Theorem 7.13 (`main-theorem-just-localised-algebra`, L5686–L5692, eq. 228)]
    Standing assumptions (§7.4): generic slope `m ∈ ℝ^I`; `Δ_{(m)}(F) = [∏^→_{μ > 0} (R_{m + μ θ}^-)^{-1}] Δ(F) [...]^{-1}`.
    Dependencies: `Theorem 3.7`, `Theorem 5.10`, `Theorem 7.1`, `Proposition 7.10`,
    `Theorem 7.11`, `Proposition 7.12`.
    Claim:
    (1) Under the hypotheses of `Theorem 7.1`, `pkg.moLoc.carrier = pkg.aExt`, giving a canonical
        `𝔽`-algebra isomorphism `isoHopfLoc : pkg.moLoc.carrier ≃ₐ[F] pkg.aExt` intertwining the
        faithful action on `EndAlg` (`Theorem 3.7`);
    (2) Sectorwise matching of `Δ_m^{MO}` and `Δ_{(m)}` (`L5707–L5719`): whenever on a representation
        sector `TensorRep`, `deltaInfMO = deltaDrinfeld` (`Theorem 5.10`) and every active wall factor
        satisfies `rSlopeInv r = rWallPlus r` (`Proposition 7.10` & `Theorem 7.11`), conjugating by
        the invertible ordered wall product `∏^→ r` yields identical coproduct operators
        `P * deltaInfMO f * P⁻¹ = P' * deltaDrinfeld f * (P')⁻¹` for every `f`. -/
def Thm_7_13_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hPT : PT25PadurariuHLSWindowLiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ),
    (∀ t : ℝ,
      (pkg.bSlopePosInt (fun i => m i + t * stabilityTheta Q i) : Set EndAlg) ⊆
        ((pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallPosNor : Set EndAlg) ∧
      (pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallNegInt ≤
        pkg.bSlopeNegInt (fun i => m i + t * stabilityTheta Q i) ∧
      (pkg.bSlopeNegInt (fun i => m i + t * stabilityTheta Q i) : Set EndAlg) ⊆
        ((pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallNegNor : Set EndAlg)) →
    pkg.moLoc.cartanHalf = pkg.aCartanExtLoc →
    (∃ isoHopfLoc : pkg.moLoc.carrier ≃ₐ[F] pkg.aExt,
      ∀ x : pkg.moLoc.carrier, (isoHopfLoc x : EndAlg) = x.1) ∧
    (∀ {TensorRep : Type} [Ring TensorRep]
      (deltaInfMO deltaDrinfeld : EndAlg → TensorRep)
      (rWallPlus rSlopeInv : List TensorRepˣ),
      deltaInfMO = deltaDrinfeld →
      rWallPlus = rSlopeInv →
      ∀ x : EndAlg,
        ((rWallPlus.prod : TensorRepˣ) : TensorRep) * deltaInfMO x *
            (((rWallPlus.prod : TensorRepˣ)⁻¹ : TensorRepˣ) : TensorRep) =
          ((rSlopeInv.prod : TensorRepˣ) : TensorRep) * deltaDrinfeld x *
            (((rSlopeInv.prod : TensorRepˣ)⁻¹ : TensorRepˣ) : TensorRep))

/-- [Paper Proposition 7.14 (`isomorphism-of-integral-wall-subalgebra:proposition`, L5732–L5739)]
    Standing assumptions (§7.5): `ℬ_m^{ℤ, nor} := Im(ℬ_m^{+, ℤ, nor} ⊗ KTpt[h_{i, ±0}^{±1}] ⊗ (ℬ_m^{+, nilp, ℤ, nor})^{op} → ℬ_m)`.
    Dependencies: `Proposition 5.6`, `Theorem 5.12`, `Theorem 5.13`, `Theorem 7.1`, `Theorem 7.11`, `Proposition 7.12`.
    Claim:
    (1) Whenever on a generic wall `m`, `pkg.bSlopePosNor m = (pkg.moWall m).wallPosNor`,
        `pkg.bSlopeNegNor m = (pkg.moWall m).wallNegNor`, and `(pkg.moWall m).wallNor` is generated
        by `(pkg.moWall m).wallPosNor`, `normaliseSubalgebra KTpt KTptNor (pkg.moWall m).wallCartanInt`,
        and `(pkg.moWall m).wallNegNor` (by integral mixed straightening of `Proposition 5.6`), the
        normalised integral slope subalgebra
        `bFullNor := pkg.bSlopePosNor m ⊔ normaliseSubalgebra pkg.rings.KTpt pkg.rings.KTptNor (pkg.moWall m).wallCartanInt ⊔ pkg.bSlopeNegNor m`
        coincides with `(pkg.moWall m).wallNor`, yielding a `KTptNor`-algebra isomorphism
        `bFullNor ≃ₐ[pkg.rings.KTptNor] (pkg.moWall m).wallNor`;
    (2) YBE recursion normalisation of reduced `R`-matrix components (`L5741`): for every nonzero
        degree `n : DimVec Q` (`0 < n.totalDim`) and any `KTptNor`-submodule `TensorNor` of an `𝔽`-module
        `TensorMod`, if `((1 : F) - (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ))) • Rn ∈ TensorNor`,
        then `Rn ∈ TensorNor`. -/
def Prop_7_14_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (_hPT : PT25PadurariuHLSWindowLiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ),
    (pkg.bSlopePosNor m = (pkg.moWall m).wallPosNor →
      pkg.bSlopeNegNor m = (pkg.moWall m).wallNegNor →
      (pkg.moWall m).wallPosNor ⊔
        normaliseSubalgebra pkg.rings.KTpt pkg.rings.KTptNor (pkg.moWall m).wallCartanInt ⊔
        (pkg.moWall m).wallNegNor = (pkg.moWall m).wallNor →
      let bFullNor : Subalgebra pkg.rings.KTptNor EndAlg :=
        pkg.bSlopePosNor m ⊔
          normaliseSubalgebra pkg.rings.KTpt pkg.rings.KTptNor (pkg.moWall m).wallCartanInt ⊔
          pkg.bSlopeNegNor m
      bFullNor = (pkg.moWall m).wallNor ∧
      ∃ isoWallNor : bFullNor ≃ₐ[pkg.rings.KTptNor] (pkg.moWall m).wallNor,
        ∀ x : bFullNor, (isoWallNor x : EndAlg) = x.1) ∧
    (∀ {TensorMod : Type} [AddCommGroup TensorMod] [Module F TensorMod]
      (TensorNor : Submodule pkg.rings.KTptNor TensorMod)
      (n : DimVec Q) (Rn : TensorMod),
      0 < n.totalDim →
      ((1 : F) - (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ))) • Rn ∈ TensorNor →
      Rn ∈ TensorNor)

end Paper.Statements.Sec7
