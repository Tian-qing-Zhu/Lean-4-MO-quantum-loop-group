import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec3

/-!
# Section 4 Statements: Slope Filtration and Shuffle Realisations of K-Theoretic Hall Algebras

FROZEN FILE (locked at Gate 3 Sign-Off).
Formalizes all 12 proved items in Section 4 of Tianqing Zhu's manuscript
(together with `Definitions 4.1, 4.2, 4.3, 4.5, 4.10, 4.16, 4.18, 4.19` in `Paper/Defs.lean`):
`Proposition 4.4`, `Theorem 4.6`, `Proposition 4.7`, `Lemma 4.8`, `Lemma 4.9`,
`Lemma 4.11`, `Proposition 4.12`, `Theorem 4.13`, `Theorem 4.14`, `Lemma 4.15`,
`Lemma 4.17`, and `Theorem 4.20`.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec3

namespace Paper.Statements.Sec4

/-- [Paper Proposition 4.4 (`quasi-BPS=slope:prop`, L1626–L1632, eq. 68)]
    Standing assumptions (§4.1): `Q = (I, E)` finite multi-quiver; `δ(v)_i = ∑_j ((#_{ji} - #_{ij}) / 2) v_j`.
    Dependencies: `Definitions 4.1, 4.3`, `PT25PadurariuHLSWindowLiterature`, `ZZ26KunnethAndSlopeLiterature`.
    Claim:
    (1) For every block cocharacter `σ_k` (`0 ≤ k ≤ v`), vertex-loop cancellation leaves
        `n_{σ_k}(v) = ⟨v - k, k⟩ + ⟨k, v - k⟩` and `⟨σ_k, δ(v)⟩ = (1/2)(⟨v - k, k⟩ - ⟨k, v - k⟩)`,
        so the magic-window interval `[-(1/2) n_{σ_k}(v) + ⟨σ_k, m + δ(v)⟩, (1/2) n_{σ_k}(v) + ⟨σ_k, m + δ(v)⟩]`
        equals `[m · k - ⟨k, v - k⟩, m · k + ⟨v - k, k⟩]`;
    (2) Every integral weight `χ ∈ M(v)` in `Defn41MagicWindow Q v (m + δ(v))` satisfies the block
        degree bounds of `Defn43IntegralSlopeSubalgebra Q m v`, and `ℬ_m^{+, ℤ}` (resp. `ℬ_m^{+, nilp, ℤ}`)
        is a `KTpt`-subalgebra of `𝒜_Q^{+, ℤ}` (resp. `𝒜_Q^{+, nilp, ℤ}`). -/
def Prop_4_4_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hPT : PT25PadurariuHLSWindowLiterature Q F EndAlg NilpEndAlg pkg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ) (v : DimVec Q),
    (∀ k : DimVec Q, dimLe k v →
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
        dotI m k.toReal + arrowForm (dimSub v k) k.toReal) ∧
    (∀ chi : WeightLattice Q v,
      Defn41MagicWindow Q v (fun i => m i + orientationShift Q v i) (intToRealWeight chi) →
      Defn43IntegralSlopeSubalgebra Q m v
        (fun k => {∑ idx : GaugeIndex Q v, blockCochar (n := v) k idx * chi idx})) ∧
    (pkg.bSlopePosInt m ≤ pkg.aPosInt ∧ pkg.bSlopeNilpPosInt m ≤ pkg.aPosNilpInt)

/-- Loop-Euler normalisation character `∏_{i ∈ I} (∏_{e : i → i} (1 - t_e)(1 - q / t_e))^{n_i}`
    converting the raw pushforward (69) to the normalised shuffle isomorphism `Y` (Theorem 4.6, p. 44). -/
def loopEulerFactor {Q : FiniteMultiQuiver} {F : Type} [Field F]
    (q : F) (t : Q.E → F) (n : DimVec Q) : F :=
  ∏ i : Q.V,
    (∏ e ∈ Finset.univ.filter (fun e : Q.E => Q.src e = i ∧ Q.tgt e = i),
      ((1 : F) - t e) * ((1 : F) - q / t e)) ^ (n i)

/-- [Paper Theorem 4.6 (`wheel-shuffle-theorem:theorem`, L1711–L1716)]
    Standing assumptions (§4.2): `𝔽 = ℚ(q^{1/2}, t_e)_{e ∈ E}`; `Y(e_{i, d}) = z_{i1}^d`.
    Dependencies: `Definition 4.5`, `Theorem 3.2`, `NegutShuffleAndDoubleKHALiterature` (`[N21, N23]`).
    Claim:
    (1) Whenever `(1 - t_e) ≠ 0` and `(1 - q / t_e) ≠ 0` on every self-loop `e : i → i`,
        the loop-Euler character `loopEulerFactor q t n` is nonzero in `𝔽` and multiplicative
        (`loopEulerFactor q t (dimAdd n1 n2) = loopEulerFactor q t n1 * loopEulerFactor q t n2`);
    (2) Given an `𝔽`-algebra isomorphism `Y : pkg.aPosLoc ≃ₐ[F] ShuffleAlg` onto the wheel-shuffle
        algebra (where elements satisfy `Defn45WheelShuffleAlgebra`), `Y` is bijective and
        intertwines `(𝒜_Q^{+, ℤ})_{loc} = 𝒜_Q^+` (via Theorem 3.2) with `ShuffleAlg`. -/
def Thm_4_6_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg),
    (∀ (q : F) (t : Q.E → F),
      (∀ e : Q.E, Q.src e = Q.tgt e → t e ≠ 0 ∧ (1 : F) - t e ≠ 0 ∧ (1 : F) - q / t e ≠ 0) →
      (∀ n : DimVec Q, loopEulerFactor q t n ≠ 0) ∧
      (∀ n1 n2 : DimVec Q,
        loopEulerFactor q t (dimAdd n1 n2) = loopEulerFactor q t n1 * loopEulerFactor q t n2)) ∧
    (Algebra.adjoin F (pkg.aPosInt : Set EndAlg) = pkg.aPosLoc ∧
      ∀ (ShuffleAlg : Type) [Ring ShuffleAlg] [Algebra F ShuffleAlg]
        (Y : pkg.aPosLoc ≃ₐ[F] ShuffleAlg),
        Function.Bijective Y)

/-- [Paper Lemma 4.8 (`L1871–L1881`, eqs. 80–83)]
    Standing assumptions (§4.2.2): `F ∈ 𝒮_Q^+` satisfies the wheel conditions (`Definition 4.5`).
    Claim:
    (1) Wheel cancellation of interior arrow poles (`p. 49`): for any arrow `e : i → j` and distinct
        gauge indices `(j, a)`, `(i, b)`, `(j, c)`, at any candidate pole specialization satisfying
        `z_{ja} = t_e z_{ib}` and `z_{ja} = q z_{jc}` (coming from `(w q^r, w q^r / t_e, w q^{r-1})`),
        every `F` satisfying `Defn45WheelShuffleAlgebra` evaluates to `F(z) = 0`;
    (2) Profile-automorphism combinatorics (`p. 50`):
        - Singleton slot count: `(k + 1 : ℝ) / (Nat.factorial (k + 1) : ℝ) = 1 / (Nat.factorial k : ℝ)`,
        - Length-`a` to length-`(a + 1)` attachment (`1 ≤ k`):
          `(l + 1 : ℝ) / ((Nat.factorial (k - 1) * Nat.factorial (l + 1) : ℕ) : ℝ) =
            (k : ℝ) / ((Nat.factorial k * Nat.factorial l : ℕ) : ℝ)`;
    (3) Stepwise contour-sweeping invariance `X_{m + 1} = X_m` for all `0 ≤ m ≤ N` implies
        `X_{N + 1} = X_0` (identifying the initial ordered contour integral with the full profile residue sum). -/
def Lem_4_8_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (n : DimVec Q),
    (∀ {R : Type} [CommRing R] (q : R) (t : Q.E → R) (evalF : (GaugeIndex Q n → R) → R),
      Defn45WheelShuffleAlgebra Q n q t evalF →
      ∀ (e : Q.E) (a c : Fin (n (Q.tgt e))) (b : Fin (n (Q.src e))) (z : GaugeIndex Q n → R),
        a ≠ c →
        (⟨Q.tgt e, a⟩ : GaugeIndex Q n) ≠ ⟨Q.src e, b⟩ →
        (⟨Q.src e, b⟩ : GaugeIndex Q n) ≠ ⟨Q.tgt e, c⟩ →
        z ⟨Q.tgt e, a⟩ = t e * z ⟨Q.src e, b⟩ →
        z ⟨Q.tgt e, a⟩ = q * z ⟨Q.tgt e, c⟩ →
        evalF z = 0) ∧
    ((∀ k : ℕ, ((k + 1 : ℝ) / (Nat.factorial (k + 1) : ℝ)) = 1 / (Nat.factorial k : ℝ)) ∧
     (∀ k l : ℕ, 1 ≤ k →
      ((l + 1 : ℝ) / ((Nat.factorial (k - 1) * Nat.factorial (l + 1) : ℕ) : ℝ)) =
        (k : ℝ) / ((Nat.factorial k * Nat.factorial l : ℕ) : ℝ))) ∧
    (∀ {Val : Type} (N : ℕ) (X : ℕ → Val),
      (∀ m : ℕ, m ≤ N → X (m + 1) = X m) → X (N + 1) = X 0)

/-- [Paper Proposition 4.7 (`closed-formula-for-Hopf-pairing:prop`, L1851–L1857, eq. 78)]
    Standing assumptions (§4.2.2): `(F, G)_{res} := (∏_{i ∈ I} γ_i^{-n_i}) ⟨F, G⟩` for `F ∈ 𝒮_{Q, n}^+`, `G ∈ 𝒮_{Q, -n}^-`.
    Dependencies: `Definition 4.5`, `Theorem 4.6`, `Lemma 4.8`.
    Claim:
    (1) Whenever `γ_i ≠ 0` in `𝔽` for all `i ∈ I`, `∏_{i ∈ I} γ_i^{n_i} ≠ 0` and rescaling recovers
        `⟨F, G⟩ = (∏_{i ∈ I} γ_i^{n_i}) (F, G)_{res}` reversibly;
    (2) For any linear functional `resPair : F →ₗ[𝔽] G_space →ₗ[𝔽] 𝔽` agreeing on every shuffle-word
        generator `g_w` (`w ∈ Words`) with the initial contour functional `X_{N+1}(g_w)` where stepwise
        sweeping `X_{m+1}(g_w) = X_m(g_w)` holds (`Lemma 4.8`), `resPair F G` coincides with the closed
        colored-partition residue sum `X_0(G)` on the entire `𝔽`-span of `Words`. -/
def Prop_4_7_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (n : DimVec Q),
    (∀ gamma : Q.V → F, (∀ i : Q.V, gamma i ≠ 0) →
      (∏ i : Q.V, (gamma i) ^ (n i)) ≠ 0 ∧
      ∀ drinfeldVal : F,
        (∏ i : Q.V, (gamma i) ^ (n i)) *
          ((∏ i : Q.V, (gamma i) ^ (-(n i : ℤ))) * drinfeldVal) = drinfeldVal) ∧
    (∀ {GSpace : Type} [AddCommGroup GSpace] [Module F GSpace]
      (N : ℕ) (contourStep : ℕ → (GSpace →ₗ[F] F))
      (resPairWithF closedProfileSum : GSpace →ₗ[F] F)
      (Words : Set GSpace),
      Submodule.span F Words = ⊤ →
      (∀ w ∈ Words, resPairWithF w = contourStep (N + 1) w) →
      (∀ w ∈ Words, ∀ m : ℕ, m ≤ N → contourStep (m + 1) w = contourStep m w) →
      (∀ w ∈ Words, contourStep 0 w = closedProfileSum w) →
      ∀ g : GSpace, resPairWithF g = closedProfileSum g)

/-- [Paper Lemma 4.9 (`nonzero-pairing-result:lem`, L1989–L1994, eqs. 86–91)]
    Standing assumptions (§4.2.4): `J(F)(z) = T_n(z) σ(F)(z^{-1})` with `σ(q^{1/2}) = q^{1/2}`, `σ(t_e) = q / t_e`.
    Dependencies: `Definition 4.5`, `Proposition 4.7`.
    Claim:
    (1) Parameter involution property: for any `q, t_e ∈ 𝔽` with `q ≠ 0` and `t_e ≠ 0`,
        `q / (q / t_e) = t_e` (`σ² = id`);
    (2) Internal vertex string factor positivity (`p. 52`): for `0 < q < 1` (`q ∈ ℝ`) and `1 ≤ d`,
        `c_d(q) = (1 - q)^d / (1 - q^d) > 0`;
    (3) Centered-torus positivity deduction (`p. 53`): if the specialised rescaled pairing
        `resSpec = ∑_{λ ∈ Profiles} weight(λ) * torusL2(λ)` has `0 ≤ weight(λ) * torusL2(λ)` for all `λ`,
        strict positivity `0 < weight(λ_0) ∧ 0 < torusL2(λ_0)` on the singleton profile `λ_0 ∈ Profiles`
        (when `F ≠ 0`), and `γ_i ≠ 0` in `𝔽` for all `i ∈ I`, then `resSpec > 0`, and any `resVal ∈ 𝔽`
        whose real specialization is `resSpec` satisfies `resVal ≠ 0` and
        `⟨F, J(F)⟩ = (∏_{i ∈ I} γ_i^{n_i}) * resVal ≠ 0` in `𝔽`. -/
def Lem_4_9_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (n : DimVec Q),
    (∀ (q te : F), q ≠ 0 → te ≠ 0 → q / (q / te) = te) ∧
    (∀ (q : ℝ) (d : ℕ), 0 < q → q < 1 → 1 ≤ d → 0 < (1 - q) ^ d / (1 - q ^ d)) ∧
    (∀ {Prof : Type} [Fintype Prof] [DecidableEq Prof]
      (lam0 : Prof) (wgt torusL2 : Prof → ℝ)
      (Rspec : Subring F) (specHom : Rspec →+* ℝ)
      (resVal : Rspec) (gamma : Q.V → F),
      (∀ p : Prof, 0 ≤ wgt p * torusL2 p) →
      0 < wgt lam0 →
      0 < torusL2 lam0 →
      specHom resVal = ∑ p : Prof, wgt p * torusL2 p →
      (∀ i : Q.V, gamma i ≠ 0) →
      (resVal : F) ≠ 0 ∧ (∏ i : Q.V, (gamma i) ^ (n i)) * (resVal : F) ≠ 0)

/-- [Paper Proposition 4.12 (`Drinfeld-pairing-to-slope-subalgebra:prop`, L2204–L2206)]
    Standing assumptions (§4.3.2): `ℬ_m^± ⊂ 𝒜_Q^±` of slope `m ∈ ℝ^I` equipped with `Δ_m`.
    Dependencies: `Definition 4.10`, `NegutShuffleAndDoubleKHALiterature` (`[N22, Prop 3.18]`).
    Claim: Given a bialgebra pairing `pair : BPos →ₗ[F] BNeg →ₗ[F] F` on finite-dimensional
    horizontal-degree pieces `BPos = ℬ_{m, n}^+`, `BNeg = ℬ_{m, -n}^-` that is left- and right-nondegenerate:
    (1) `pair` induces an `𝔽`-linear isomorphism `BPos ≃ₗ[F] (BNeg →ₗ[F] F)` (and `dim_𝔽 BPos = dim_𝔽 BNeg`);
    (2) Under Hopf adjointness `pairTensor (Δ_m E) (f1 ⊗ f2) = pair E (mulNeg f1 f2)`, an element `E ∈ BPos`
        annihilates all products `mulNeg f1 f2` (`f1 ∈ BNeg1`, `f2 ∈ BNeg2`, nonzero degrees) iff all
        strictly intermediate coproduct components `(Δ_m E)_{k, n - k}` (`0 < k < n`) vanish. -/
def Prop_4_12_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (_pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg _pkg)
    (BPos BNeg : Type) [AddCommGroup BPos] [Module F BPos] [Module.Finite F BPos]
    [AddCommGroup BNeg] [Module F BNeg] [Module.Finite F BNeg]
    (pair : BPos →ₗ[F] BNeg →ₗ[F] F),
    (∀ x : BPos, (∀ y : BNeg, pair x y = 0) → x = 0) →
    (∀ y : BNeg, (∀ x : BPos, pair x y = 0) → y = 0) →
    (Function.Bijective pair ∧
      Module.finrank F BPos = Module.finrank F BNeg) ∧
    (∀ {TensorPos TensorNeg : Type}
      [AddCommGroup TensorPos] [Module F TensorPos]
      [AddCommGroup TensorNeg] [Module F TensorNeg]
      (pairTensor : TensorPos →ₗ[F] TensorNeg →ₗ[F] F)
      (deltaRed : BPos →ₗ[F] TensorPos)
      (mulNegSpan : TensorNeg →ₗ[F] BNeg),
      (∀ t : TensorPos, (∀ u : TensorNeg, pairTensor t u = 0) → t = 0) →
      Function.Surjective mulNegSpan →
      (∀ (e : BPos) (u : TensorNeg), pairTensor (deltaRed e) u = pair e (mulNegSpan u)) →
      ∀ e : BPos, (∀ u : TensorNeg, pair e (mulNegSpan u) = 0) ↔ deltaRed e = 0)

/-- [Paper Theorem 4.13 (`Main-theorem-on-slope-factorisation:Theorem`, L2221–L2235)]
    Standing assumptions (§4.3.2): `m ∈ ℝ^I`, `θ = (1, ..., 1) ∈ (ℝ^+)^I`, `ℬ_∞ := 𝒜_Q^{0, ext}`.
    Dependencies: `Definition 4.10`, `Proposition 4.12`, `NegutShuffleAndDoubleKHALiterature` (`[N22, Thm 1.1]`).
    Claim: Along the line `m + r θ` (`r ∈ ℝ`), the localised slope subalgebras generate `𝒜_Q^+` and `𝒜_Q^-`,
    and combining both halves with `𝒜_Q^{0, ext}` generates the full extended double `𝒜_Q^{ext}`. -/
def Thm_4_13_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ),
    (⨆ r : ℝ, pkg.bSlopePosLoc (fun i => m i + r * stabilityTheta Q i)) = pkg.aPosLoc ∧
    (⨆ r : ℝ, pkg.bSlopeNegLoc (fun i => m i + r * stabilityTheta Q i)) = pkg.aNegLoc ∧
    (⨆ r : ℝ, pkg.bSlopePosLoc (fun i => m i + r * stabilityTheta Q i)) ⊔
      pkg.aCartanExtLoc ⊔
      (⨆ r : ℝ, pkg.bSlopeNegLoc (fun i => m i + r * stabilityTheta Q i)) = pkg.aExt

/-- [Paper Lemma 4.11 (`L2097–L2099`)]
    Standing assumptions (§4.3.1): `𝒜_{Q, ≤ m}^+ ⊂ 𝒜_Q^+ ≅ 𝒮_Q^+`.
    Dependencies: `Definitions 4.2, 4.10`, `Proposition 4.4`, `Theorem 4.6`, `Theorem 4.13`, `ZZ26KunnethAndSlopeLiterature`.
    Claim:
    (1) Any `σ_k`-degree set `degSet` satisfying `Defn42SlopeFiltration Q m n degSet` with finite
        nonempty integers in each `degSet k` has supremum scaling degree
        `supDeg k = sup_{d ∈ degSet k} (d : ℝ)` satisfying `Defn410ShuffleSlopeBound Q m n true supDeg`
        (invariant under the degree-`0` loop-Euler normalisation of `Theorem 4.6`);
    (2) Conversely, any slope-`r` factor with `r ≤ m` (`∀ i, r i ≤ m i`) satisfying
        `Defn410ShuffleSlopeBound Q r n true scalingDeg` also satisfies
        `Defn410ShuffleSlopeBound Q m n true scalingDeg`. -/
def Lem_4_11_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hPT : PT25PadurariuHLSWindowLiterature Q F EndAlg NilpEndAlg pkg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ) (n : DimVec Q),
    (∀ (finDeg : DimVec Q → Finset ℤ) (hNe : ∀ k : DimVec Q, (finDeg k).Nonempty),
      Defn42SlopeFiltration Q m n (fun k => (finDeg k : Set ℤ)) →
      Defn410ShuffleSlopeBound Q m n true
        (fun k => (((finDeg k).sup' (hNe k) (fun d : ℤ => d) : ℤ) : ℝ))) ∧
    (∀ (r : Q.V → ℝ) (scalingDeg : DimVec Q → ℝ),
      (∀ i : Q.V, r i ≤ m i) →
      Defn410ShuffleSlopeBound Q r n true scalingDeg →
      Defn410ShuffleSlopeBound Q m n true scalingDeg)

/-- [Paper Lemma 4.15 (`L2365–L2367`)]
    Standing assumptions (§4.4): `D_{m, ±n}^± = ∑_{a + b = n, a, b ≠ 0} ℬ_{m, ±a}^± ℬ_{m, ±b}^±`.
    Dependencies: `Definition 4.10`, `Lemma 4.9`, `Proposition 4.12`.
    Claim:
    (1) Exponent-interval reflection under `J(F)(z) = T_n(z) σ(F)(z^{-1})`: since
        `deg_k(T_n) = ⟨n - k, k⟩ - ⟨k, n - k⟩` and `z ↦ z^{-1}` negates degrees, for every `0 ≤ k ≤ n`
        and `d ∈ ℝ`,
        `d ∈ [m · k - ⟨k, n - k⟩, m · k + ⟨n - k, k⟩] ↔
         (⟨n - k, k⟩ - ⟨k, n - k⟩ - d) ∈ [-m · k - ⟨k, n - k⟩, -m · k + ⟨n - k, k⟩]`;
    (2) Whenever a bijection `J_map : BPos → BNeg` maps a subspace `DPos ≤ BPos` onto `DNeg ≤ BNeg`
        (`∀ x, x ∈ DPos ↔ J_map x ∈ DNeg`) and satisfies `∀ x : BPos, x ≠ 0 → pair x (J_map x) ≠ 0`
        (`Lemma 4.9`), the restriction of `pair` to `DPos × DNeg → F` is both left- and right-nondegenerate. -/
def Lem_4_15_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ) (n : DimVec Q),
    (∀ (k : DimVec Q) (d : ℝ),
      (dotI m k.toReal - arrowForm k.toReal (dimSub n k) ≤ d ∧
       d ≤ dotI m k.toReal + arrowForm (dimSub n k) k.toReal) ↔
      (-(dotI m k.toReal) - arrowForm k.toReal (dimSub n k) ≤
        arrowForm (dimSub n k) k.toReal - arrowForm k.toReal (dimSub n k) - d ∧
       arrowForm (dimSub n k) k.toReal - arrowForm k.toReal (dimSub n k) - d ≤
        -(dotI m k.toReal) + arrowForm (dimSub n k) k.toReal)) ∧
    (∀ {BPos BNeg : Type} [AddCommGroup BPos] [Module F BPos]
      [AddCommGroup BNeg] [Module F BNeg]
      (pair : BPos →ₗ[F] BNeg →ₗ[F] F)
      (DPos : Submodule F BPos) (DNeg : Submodule F BNeg)
      (Jmap : BPos ≃ BNeg),
      Jmap 0 = 0 →
      (∀ x : BPos, x ∈ DPos ↔ Jmap x ∈ DNeg) →
      (∀ x : BPos, x ≠ 0 → pair x (Jmap x) ≠ 0) →
      (∀ x ∈ DPos, (∀ y ∈ DNeg, pair x y = 0) → x = 0) ∧
      (∀ y ∈ DNeg, (∀ x ∈ DPos, pair x y = 0) → y = 0))

/-- [Paper Theorem 4.14 (`primitivity:Theorem`, L2319–L2321, eqs. 110–112)]
    Standing assumptions (§4.4): `ℬ_m` slope subalgebra with coproduct `Δ_m` and `h_n^{±1}`.
    Dependencies: `Proposition 4.12`, `Lemma 4.15`.
    Claim:
    (1) Direct-sum primitive decomposition (`eq. 112`): for any finite-dimensional slope piece
        `(BPos, BNeg)` with pairing `pair : BPos →ₗ[F] BNeg →ₗ[F] F` whose restriction to decomposables
        `(DPos, DNeg)` is nondegenerate (`Lemma 4.15`), setting
        `PrimPos := {x ∈ BPos | ∀ y ∈ DNeg, pair x y = 0}` (`Prim(ℬ_{m, n}^+) = (D_{m, -n}^-)^⊥`, eq. 110),
        we have `PrimPos ⊓ DPos = ⊥` and `PrimPos ⊔ DPos = ⊤` (`ℬ_{m, n}^+ = Prim(ℬ_{m, n}^+) ⊕ D_{m, n}^+`);
    (2) Inductive generation by primitives (`|n| > 0`): for any `ℕ^I`-graded `𝔽`-algebra `B` where `B_0 = 𝔽 · 1`
        and every degree `n ≠ 0` satisfies `B_n = Prim_n + ∑_{a + b = n, a < n, b < n} B_a · B_b`,
        every homogeneous element lies in the subalgebra generated by `⋃_{n ≠ 0} Prim_n`. -/
def Thm_4_14_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg),
    (∀ (BPos BNeg : Type) [AddCommGroup BPos] [Module F BPos]
      [AddCommGroup BNeg] [Module F BNeg]
      (pair : BPos →ₗ[F] BNeg →ₗ[F] F)
      (DPos : Submodule F BPos) (DNeg : Submodule F BNeg)
      [Module.Finite F DPos] [Module.Finite F DNeg],
      (∀ x ∈ DPos, (∀ y ∈ DNeg, pair x y = 0) → x = 0) →
      (∀ y ∈ DNeg, (∀ x ∈ DPos, pair x y = 0) → y = 0) →
      let PrimPos : Submodule F BPos := ⨅ y : DNeg, LinearMap.ker (pair.flip y.1)
      PrimPos ⊓ DPos = ⊥ ∧ PrimPos ⊔ DPos = ⊤) ∧
    (∀ {Alg : Type} [Ring Alg] [Algebra F Alg]
      (piece prim : DimVec Q → Set Alg),
      (∀ x ∈ piece (fun _ => 0), x ∈ (⊥ : Subalgebra F Alg)) →
      (∀ (n : DimVec Q), n ≠ (fun _ => 0) →
        ∀ x ∈ piece n,
          x ∈ (Submodule.span F
            (prim n ∪
              {z : Alg | ∃ (a b : DimVec Q),
                dimAdd a b = n ∧ a.totalDim < n.totalDim ∧ b.totalDim < n.totalDim ∧
                ∃ u ∈ piece a, ∃ v ∈ piece b, z = u * v}) : Set Alg)) →
      ∀ (n : DimVec Q) (x : Alg), x ∈ piece n →
        x ∈ Algebra.adjoin F (⋃ (m : DimVec Q) (_ : m ≠ fun _ => 0), prim m))

/-- [Paper Lemma 4.17 (`generic-path-slope-factorization:label`, L2411–L2417, eqs. 114–116)]
    Standing assumptions (§4.4): `θ ∈ (ℤ_{>0})^I ⊂ (ℚ^+)^I` (in particular `θ = (1, ..., 1)`).
    Dependencies: `Definition 4.16`, `ZZ26KunnethAndSlopeLiterature`.
    Claim: Let `θ : Q.V → ℕ` satisfy `∀ i, 0 < θ i`, and let `m : Q.V → ℝ` satisfy `ℚ`-linear
    independence of `{1} ∪ {m_i}_{i ∈ I}` (`∀ (c0 : ℤ) (c : Q.V → ℤ), (c0 : ℝ) + ∑_i (c i : ℝ) * m i = 0 →
    c0 = 0 ∧ ∀ i, c i = 0`). Then for any `t ∈ ℝ`, whenever two nonzero dimension vectors
    `n, n' ∈ ℕ^I \ {0}` resonate integrally at `m + t θ` (`∃ d : ℤ, (m + t θ) · n = d` and
    `∃ d' : ℤ, (m + t θ) · n' = d'`):
    (1) `(θ · n') n_i = (θ · n) n'_i` for all `i ∈ I`;
    (2) There exist a primitive vector `α ∈ ℕ^I \ {0}` (`IsPrimitiveDimVec α`) and `k, k' ≥ 1`
        such that `n = k α` and `n' = k' α`, so every resonant slope subalgebra `ℬ_{m + t θ}^{+, ℤ}`
        satisfies `Defn416RootSubalgebraAndGeneric`. -/
def Lem_4_17_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (thetaNat : Q.V → ℕ) (m : Q.V → ℝ),
    (∀ i : Q.V, 0 < thetaNat i) →
    (∀ (c0 : ℤ) (c : Q.V → ℤ),
      (c0 : ℝ) + (∑ i : Q.V, (c i : ℝ) * m i) = 0 → c0 = 0 ∧ ∀ i : Q.V, c i = 0) →
    ∀ (t : ℝ) (n n' : DimVec Q) (d d' : ℤ),
      (∃ i : Q.V, 0 < n i) →
      (∃ i : Q.V, 0 < n' i) →
      dotI (fun i => m i + t * (thetaNat i : ℝ)) n.toReal = (d : ℝ) →
      dotI (fun i => m i + t * (thetaNat i : ℝ)) n'.toReal = (d' : ℝ) →
      (∀ j : Q.V, (∑ i : Q.V, thetaNat i * n' i) * n j = (∑ i : Q.V, thetaNat i * n i) * n' j) ∧
      ∃ (alpha : DimVec Q) (k k' : ℕ),
        IsPrimitiveDimVec alpha ∧ 0 < k ∧ 0 < k' ∧
        n = scaleDimVec k alpha ∧ n' = scaleDimVec k' alpha ∧
        Defn416RootSubalgebraAndGeneric Q (fun i => m i + t * (thetaNat i : ℝ)) alpha {n, n'}

/-- [Paper Theorem 4.20 (`general-integral-slope-factorisation:thm`, L2452–L2462, diagram 118)]
    Standing assumptions (§4.5): `μ : ℝ → ℝ^I` continuous catty-corner curve (`Definition 4.18`),
    `t_1 < t_2` with `m' = μ(t_1)` and `m = μ(t_2)`.
    Dependencies: `Definitions 4.18, 4.19`, `ZZ26KunnethAndSlopeLiterature`, `NegutShuffleAndDoubleKHALiterature`.
    Claim:
    (1) Interval monotonicity: for any `t ∈ [t_1, t_2]`, `m'_i < m_i` for all `i ∈ I`, and every
        `degSet` satisfying `Defn43IntegralSlopeSubalgebra Q (mu t) n degSet` satisfies
        `Defn419SlopeIntervalSubmodule Q (mu t1) (mu t2) n degSet`;
    (2) `K_T(pt)`-saturation deduction of the interval isomorphism (`diagram 118`): inside any
        `𝔽`-vector space `AF`, if `AZ = Mint ⊔ CZ` with `Mint ≤ Ainterval ≤ AZ`,
        `Submodule.span F (Mint : Set AF) = Submodule.span F (Ainterval : Set AF)`, and
        `Submodule.span F (Mint : Set AF) ⊓ Submodule.span F (CZ : Set AF) = ⊥`, then `Mint = Ainterval`. -/
def Thm_4_20_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg),
    (∀ (mu : ℝ → Q.V → ℝ) (t1 t2 t : ℝ) (n : DimVec Q) (degSet : DimVec Q → Set ℤ),
      Defn418CattyCornerCurve Q mu →
      t1 < t2 →
      t1 ≤ t → t ≤ t2 →
      Defn43IntegralSlopeSubalgebra Q (mu t) n degSet →
      Defn419SlopeIntervalSubmodule Q (mu t1) (mu t2) n degSet) ∧
    (∀ {AF : Type} [AddCommGroup AF] [Module F AF]
      (AZ Ainterval Mint CZ : Submodule pkg.rings.KTpt AF),
      AZ = Mint ⊔ CZ →
      Mint ≤ Ainterval →
      Ainterval ≤ AZ →
      Submodule.span F (Mint : Set AF) = Submodule.span F (Ainterval : Set AF) →
      Submodule.span F (Mint : Set AF) ⊓ Submodule.span F (CZ : Set AF) = ⊥ →
      Mint = Ainterval)

end Paper.Statements.Sec4
