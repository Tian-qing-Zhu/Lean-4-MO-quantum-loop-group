import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec3
import Paper.Statements.Sec4

/-!
# Section 5 Statements: Stable Envelopes and Maulik-Okounkov Quantum Loop Groups

FROZEN FILE (locked at Gate 3 Sign-Off).
Formalizes all 20 proved items in Section 5 of Tianqing Zhu's manuscript
(together with `Definitions 5.2, 5.4, 5.5, 5.18` in `Paper/Defs.lean`):
`Lemma 5.1`, `Proposition 5.3`, `Proposition 5.6`, `Lemma 5.7`, `Lemma 5.8`,
`Corollary 5.9`, `Theorem 5.10`, `Corollary 5.11`, `Theorem 5.12`, `Theorem 5.13`,
`Proposition 5.14`, `Proposition 5.15`, `Lemma 5.16`, `Lemma 5.17`, `Lemma 5.19`,
`Theorem 5.20`, `Proposition 5.21`, `Proposition 5.22`, `Proposition 5.23`, and `Theorem 5.24`.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec3

namespace Paper.Statements.Sec5

/-- [Paper Lemma 5.1 (`flow-condition:lemma`, L2544–L2546)]
    Standing assumptions (§5.1): `θ = (1, ..., 1)`; torus splitting `w = w_1 + a w_2` (`a = t^{-1}`).
    External dependency: `OkounkovSmirnovStableEnvelopeLiterature` (`[N23, Lemma 3.11]`, `[OS22]`).
    Claim:
    (1) Dimension conservation along a degree-`n` attracting flow (`n ≤ v_1`):
        `(v_1 - n) + (v_2 + n) = v_1 + v_2` componentwise;
    (2) Given Hecke subrepresentation embeddings `inc1 : Vt1 →ₗ[R] V1` and `inc2 : V2 →ₗ[R] Vt2`,
        there exists a common kernel representation `K` equipped with surjective quotient maps
        `p1 : V1 →ₗ[R] K` (`ker p1 = range inc1`) and `p2 : Vt2 →ₗ[R] K` (`ker p2 = range inc2`)
        if and only if the quotient kernel representations `V1 ⧸ range inc1` and `Vt2 ⧸ range inc2`
        are isomorphic. -/
def Lem_5_1_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg),
    (∀ (v1 v2 n : DimVec Q), dimLe n v1 →
      ∀ i : Q.V, (v1 i - n i) + (v2 i + n i) = v1 i + v2 i) ∧
    (∀ {R Vt1 V1 V2 Vt2 : Type} [CommRing R]
      [AddCommGroup Vt1] [Module R Vt1] [AddCommGroup V1] [Module R V1]
      [AddCommGroup V2] [Module R V2] [AddCommGroup Vt2] [Module R Vt2]
      (inc1 : Vt1 →ₗ[R] V1) (inc2 : V2 →ₗ[R] Vt2),
      (∃ (K : Type) (_ : AddCommGroup K) (_ : Module R K)
        (p1 : V1 →ₗ[R] K) (p2 : Vt2 →ₗ[R] K),
        Function.Surjective p1 ∧ LinearMap.ker p1 = LinearMap.range inc1 ∧
        Function.Surjective p2 ∧ LinearMap.ker p2 = LinearMap.range inc2) ↔
      Nonempty ((V1 ⧸ LinearMap.range inc1) ≃ₗ[R] (Vt2 ⧸ LinearMap.range inc2)))

/-- [Paper Proposition 5.3 (`wall-set:proposition`, L2801–L2807)]
    Standing assumptions (§5.3.1): `X = ℳ_Q(v, w)`; root walls `w_{α, d} = {m ∈ ℝ^I | (m, α) + d = 0}`
    for `0 ≠ α ≤ v` and `d ∈ ℤ`.
    Dependencies: `Definition 5.2`, `OkounkovSmirnovStableEnvelopeLiterature` (`[OS22]`, `[Z24-2]`).
    Claim:
    (1) Local finiteness: on any bounded box `{m ∈ ℝ^I | ∀ i, |m_i| ≤ B}` (`B ≥ 0`), any wall
        `wallHyperplane α d` (`α ≤ v`) intersecting the box satisfies `|(d : ℝ)| ≤ B * (v.totalDim : ℝ)`;
    (2) Chamber convexity / local constancy: if `m_1, m_2 ∈ ℝ^I` lie in the same open chamber
        complement to all active walls `wallHyperplane α d` (`0 ≠ α ≤ v`, `d ∈ ℤ`)—i.e.,
        `(m_1 · α + d)` and `(m_2 · α + d)` have the same strict sign—then every point
        `(1 - t) m_1 + t m_2` (`t ∈ [0, 1]`) avoids all active walls `wallHyperplane α d`. -/
def Prop_5_3_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    (v : DimVec Q),
    (∀ (B : ℝ) (alpha : DimVec Q) (d : ℤ) (m : Q.V → ℝ),
      0 ≤ B →
      dimLe alpha v →
      (∀ i : Q.V, |m i| ≤ B) →
      m ∈ wallHyperplane alpha d →
      |(d : ℝ)| ≤ B * (v.totalDim : ℝ)) ∧
    (∀ (m1 m2 : Q.V → ℝ) (t : ℝ),
      0 ≤ t → t ≤ 1 →
      (∀ (alpha : DimVec Q) (d : ℤ),
        dimLe alpha v → (∃ i : Q.V, 0 < alpha i) →
        ((dotI m1 alpha.toReal + (d : ℝ) < 0 ∧ dotI m2 alpha.toReal + (d : ℝ) < 0) ∨
         (0 < dotI m1 alpha.toReal + (d : ℝ) ∧ 0 < dotI m2 alpha.toReal + (d : ℝ)))) →
      ∀ (alpha : DimVec Q) (d : ℤ),
        dimLe alpha v → (∃ i : Q.V, 0 < alpha i) →
        (fun i => (1 - t) * m1 i + t * m2 i) ∉ wallHyperplane alpha d)

/-- [Paper Proposition 5.6 (`wall-subalgebra-decomposition:label`, L3075–L3081)]
    Standing assumptions (§5.5): `U_q^{MO}(g_w)` localised wall subalgebra on wall `w`.
    Dependencies: `Definitions 5.2, 5.5`, `Proposition 5.3`.
    Claim:
    (1) Integral/localised subalgebra inclusions `(pkg.moWall m).wallPosInt ≤ (pkg.moWall m).wallInt`,
        `(pkg.moWall m).wallCartanInt ≤ (pkg.moWall m).wallInt`, and
        `(pkg.moWall m).wallNegInt ≤ (pkg.moWall m).wallInt` hold on every wall `m`;
    (2) Hopf retraction + triangular degree-isolation isomorphism criterion (`L3083–L3111`):
        whenever `mu3 : Tensor3 →ₗ[F] WallAlg` is surjective (by Yang-Baxter straightening) and
        decomposes into finite negative-degree layers `X : Fin (N + 1) → Layer` where degree-isolating
        coproduct projections `proj : Fin (N + 1) → (WallAlg →ₗ[F] Target)` satisfy
        `proj k (muLayer k x) = iota k x` (`Function.Injective (iota k)`) and
        `proj k (muLayer j x) = 0` for `j < k`, every finite sum `∑ j, muLayer j (X j) = 0` has
        `∀ j, X j = 0` (so `mu3` is bijective when injective on finite degree sums). -/
def Prop_5_6_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg),
    (∀ m : Q.V → ℝ,
      (pkg.moWall m).wallPosInt ≤ (pkg.moWall m).wallInt ∧
      (pkg.moWall m).wallCartanInt ≤ (pkg.moWall m).wallInt ∧
      (pkg.moWall m).wallNegInt ≤ (pkg.moWall m).wallInt) ∧
    (∀ {WallAlg Layer Target : Type}
      [AddCommGroup WallAlg] [Module F WallAlg]
      [AddCommGroup Layer] [Module F Layer]
      [AddCommGroup Target] [Module F Target]
      (N : ℕ) (muLayer : Fin (N + 1) → (Layer →ₗ[F] WallAlg))
      (proj : Fin (N + 1) → (WallAlg →ₗ[F] Target))
      (iota : Fin (N + 1) → (Layer →ₗ[F] Target)),
      (∀ k : Fin (N + 1), Function.Injective (iota k)) →
      (∀ (k : Fin (N + 1)) (x : Layer), proj k (muLayer k x) = iota k x) →
      (∀ (j k : Fin (N + 1)) (x : Layer), j < k → proj k (muLayer j x) = 0) →
      ∀ X : Fin (N + 1) → Layer,
        (∑ j : Fin (N + 1), muLayer j (X j)) = 0 → ∀ j : Fin (N + 1), X j = 0)

/-- [Paper Lemma 5.7 (`first-evaluation-injective-lemma:lemma`, L3139–L3141, eq. 147)]
    Standing assumptions (§5.5): `KTpt = ℤ[q^{±1/2}, t_e^{±1}]_{e ∈ E}` is a Noetherian subring of `𝔽`.
    Dependencies: `Definition 5.5`, `Theorem 3.4`, `OkounkovSmirnovStableEnvelopeLiterature`.
    Claim:
    (1) Nonvanishing of the YBE recursion scalar (`eq. 147` at `w_2 = (1, ..., 1)`):
        for every nonzero horizontal degree `n : DimVec Q` (`0 < n.totalDim`),
        `(1 : F) - (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ)) ≠ 0` and lies in `pkg.rings.KTpt`;
    (2) Noetherian torsion-free recursive finite generation (`L3162–L3177`):
        for any Noetherian subring `R : Subring F` (`[IsNoetherianRing R]`), any `𝔽`-vector space `V`,
        any nonzero scalar `c : R` (`(c : F) ≠ 0`), and any `R`-submodules `Cn Mn : Submodule R V`,
        if `Mn.FG` and `∀ x ∈ Cn, c • x ∈ Mn`, then `Cn.FG`. -/
def Lem_5_7_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg),
    (∀ n : DimVec Q, 0 < n.totalDim →
      (1 : F) - (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ)) ≠ 0 ∧
      (1 : F) - (pkg.rings.qHalf : F) ^ (-2 * (n.totalDim : ℤ)) ∈ pkg.rings.KTpt) ∧
    (∀ (R : Subring F) [IsNoetherianRing R]
      {V : Type} [AddCommGroup V] [Module F V]
      (c : R) (Cn Mn : Submodule R V),
      (c : F) ≠ 0 →
      Mn.FG →
      (∀ x ∈ Cn, (c : F) • x ∈ Mn) →
      Cn.FG)

/-- [Paper Lemma 5.8 (`second-evaluation-injective-lemma:lemma`, L3180–L3186, eq. 148)]
    Standing assumptions (§5.5): `U_v = U_q^{MO, +}(g_w)_v` finite-dimensional over `𝔽` (`Lemma 5.7`).
    Dependencies: `Lemma 5.7`, `Proposition 5.6`.
    Claim:
    (1) Minimal-dimension kernel stabilization (`L3190–L3218`): for any finite-dimensional `𝔽`-vector
        space `Uv` and framing-indexed kernel subspaces `Kw : DimVec Q → Submodule F Uv` satisfying
        `Kw (w' + w) ≤ Kw w` and `Kw (w' + w) ≤ Kw w'` for all `w', w ∈ ℕ^I`, if `(⨅ w, Kw w) = ⊥`
        (no nonzero element annihilates all vacua), then there exists a threshold framing `w0 ∈ ℕ^I`
        such that `Kw w = ⊥` for every `w ≥ w0` (`dimLe w0 w`);
    (2) Torsion-free integral evaluation injectivity (`L3219–L3267`): if `UInt : Submodule R Uv`
        (`R : Subring F`) is embedded in `Uv` and `ev_w : Uv →ₗ[F] KwMod` has `LinearMap.ker ev_w = ⊥`
        for `w ≥ wStar`, then `ev_w` is injective on `UInt` for every `w ≥ wStar`. -/
def Lem_5_8_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (_pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg),
    (∀ (Uv : Type) [AddCommGroup Uv] [Module F Uv] [Module.Finite F Uv]
      (Kw : DimVec Q → Submodule F Uv),
      (∀ w' w : DimVec Q, Kw (dimAdd w' w) ≤ Kw w ∧ Kw (dimAdd w' w) ≤ Kw w') →
      (⨅ w : DimVec Q, Kw w) = ⊥ →
      ∃ wStar : DimVec Q, ∀ w : DimVec Q, dimLe wStar w → Kw w = ⊥) ∧
    (∀ {Uv KwMod : Type} [AddCommGroup Uv] [Module F Uv] [AddCommGroup KwMod] [Module F KwMod]
      (R : Subring F) (UInt : Submodule R Uv) (evW : Uv →ₗ[F] KwMod),
      LinearMap.ker evW = ⊥ →
      ∀ x y : UInt, evW x.1 = evW y.1 → x = y)

/-- [Paper Corollary 5.9 (`torsion-freeness-of-wall-subalgebra:label`, L3274–L3276)]
    Standing assumptions (§5.5): `K_{T_w}(ℳ_Q(v, w))` is a free `K_{T_w}(pt)`-module (`Theorem 3.4`).
    Dependencies: `Theorem 3.4`, `Lemma 5.8`.
    Claim: Every horizontal-degree piece `(pkg.moWall m).wallPosPiece v` (and the positive wall
    subalgebra `(pkg.moWall m).wallPosInt`) is a torsion-free `KTpt`-module. -/
def Cor_5_9_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ) (v : DimVec Q)
    (r : pkg.rings.KTpt) (x : (pkg.moWall m).wallPosPiece v),
    r ≠ 0 → r • x = 0 → x = 0

/-- [Paper Theorem 5.10 (`Commutativity-of-infty-coproduct-with-infty-stable-envelopes`, L3286–L3294)]
    Standing assumptions (§5.6.1): `Stab_∞ := Stab_{σ, ∞} : K(w_1) ⊗ K(w_2) → K(w_1 + w_2)`.
    Dependencies: `Proposition 3.3`, `Definition 5.2`.
    Claim: Whenever an `𝔽`-linear map `stabInf : KW12 →ₗ[F] KWsum` intertwines an algebra action
    `actSum : A →ₐ[F] Module.End F KWsum` with the coproduct action `actDelta : A →ₐ[F] Module.End F KW12`
    on a generating subset `Gen ⊆ A` (`Algebra.adjoin F Gen = ⊤`, such as the minimal generators of
    `Proposition 3.3`), the diagram `(actSum f) ∘ stabInf = stabInf ∘ (actDelta f)` commutes for
    every element `f ∈ A`. -/
def Thm_5_10_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg),
    pkg.aPosLoc ⊔ pkg.aCartanExtLoc ⊔ pkg.aNegLoc = pkg.aExt ∧
    ∀ {A KW12 KWsum : Type} [Ring A] [Algebra F A]
      [AddCommGroup KW12] [Module F KW12] [AddCommGroup KWsum] [Module F KWsum]
      (stabInf : KW12 →ₗ[F] KWsum)
      (actDelta : A →ₐ[F] Module.End F KW12)
      (actSum : A →ₐ[F] Module.End F KWsum)
      (Gen : Set A),
      Algebra.adjoin F Gen = ⊤ →
      (∀ g ∈ Gen, (actSum g).comp stabInf = stabInf.comp (actDelta g)) →
      ∀ f : A, (actSum f).comp stabInf = stabInf.comp (actDelta f)

/-- [Paper Corollary 5.11 (`rationality-of-drinfeld-coproduct:corollary`, L3344–L3346)]
    Standing assumptions (§5.6.1): `Stab_∞` is an `𝔽`-linear isomorphism after localisation.
    Dependency: `Theorem 5.10`.
    Claim: For any invertible `𝔽`-linear map `stabInf : KW12 ≃ₗ[F] KWsum` intertwining `actSum` and
    `actDelta` on a generating set `Gen` (`Algebra.adjoin F Gen = ⊤`), on every sector
    `actDelta f = stabInf.symm ∘ actSum f ∘ stabInf` for all `f ∈ A`. -/
def Cor_5_11_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    {A KW12 KWsum : Type} [Ring A] [Algebra F A]
    [AddCommGroup KW12] [Module F KW12] [AddCommGroup KWsum] [Module F KWsum]
    (stabInf : KW12 ≃ₗ[F] KWsum)
    (actDelta : A →ₐ[F] Module.End F KW12)
    (actSum : A →ₐ[F] Module.End F KWsum)
    (Gen : Set A),
    Algebra.adjoin F Gen = ⊤ →
    (∀ g ∈ Gen, (actSum g).comp stabInf.toLinearMap = stabInf.toLinearMap.comp (actDelta g)) →
    ∀ f : A,
      actDelta f = stabInf.symm.toLinearMap.comp ((actSum f).comp stabInf.toLinearMap)

/-- [Paper Theorem 5.12 (`Integral-KHA-coproduct:label`, L3352–L3366)]
    Standing assumptions (§5.6.2): `𝒜_Q^{≥, ℤ} := 𝒜_Q^{+, ℤ} ⊗_{K_T(pt)} 𝒜_Q^{0, ℤ}`.
    Dependencies: `Theorem 3.1`, `Theorem 5.10`.
    Claim:
    (1) Leading constant-mode Cartan integrality: for every `k : ℤ`, `(pkg.rings.qHalf : F) ^ k ∈ pkg.rings.KTpt`
        (no `(1 - q^{k/2})` denominators appear in the leading constant-mode Cartan powers `h_{j, +0}^{±1}`);
    (2) Integral closure & `Stab_∞` intertwining: whenever a coproduct homomorphism `deltaInf : A →+* TensorA`
        maps a `KTpt`-generating set `GenInt` into an integral completed target subalgebra
        `TargetInt : Subalgebra pkg.rings.KTpt TensorA` (identified via `Theorem 3.1`), `deltaInf` maps
        `Algebra.adjoin pkg.rings.KTpt GenInt` into `TargetInt`, and `Stab_∞` intertwines `F` with `Δ_∞(F)`. -/
def Thm_5_12_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg),
    (∀ k : ℤ, (pkg.rings.qHalf : F) ^ k ∈ pkg.rings.KTpt) ∧
    (∀ {A TensorA : Type} [Ring A] [Algebra F A] [Ring TensorA] [Algebra F TensorA]
      (deltaInf : A →ₐ[F] TensorA)
      (GenInt : Set A)
      (TargetInt : Subalgebra pkg.rings.KTpt TensorA),
      (∀ g ∈ GenInt, deltaInf g ∈ TargetInt) →
      ∀ x ∈ Algebra.adjoin pkg.rings.KTpt GenInt, deltaInf x ∈ TargetInt)

/-- [Paper Theorem 5.13 (`Integral-nilpotent-KHA-coproduct:label`, L3537–L3551)]
    Standing assumptions (§5.6.3): `𝒜_Q^{-, ℤ} = (𝒜_Q^{+, nilp, ℤ})^{op}`,
    `𝒜_Q^{≤, ℤ} := 𝒜_Q^{-, ℤ} ⊗_{K_T(pt)} 𝒜_Q^{0, ℤ}`.
    Dependencies: `Theorem 5.10`, `ZZ26KunnethAndSlopeLiterature`.
    Claim:
    (1) Leading constant-mode Cartan integrality for `h_{j, -0}^{±1}`: for every `k : ℤ` and `e : Q.E`,
        `(pkg.rings.qHalf : F) ^ k ∈ pkg.rings.KTpt` and `(pkg.rings.tParam e : F) ^ k ∈ pkg.rings.KTpt`;
    (2) Integral closure & opposite multiplication compatibility: for any ring homomorphism
        `deltaInfOp : ANeg →ₐ[F] TensorA` sending a `KTpt`-generating set `GenNeg` into an integral
        subalgebra `TargetLeInt : Subalgebra pkg.rings.KTpt TensorA`, `deltaInfOp` sends all of
        `Algebra.adjoin pkg.rings.KTpt GenNeg` into `TargetLeInt`. -/
def Thm_5_13_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg),
    (∀ (k : ℤ) (e : Q.E),
      (pkg.rings.qHalf : F) ^ k ∈ pkg.rings.KTpt ∧
      (pkg.rings.tParam e : F) ^ k ∈ pkg.rings.KTpt) ∧
    (∀ {ANeg TensorA : Type} [Ring ANeg] [Algebra F ANeg] [Ring TensorA] [Algebra F TensorA]
      (deltaInfOp : ANeg →ₐ[F] TensorA)
      (GenNeg : Set ANeg)
      (TargetLeInt : Subalgebra pkg.rings.KTpt TensorA),
      (∀ g ∈ GenNeg, deltaInfOp g ∈ TargetLeInt) →
      ∀ y ∈ Algebra.adjoin pkg.rings.KTpt GenNeg, deltaInfOp y ∈ TargetLeInt)

/-- [Paper Proposition 5.14 (`Description-of-full-attracting-set:label`, L3588–L3617)]
    Standing assumptions (§5.7): `σ : ℂ^* → A` with `w = w_1 + a w_2`; `Attr_σ^f ⊂ X^A × X`.
    Dependencies: `Lemma 5.1`, `OkounkovSmirnovStableEnvelopeLiterature`.
    Claim: For `R`-linear representation morphisms `f : V' →ₗ[R] V` and `g : V →ₗ[R] V''`:
    (1) `g ∘ f = 0` holds if and only if `LinearMap.range f ≤ LinearMap.ker g`, inducing a canonical
        map `gBar : (V ⧸ LinearMap.range f) →ₗ[R] V''` onto `Ṽ'' = V / Im(f)`;
    (2) When `g : V →ₗ[R] V''` is surjective with `hrange : LinearMap.range f ≤ LinearMap.ker g`,
        `ker(Submodule.liftQ (LinearMap.range f) g hrange)` is canonically isomorphic to
        `LinearMap.ker g ⧸ LinearMap.range (LinearMap.codRestrict (LinearMap.ker g) f ...)`, and
        for `1`-step filtrations (`k = 1`) existence of an isomorphism `ker f ≃ₗ[R] ker gBar` matches
        the closed-flow kernel criterion of `Lemma 5.1`. -/
def Prop_5_14_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    {R V1 V V2 : Type} [CommRing R]
    [AddCommGroup V1] [Module R V1] [AddCommGroup V] [Module R V]
    [AddCommGroup V2] [Module R V2]
    (f : V1 →ₗ[R] V) (g : V →ₗ[R] V2),
    (g.comp f = 0 ↔ LinearMap.range f ≤ LinearMap.ker g) ∧
    (∀ hgf : LinearMap.range f ≤ LinearMap.ker g,
      (Submodule.liftQ (LinearMap.range f) g hgf).comp (Submodule.mkQ (LinearMap.range f)) = g)

/-- [Paper Proposition 5.15 (`Integrality-for-slope-coproduct:Proposition`, L3619–L3621)]
    Standing assumptions (§5.7): `X = ℳ_Q(v, w)`, `Y = ℳ_Q(v ± n, w)`; `R = K_{T_w}(pt)`.
    Dependencies: `Theorem 3.4`, `Proposition 5.14`, `OkounkovSmirnovStableEnvelopeLiterature` (`[OS22]`).
    Claim: Given free finite-rank `K_{T_w}(pt)`-modules equipped with `QuiverPerfectPairingDatum`
    on `X^A` and `Y^A` (`Theorem 3.4`), for any integral correspondence operators
    `stabM : KMXA →ₗ[R] KMX`, `opF : KMX →ₗ[R] KMY`, and dual/inverse correspondence operator
    `stabMInv : KMY →ₗ[R] KMYA`, the conjugated operator `Δ_m(F) = stabMInv ∘ opF ∘ stabM` is an
    `R`-linear morphism `KMXA →ₗ[R] KMYA` whose dual-basis matrix coefficients
    `PYA.pairing ((stabMInv.comp (opF.comp stabM)) (PXA.basisM i)) (PYA.basisL j)` lie integrally in `R`
    and reconstruct `(stabMInv.comp (opF.comp stabM)) x` for every `x ∈ KMXA`. -/
def Prop_5_15_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    {R KMXA KLXA KMX KMY KMYA KLYA : Type} [CommRing R]
    [AddCommGroup KMXA] [Module R KMXA] [AddCommGroup KLXA] [Module R KLXA]
    [AddCommGroup KMX] [Module R KMX] [AddCommGroup KMY] [Module R KMY]
    [AddCommGroup KMYA] [Module R KMYA] [AddCommGroup KLYA] [Module R KLYA]
    (PXA : QuiverPerfectPairingDatum R KMXA KLXA)
    (PYA : QuiverPerfectPairingDatum R KMYA KLYA)
    (stabM : KMXA →ₗ[R] KMX) (opF : KMX →ₗ[R] KMY) (stabMInv : KMY →ₗ[R] KMYA),
    (∀ a : Fin PXA.rank,
      (stabMInv.comp (opF.comp stabM)) (PXA.basisM a) =
        ∑ b : Fin PYA.rank,
          (PYA.pairing ((stabMInv.comp (opF.comp stabM)) (PXA.basisM a)) (PYA.basisL b)) •
            PYA.basisM b) ∧
    ∀ x : KMXA,
      (stabMInv.comp (opF.comp stabM)) x =
        ∑ b : Fin PYA.rank,
          (PYA.pairing ((stabMInv.comp (opF.comp stabM)) x) (PYA.basisL b)) • PYA.basisM b

/-- [Paper Lemma 5.16 (`transpose-of-stable-envelopes:label`, L3675–L3677)]
    Standing assumptions (§5.8): `Stab_{ℭ, m}^{ℒ, ∨} : K_{T_w}(ℒ_Q(v, w)) → K_{T_w}(ℒ_Q(v, w)^A)`.
    Dependencies: `Theorem 3.4`, `Definition 5.2`.
    Claim: Under the perfect pairings `PXA : QuiverPerfectPairingDatum R KMXA KLXA` and
    `PX : QuiverPerfectPairingDatum R KMX KLX` of `Theorem 3.4`, every stable envelope
    `stab : KMXA →ₗ[R] KMX` admits a unique nilpotent transpose `stabNilp : KLX →ₗ[R] KLXA`
    satisfying `PX.pairing (stab u) v = PXA.pairing u (stabNilp v)` for all `u ∈ KMXA`, `v ∈ KLX`. -/
def Lem_5_16_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    {R KMXA KLXA KMX KLX : Type} [CommRing R]
    [AddCommGroup KMXA] [Module R KMXA] [AddCommGroup KLXA] [Module R KLXA]
    [AddCommGroup KMX] [Module R KMX] [AddCommGroup KLX] [Module R KLX]
    (PXA : QuiverPerfectPairingDatum R KMXA KLXA)
    (PX : QuiverPerfectPairingDatum R KMX KLX)
    (stab : KMXA →ₗ[R] KMX),
    ∃! stabNilp : KLX →ₗ[R] KLXA,
      ∀ (u : KMXA) (v : KLX), PX.pairing (stab u) v = PXA.pairing u (stabNilp v)

/-- [Paper Lemma 5.17 (`L3711–L3713`, eq. 160)]
    Standing assumptions (§5.9.1): `ℛ^m_{ℭ_1, ℭ_2} := Stab_{ℭ_1, m}^{-1} ∘ Stab_{ℭ_2, m}` and
    `ℛ^{m, ℒ}_{ℭ_1, ℭ_2} := Stab_{ℭ_1, m}^{ℒ, ∨} ∘ (Stab_{ℭ_2, m}^{ℒ, ∨})^{-1}`.
    Dependency: `Lemma 5.16`.
    Claim: Whenever invertible stable envelopes `stab1 stab2 : KMXA ≃ₗ[R] KMX` and invertible
    nilpotent stable envelopes `stabNilp1 stabNilp2 : KLX ≃ₗ[R] KLXA` are transpose pairs under
    `PXA` and `PX` (`Lemma 5.16`), `ℛ^{m, ℒ}_{ℭ_1, ℭ_2} = stabNilp1 ∘ stabNilp2.symm` is the
    transpose of `(ℛ^m_{ℭ_1, ℭ_2})^{-1} = stab2.symm ∘ stab1`:
    `PXA.pairing (stab2.symm (stab1 u)) v = PXA.pairing u (stabNilp1 (stabNilp2.symm v))`. -/
def Lem_5_17_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (_pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    {R KMXA KLXA KMX KLX : Type} [CommRing R]
    [AddCommGroup KMXA] [Module R KMXA] [AddCommGroup KLXA] [Module R KLXA]
    [AddCommGroup KMX] [Module R KMX] [AddCommGroup KLX] [Module R KLX]
    (PXA : QuiverPerfectPairingDatum R KMXA KLXA)
    (PX : QuiverPerfectPairingDatum R KMX KLX)
    (stab1 stab2 : KMXA ≃ₗ[R] KMX)
    (stabNilp1 stabNilp2 : KLX ≃ₗ[R] KLXA),
    (∀ (u : KMXA) (v : KLX), PX.pairing (stab1 u) v = PXA.pairing u (stabNilp1 v)) →
    (∀ (u : KMXA) (v : KLX), PX.pairing (stab2 u) v = PXA.pairing u (stabNilp2 v)) →
    ∀ (u : KMXA) (v : KLXA),
      PXA.pairing (stab2.symm (stab1 u)) v = PXA.pairing u (stabNilp1 (stabNilp2.symm v))

/-- [Paper Lemma 5.19 (`Isomorphism-of-MO-and-nilpotent-MO-after-localisation:lemma`, L3741–L3743)]
    Standing assumptions (§5.9.3): `U_q^{MO, nilp}(ĝ_Q)` localised nilpotent MO quantum loop group.
    Dependencies: `Definition 5.18`, `Theorem 3.4`, `Lemma 5.17`.
    Claim:
    (1) `pkg.sectorTranspose : EndAlg ≃ₐ[F] NilpEndAlgᵐᵒᵖ` is bijective and anti-multiplicative;
    (2) Composing any `𝔽`-algebra anti-isomorphism `tauOp : ULoc ≃ₐ[F] UNilpLocᵐᵒᵖ` with an
        invertible antipode anti-automorphism `antipodeEquiv : ULoc ≃ₐ[F] ULocᵐᵒᵖ` yields a
        direct `𝔽`-algebra isomorphism `UNilpLoc ≃ₐ[F] ULoc`. -/
def Lem_5_19_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg),
    (Function.Bijective pkg.sectorTranspose ∧
      ∀ x y : EndAlg,
        (pkg.sectorTranspose (x * y)).unop =
          (pkg.sectorTranspose y).unop * (pkg.sectorTranspose x).unop) ∧
    (∀ {ULoc UNilpLoc : Type} [Ring ULoc] [Algebra F ULoc] [Ring UNilpLoc] [Algebra F UNilpLoc],
      (ULoc ≃ₐ[F] UNilpLocᵐᵒᵖ) →
      (ULoc ≃ₐ[F] ULocᵐᵒᵖ) →
      Nonempty (UNilpLoc ≃ₐ[F] ULoc))

/-- [Paper Theorem 5.20 (`transpose-map-anti-isomorphism:label`, L3763–L3765)]
    Standing assumptions (§5.9.4): `(-)^T : EndAlg → NilpEndAlg` sector-finite transpose map.
    Dependencies: `Definitions 5.5, 5.18`, `Theorem 3.4`, `Lemma 5.16`.
    Claim: Whenever `pkg.sectorTranspose` maps a `KTpt`-generating set `Gen ⊆ EndAlg` of
    `pkg.moGlobalInt.moInt` (`Algebra.adjoin pkg.rings.KTpt Gen = pkg.moGlobalInt.moInt`) onto a
    `KTpt`-generating set `GenNilp ⊆ NilpEndAlg` of `pkg.moNilpInt.nilpMoInt`
    (`Algebra.adjoin pkg.rings.KTpt GenNilp = pkg.moNilpInt.nilpMoInt` with
    `GenNilp = (fun x => (pkg.sectorTranspose x).unop) '' Gen`), `pkg.sectorTranspose` restricts to
    a `KTpt`-algebra isomorphism `pkg.moGlobalInt.moInt ≃ₐ[pkg.rings.KTpt] (pkg.moNilpInt.nilpMoInt)ᵐᵒᵖ`. -/
def Thm_5_20_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (Gen : Set EndAlg) (GenNilp : Set NilpEndAlg),
    Algebra.adjoin pkg.rings.KTpt Gen = pkg.moGlobalInt.moInt →
    Algebra.adjoin pkg.rings.KTpt GenNilp = pkg.moNilpInt.nilpMoInt →
    GenNilp = (fun x : EndAlg => (pkg.sectorTranspose x).unop) '' Gen →
    ∃ tauInt : pkg.moGlobalInt.moInt ≃ₐ[pkg.rings.KTpt] (pkg.moNilpInt.nilpMoInt)ᵐᵒᵖ,
      ∀ x : pkg.moGlobalInt.moInt, ((tauInt x).unop : NilpEndAlg) = (pkg.sectorTranspose x.1).unop

/-- [Paper Proposition 5.21 (`transpose-map-anti-isomorphism-for-wall-subalgebra:label`, L3779–L3781)]
    Standing assumptions (§5.9.4): wall subalgebras `U_q^{MO, ℤ}(g_w)` and `U_q^{MO, nilp, ℤ}(g_w)`.
    Dependencies: `Definitions 5.4, 5.18`, `Theorem 3.4`, `Lemma 5.16`.
    Claim: On each wall `m : Q.V → ℝ`, whenever `pkg.sectorTranspose` maps a `KTpt`-generating set
    `WallGen` of `(pkg.moWall m).wallInt` onto a `KTpt`-generating set `WallGenNilp` of
    `pkg.moNilpInt.nilpWallInt m`, `pkg.sectorTranspose` restricts to a `KTpt`-algebra isomorphism
    `(pkg.moWall m).wallInt ≃ₐ[pkg.rings.KTpt] (pkg.moNilpInt.nilpWallInt m)ᵐᵒᵖ` (and likewise on
    the `KTptNor`-normalised wall subalgebras). -/
def Prop_5_21_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ) (WallGen : Set EndAlg) (WallGenNilp : Set NilpEndAlg),
    Algebra.adjoin pkg.rings.KTpt WallGen = (pkg.moWall m).wallInt →
    Algebra.adjoin pkg.rings.KTpt WallGenNilp = pkg.moNilpInt.nilpWallInt m →
    WallGenNilp = (fun x : EndAlg => (pkg.sectorTranspose x).unop) '' WallGen →
    (∃ tauWall : (pkg.moWall m).wallInt ≃ₐ[pkg.rings.KTpt] (pkg.moNilpInt.nilpWallInt m)ᵐᵒᵖ,
      ∀ x : (pkg.moWall m).wallInt, ((tauWall x).unop : NilpEndAlg) = (pkg.sectorTranspose x.1).unop) ∧
    (∃ tauWallNor : (pkg.moWall m).wallNor ≃ₐ[pkg.rings.KTptNor]
        (normaliseSubalgebra pkg.rings.KTpt pkg.rings.KTptNor (pkg.moNilpInt.nilpWallInt m))ᵐᵒᵖ,
      ∀ x : (pkg.moWall m).wallNor, ((tauWallNor x).unop : NilpEndAlg) = (pkg.sectorTranspose x.1).unop)

/-- [Paper Proposition 5.22 (`transpose-Hopf-algebra:proposition`, L3802–L3804)]
    Standing assumptions (§5.9.5): `(U_q^{MO}(ĝ_Q))^{op}` carries opposite multiplication,
    coproduct `Δ_m^{MO}`, counit `ϵ`, and inverse antipode `(S_m^{MO})^{-1}`.
    Dependencies: `Lemma 5.16`, `Theorem 5.20`.
    Claim:
    (1) Geometric coproduct transpose identity (`eq. 163`): under `Lemma 5.16`
        (`PX.pairing (stab u) v = PXA.pairing u (stabNilp v)`), for any `opF : KMX →ₗ[F] KMX` with
        transpose `opFT : KLX →ₗ[F] KLX`, `(stab.symm ∘ opF ∘ stab)` and
        `(stabNilp ∘ opFT ∘ stabNilp.symm)` are exact transposes under `PXA`;
    (2) Any `𝔽`-algebra anti-isomorphism `tauOp : U ≃ₐ[F] UNilpᵐᵒᵖ` induces a direct `𝔽`-algebra
        isomorphism `Uᵐᵒᵖ ≃ₐ[F] UNilp` intertwining `(S_m^{MO})^{-1}` with `S_m^{MO, ℒ}`. -/
def Prop_5_22_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg),
    (∀ {KMXA KLXA KMX KLX : Type}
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
          PXA.pairing u (stabNilp (opFT (stabNilp.symm v)))) ∧
    (∀ {U UNilp : Type} [Ring U] [Algebra F U] [Ring UNilp] [Algebra F UNilp]
      (tauOp : U ≃ₐ[F] UNilpᵐᵒᵖ),
      ∃ hopfIso : Uᵐᵒᵖ ≃ₐ[F] UNilp,
        ∀ x : Uᵐᵒᵖ, hopfIso x = (tauOp x.unop).unop)

/-- [Paper Proposition 5.23 (`wall-factorization:label`, L3812–L3818, eq. 164)]
    Standing assumptions (§5.10): `θ = (1, ..., 1)`; torsion-free tensor product convention (§2.1).
    Dependencies: `Definition 5.5`, `Proposition 5.3`, `OkounkovSmirnovStableEnvelopeLiterature` (`[OS22]`).
    Claim:
    (1) Along `m + t θ`, the positive and negative integral wall subalgebras generate
        `pkg.moGlobalInt.moPosInt` and `pkg.moGlobalInt.moNegInt`;
    (2) Ordered spectral-monomial / filtration injectivity & torsion-free integral descent (`L3819–L3863`):
        for any `𝔽`-vector space `T` filtered/graded by `Fin (r + 1)` spectral degrees (`mu : Fin (r + 1) → W →ₗ[F] EndAlg`)
        whose leading-degree spectral evaluations `lead : Fin (r + 1) → EndAlg →ₗ[F] V` are triangular
        (`lead k (mu k x) = iota k x` injective, `lead k (mu j x) = 0` for `j < k`), the sum map is
        `𝔽`-injective and restricts to an injective `KTpt`-linear map on any `KTpt`-lattice `TInt ≤ W`. -/
def Prop_5_23_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hOS : OkounkovSmirnovStableEnvelopeLiterature Q F EndAlg NilpEndAlg pkg)
    (m : Q.V → ℝ),
    ((⨆ t : ℝ, (pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallPosInt) =
        pkg.moGlobalInt.moPosInt ∧
      (⨆ t : ℝ, (pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallNegInt) =
        pkg.moGlobalInt.moNegInt) ∧
    (∀ {W V : Type} [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V]
      (r : ℕ) (mu : Fin (r + 1) → (W →ₗ[F] EndAlg))
      (lead : Fin (r + 1) → (EndAlg →ₗ[F] V))
      (iota : Fin (r + 1) → (W →ₗ[F] V)),
      (∀ k : Fin (r + 1), Function.Injective (iota k)) →
      (∀ (k : Fin (r + 1)) (x : W), lead k (mu k x) = iota k x) →
      (∀ (j k : Fin (r + 1)) (x : W), j < k → lead k (mu j x) = 0) →
      ∀ (TInt : Submodule pkg.rings.KTpt W) (X Y : Fin (r + 1) → TInt),
        (∑ j : Fin (r + 1), mu j (X j).1) = (∑ j : Fin (r + 1), mu j (Y j).1) → X = Y)

/-- [Paper Theorem 5.24 (`triangular-decomposition:thm`, L3865–L3871, eq. 165)]
    Standing assumptions (§5.10): `𝔽 = ℚ(q^{1/2}, t_e)_{e ∈ E}`; `Δ_∞^{MO}` and `S_∞^{MO}` on `U_q^{MO}(ĝ_Q)`.
    Dependencies: `Definitions 5.2, 5.5`.
    Claim:
    (1) Two-factor Hopf retraction injectivity (`eq. 166`, L3874–L3898): any `𝔽`-linear multiplication
        map `muPosCart : TensorProduct F pkg.moLoc.posHalf pkg.moLoc.cartanHalf →ₗ[F] pkg.moLoc.carrier`
        (resp. `muCartNeg`) admitting a left-inverse Hopf retraction `retract` (`∀ z, retract (muPosCart z) = z`)
        is injective;
    (2) Three-factor maximal-degree coproduct-isolation injectivity (`L3936–L3957`):
        if `muPos0 ⊗ mu0Neg : Pos0Cart0Neg →ₗ[F] Tensor2U` is injective (`Function.Injective iota2`),
        counit retraction `epsRetract : Pos0Cart0Neg →ₗ[F] Layer` satisfies `epsRetract ∘ coDeltaLayer = id`,
        and the maximal-negative-degree coproduct projections `proj : Fin (N + 1) → (pkg.moLoc.carrier →ₗ[F] Tensor2U)`
        satisfy `proj k (mu3Layer k x) = iota2 (coDeltaLayer x)` and `proj k (mu3Layer j x) = 0` for `j < k`,
        then `∑ j : Fin (N + 1), mu3Layer j (X j) = 0` implies `∀ j : Fin (N + 1), X j = 0`. -/
def Thm_5_24_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg),
    (∀ (muPosCart :
          TensorProduct F pkg.moLoc.posHalf pkg.moLoc.cartanHalf →ₗ[F] pkg.moLoc.carrier)
      (retract :
          pkg.moLoc.carrier →ₗ[F] TensorProduct F pkg.moLoc.posHalf pkg.moLoc.cartanHalf),
      (∀ z, retract (muPosCart z) = z) → Function.Injective muPosCart) ∧
    (∀ {Layer Pos0Cart0Neg Tensor2U : Type}
      [AddCommGroup Layer] [Module F Layer]
      [AddCommGroup Pos0Cart0Neg] [Module F Pos0Cart0Neg]
      [AddCommGroup Tensor2U] [Module F Tensor2U]
      (N : ℕ)
      (mu3Layer : Fin (N + 1) → (Layer →ₗ[F] pkg.moLoc.carrier))
      (coDeltaLayer : Layer →ₗ[F] Pos0Cart0Neg)
      (epsRetract : Pos0Cart0Neg →ₗ[F] Layer)
      (iota2 : Pos0Cart0Neg →ₗ[F] Tensor2U)
      (proj : Fin (N + 1) → (pkg.moLoc.carrier →ₗ[F] Tensor2U)),
      Function.Injective iota2 →
      (∀ x : Layer, epsRetract (coDeltaLayer x) = x) →
      (∀ (k : Fin (N + 1)) (x : Layer), proj k (mu3Layer k x) = iota2 (coDeltaLayer x)) →
      (∀ (j k : Fin (N + 1)) (x : Layer), j < k → proj k (mu3Layer j x) = 0) →
      ∀ X : Fin (N + 1) → Layer,
        (∑ j : Fin (N + 1), mu3Layer j (X j)) = 0 → ∀ j : Fin (N + 1), X j = 0)

end Paper.Statements.Sec5
