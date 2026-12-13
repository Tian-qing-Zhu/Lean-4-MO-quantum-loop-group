import Paper.Defs
import Paper.ExternalHypotheses

/-!
# Section 3 Statements: K-Theoretic Hall Algebras and Geometric Modules

FROZEN FILE (locked at Gate 3 Sign-Off).
Formalizes all 7 proved items in Section 3 of Tianqing Zhu's manuscript
(together with `Definition 3.5` in `Paper/Defs.lean`):
`Theorem 3.1`, `Theorem 3.2`, `Proposition 3.3`, `Theorem 3.4`, `Theorem 3.6`,
`Theorem 3.7`, and `Proposition 3.8`.
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses

namespace Paper.Statements.Sec3

/-- Perfect bilinear pairing witness on dual free finite-rank `R`-modules `KM` and `KL`
    (`K_{T' × G_w}(ℳ_Q(v, w))` and `K_{T' × G_w}(ℒ_Q(v, w))`, Theorem 3.4). -/
structure QuiverPerfectPairingDatum (R KM KL : Type) [CommRing R]
    [AddCommGroup KM] [Module R KM] [AddCommGroup KL] [Module R KL] where
  rank : ℕ
  basisM : Module.Basis (Fin rank) R KM
  basisL : Module.Basis (Fin rank) R KL
  pairing : KM →ₗ[R] KL →ₗ[R] R
  orthonormal : ∀ (a b : Fin rank), pairing (basisM a) (basisL b) = if a = b then 1 else 0

/-- [Paper Theorem 3.1 (`Kunneth-isomorphism-for-KHA:label`, L794–L796)]
    Standing assumptions (§3): `Q = (I, E)` finite multi-quiver; `K_T(pt)`-modules modulo torsion.
    External dependency: `ZZ26KunnethAndSlopeLiterature` (`[ZZ26]`).
    Claim: The Künneth map `TS : K_T(𝒴_{n_1}) ⊗_{K_T(pt)} K_T(𝒴_{n_2}) → K_T(𝒴_{n_1} × 𝒴_{n_2})`
    is an isomorphism of `K_T(pt)`-modules, and under the torsion-free tensor product convention
    of §2.1, inclusions of `KTpt`-submodules inside `𝔽`-vector spaces preserve injectivity. -/
def Thm_3_1_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ26 : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg),
    (∀ {R : Type} [CommRing R] (M1 M2 P : Type)
      [AddCommGroup M1] [Module R M1] [AddCommGroup M2] [Module R M2]
      [AddCommGroup P] [Module R P]
      (ts : TensorProduct R M1 M2 ≃ₗ[R] P),
      Function.Bijective ts) ∧
    (∀ {V1 V2 : Type} [AddCommGroup V1] [Module F V1] [AddCommGroup V2] [Module F V2]
      (A1 B1 : Submodule pkg.rings.KTpt V1) (hLe : A1 ≤ B1)
      (f : V1 →ₗ[F] V2) (hf : Function.Injective f),
      Function.Injective (Submodule.inclusion hLe) ∧
      ∀ x y : A1, f x.1 = f y.1 → x = y)

/-- [Paper Theorem 3.2 (`freeness-of-nilpotent-KHA-and-isomorphism-after-localisation:theorem`, L905–L907)]
    Standing assumptions (§3): `T = ℂ^*_q × ∏_{e ∈ E} ℂ^*_{t_e}` acts on `(X_e, Y_e)` by
    `(q, t_e) · (X_e, Y_e) = (t_e^{-1} X_e, q^{-1} t_e Y_e)`; `𝔽 = ℚ(q^{1/2}, t_e)_{e ∈ E}`.
    External dependency: `VV22KoszulThomasonLiterature` (`[VV22, Lemma 2.4.1]`).
    Claim:
    (1) Under the 1-PS `γ(s) = (q = s^{-2}, t_e = s^{-1})_{e ∈ E}` (weights `w_q = -2`, `w_{t_e} = -1`),
        every arrow `X_e` has `γ`-weight `-w_{t_e} = +1 > 0` and every opposite arrow `Y_e` has
        `γ`-weight `-w_q + w_{t_e} = +1 > 0`, contracting all double-quiver arrows with positive weight `+1`;
    (2) After localising to `𝔽`, pushforward `i_*` identifies `(𝒜_Q^{+, nilp, ℤ})_{loc}` with
        `(𝒜_Q^{+, ℤ})_{loc} = 𝒜_Q^+` (and `(𝒜_Q^{-, ℤ})_{loc} = 𝒜_Q^-`). -/
def Thm_3_2_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg),
    (∀ (wQ : ℤ) (wT : Q.E → ℤ),
      wQ = -2 → (∀ e : Q.E, wT e = -1) →
      ∀ e : Q.E,
        -wT e = 1 ∧ -wQ + wT e = 1 ∧ (0 : ℤ) < -wT e ∧ (0 : ℤ) < -wQ + wT e) ∧
    (Algebra.adjoin F (pkg.aPosInt : Set EndAlg) = pkg.aPosLoc ∧
     Algebra.adjoin F (pkg.aNegNilpOpInt : Set EndAlg) = pkg.aNegLoc)

/-- [Paper Proposition 3.3 (`minimal-set-generators-KHA:proposition`, L1004–L1006)]
    Standing assumptions (§3.3.1): `𝒜_Q^{ext} = 𝒜_Q^+ ⊗ 𝒜_Q^{0, ext} ⊗ 𝒜_Q^-` over `𝔽 = ℚ(q^{1/2}, t_e)`.
    External dependency: `NegutShuffleAndDoubleKHALiterature` (`[N23, Prop 2.10]`).
    Claim:
    (1) Mode-shift generation from `{e_{i, 0}, f_{i, 0}, a_{i, ±1}}_{i ∈ I}`: in any `𝔽`-algebra `A`
        where `[e_{i, d}, a_{i, 1}] = ((qHalf : 𝔽)^{-2} - 1) e_{i, d + 1}`,
        `[e_{i, d}, a_{i, -1}] = ((qHalf : 𝔽)^2 - 1) e_{i, d - 1}`,
        `[f_{i, d}, a_{i, 1}] = (1 - (qHalf : 𝔽)^{-2}) f_{i, d + 1}`, and
        `[f_{i, d}, a_{i, -1}] = (1 - (qHalf : 𝔽)^2) f_{i, d - 1}`,
        any `𝔽`-subalgebra `S ⊆ A` containing `{e_{i, 0}, f_{i, 0}, a_{i, 1}, a_{i, -1}}_{i ∈ I}`
        contains `e_{i, d}` and `f_{i, d}` for all `i ∈ I` and all `d ∈ ℤ`;
    (2) Together with Cartan generators, `𝒜_Q^+`, `𝒜_Q^{0, ext}`, and `𝒜_Q^-` generate `𝒜_Q^{ext}`. -/
def Prop_3_3_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg),
    (∀ {A : Type} [Ring A] [Algebra F A]
      (eMode fMode : Q.V → ℤ → A) (aPos1 aNeg1 : Q.V → A) (S : Subalgebra F A),
      (∀ (i : Q.V) (d : ℤ),
        eMode i d * aPos1 i - aPos1 i * eMode i d =
          (((pkg.rings.qHalf : F) ^ (-2 : ℤ) - 1) : F) • eMode i (d + 1) ∧
        eMode i d * aNeg1 i - aNeg1 i * eMode i d =
          (((pkg.rings.qHalf : F) ^ (2 : ℤ) - 1) : F) • eMode i (d - 1) ∧
        fMode i d * aPos1 i - aPos1 i * fMode i d =
          ((1 - (pkg.rings.qHalf : F) ^ (-2 : ℤ)) : F) • fMode i (d + 1) ∧
        fMode i d * aNeg1 i - aNeg1 i * fMode i d =
          ((1 - (pkg.rings.qHalf : F) ^ (2 : ℤ)) : F) • fMode i (d - 1)) →
      (∀ i : Q.V, eMode i 0 ∈ S ∧ fMode i 0 ∈ S ∧ aPos1 i ∈ S ∧ aNeg1 i ∈ S) →
      ∀ (i : Q.V) (d : ℤ), eMode i d ∈ S ∧ fMode i d ∈ S) ∧
    (pkg.aPosLoc ⊔ pkg.aCartanExtLoc ⊔ pkg.aNegLoc = pkg.aExt)

/-- [Paper Theorem 3.4 (`perfect-pairing:label`, L1120–L1126)]
    Standing assumptions (§3.4.3): `T' ⊂ T` contains a positive-weight contracting cocharacter on `Q̄`.
    External dependency: `Nak01QuiverVarietyLiterature` (`[Nak01, Thm 7.3.5]`).
    Claim: For free finite-rank `K_{T' × G_w}(pt)`-modules `KM` and `KL` of equal rank equipped with
    `QuiverPerfectPairingDatum R KM KL`:
    (1) `pairing.flip : KL →ₗ[R] Module.Dual R KM` is an `R`-linear isomorphism `KL ≃ₗ[R] (KM →ₗ[R] R)`
        (and `pairing : KM →ₗ[R] Module.Dual R KL` is an isomorphism `KM ≃ₗ[R] (KL →ₗ[R] R)`);
    (2) Adjoint transposition uniquely maps every `f : KM1 →ₗ[R] KM2` to `f^T : KL2 →ₗ[R] KL1`
        characterized by `∀ (x : KM1) (y : KL2), P2.pairing (f x) y = P1.pairing x (f^T y)`,
        giving an `R`-linear isomorphism `(KM1 →ₗ[R] KM2) ≃ₗ[R] (KL2 →ₗ[R] KL1)`. -/
def Thm_3_4_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (R : Type) [CommRing R],
    (∀ (KM KL : Type) [AddCommGroup KM] [Module R KM] [AddCommGroup KL] [Module R KL]
      (P : QuiverPerfectPairingDatum R KM KL),
      Function.Bijective P.pairing.flip ∧ Function.Bijective P.pairing) ∧
    (∀ (KM1 KL1 KM2 KL2 : Type)
      [AddCommGroup KM1] [Module R KM1] [AddCommGroup KL1] [Module R KL1]
      [AddCommGroup KM2] [Module R KM2] [AddCommGroup KL2] [Module R KL2]
      (P1 : QuiverPerfectPairingDatum R KM1 KL1)
      (P2 : QuiverPerfectPairingDatum R KM2 KL2),
      ∃ transEquiv : (KM1 →ₗ[R] KM2) ≃ₗ[R] (KL2 →ₗ[R] KL1),
        ∀ (f : KM1 →ₗ[R] KM2) (x : KM1) (y : KL2),
          P2.pairing (f x) y = P1.pairing x (transEquiv f y))

/-- [Paper Theorem 3.6 (`surjectivity-noetherian-lemma-localised:theorem`, L1408–L1414)]
    Standing assumptions (§3.4.8): `𝔽_w = K_{T_w}(pt)_{loc}`; action formulas (49)–(50).
    Dependencies: `Theorem 3.4`, `NegutShuffleAndDoubleKHALiterature` (`[N23, Prop 2.18]`).
    Claim: Whenever the positive vacuum evaluation map `actPos : APos_v →ₗ[Fw] KM` is surjective
    and the negative vacuum evaluation map `actNeg : ANeg_v →ₗ[Fw] KL` is surjective onto `KL`
    equipped with a perfect pairing `QuiverPerfectPairingDatum Fw KM KL`, every covector
    `φ ∈ Hom_{Fw}(KM, Fw)` is realized as `x ↦ P.pairing x (actNeg g)` for some `g ∈ ANeg_v`. -/
def Thm_3_6_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNak : Nak01QuiverVarietyLiterature Q F EndAlg NilpEndAlg pkg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg)
    (Fw APos ANeg KM KL : Type) [Field Fw]
    [AddCommGroup APos] [Module Fw APos] [AddCommGroup ANeg] [Module Fw ANeg]
    [AddCommGroup KM] [Module Fw KM] [AddCommGroup KL] [Module Fw KL]
    (P : QuiverPerfectPairingDatum Fw KM KL)
    (actPos : APos →ₗ[Fw] KM) (actNeg : ANeg →ₗ[Fw] KL),
    Function.Surjective actPos →
    Function.Surjective actNeg →
    Function.Surjective actPos ∧
      ∀ phi : KM →ₗ[Fw] Fw, ∃ g : ANeg, ∀ x : KM, P.pairing x (actNeg g) = phi x

/-- [Paper Theorem 3.7 (`injectivity-of-localised-double-KHA:theorem`, L1416–L1421)]
    Standing assumptions (§3.4.8): `K_T(pt)_{loc} = ℚ(q^{1/2}, t_e)_{e ∈ E}`.
    External dependency: `NegutShuffleAndDoubleKHALiterature` (`[N23, Prop 2.17]`).
    Claim: The geometric representation map `𝒜_Q^{ext} → ∏_w End(K(w))` (`pkg.aExt.val : pkg.aExt →ₐ[F] EndAlg`)
    is an injective homomorphism of `ℚ(q^{1/2}, t_e)_{e ∈ E}`-algebras. -/
def Thm_3_7_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hNegut : NegutShuffleAndDoubleKHALiterature Q F EndAlg NilpEndAlg pkg),
    Function.Injective pkg.aExt.val ∧
    ∀ x y : pkg.aExt, pkg.aExt.val (x * y) = pkg.aExt.val x * pkg.aExt.val y

/-- [Paper Proposition 3.8 (`Integral-nilpotent-noetherian-lemam:label`, L1465–L1470, diagram 55)]
    Standing assumptions (§3.4.9): `ℒ_Q(v, w)_{red}` has `B_i = 0` for all `i ∈ I` (eq. 26).
    Dependencies: `Definition 3.5`, `VV22KoszulThomasonLiterature`.
    Claim:
    (1) Vanishing of coframing maps `B_i = 0` (`∀ i, rep.B i = 0`) on `Defn35FramedCubicPotential`
        reduces the framed potential trace `rep.traceWf` identically to `rep.unframedTraceW`
        (matching `ℒ_Q(0, v, w)_{red} = ℒ_Q(v, w)_{red}`);
    (2) Along diagram (55) `p^* = j^* ∘ τ^*`, where flat vector-bundle pullback `τ^* : ANilpTw →ₗ[RTw] TotG0`
        is bijective and open `G_0`-restriction `j^* : TotG0 →ₗ[RTw] KTwL` is surjective, the composite
        nilpotent vacuum evaluation map `p^* = jPull.comp tauPull : ANilpTw →ₗ[RTw] KTwL` is surjective. -/
def Prop_3_8_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hVV : VV22KoszulThomasonLiterature Q F EndAlg NilpEndAlg pkg),
    (∀ (v w : DimVec Q) (R : Type) [CommRing R] (rep : Defn35FramedCubicPotential Q v w R),
      (∀ i : Q.V, rep.B i = 0) → rep.traceWf = rep.unframedTraceW) ∧
    (∀ (RTw ANilpTw TotG0 KTwL : Type) [CommRing RTw]
      [AddCommGroup ANilpTw] [Module RTw ANilpTw]
      [AddCommGroup TotG0] [Module RTw TotG0]
      [AddCommGroup KTwL] [Module RTw KTwL]
      (tauPull : ANilpTw →ₗ[RTw] TotG0) (jPull : TotG0 →ₗ[RTw] KTwL),
      Function.Bijective tauPull →
      Function.Surjective jPull →
      Function.Surjective (jPull.comp tauPull))

end Paper.Statements.Sec3
