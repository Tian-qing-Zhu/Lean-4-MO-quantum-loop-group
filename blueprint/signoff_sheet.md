# Gate 3 Statement Sign-Off Sheet — Maulik-Okounkov quantum loop groups and the Drinfeld double of preprojective K-theoretic Hall algebras (Tianqing Zhu)

> **Protocol (v2):** Items are ordered by risk priority (`Defs`/`External` -> `main` theorems -> `core` -> `glue`).
> Prover agents are mechanically forbidden from modifying any frozen definition or `*_Spec`.

## Standing Assumptions by Section

- **Section 1:** Q = (I, E) is a finite quiver permitting multiple parallel edges and self-loops; Every integral Hall algebra object denotes the N^I-graded Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-module modulo its K_T(pt)-torsion submodule; F = Q(q^{1/2}, t_e)_{e in E}; M^{nor} inverts (1 - q^{k/2}) for k in Z \ {0}
- **Section 3:** Q = (I, E) finite quiver permitting multiple parallel edges and self-loops; base ring K_T(pt) = Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E} and base field F = Q(q^{1/2}, t_e)_{e in E}; Integral Hall algebras and tensor products over K_T(pt) are taken modulo K_T(pt)-torsion; GIT stability parameter fixed to theta = (1, ..., 1)
- **Section 4:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion; Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Section 5:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w); Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Section 6:** Framing torus action w = w_1 + a w_2 for positive half (w = a' w_1 + w_2 for negative half); wall slopes m in R^I lie generically on a single wall w
- **Section 7:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w

## Complete Bijective Summary Matrix (Paper Order)

| Node ID | Kind | Tier | Paper Ref | Lean Spec | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `ext:zz26_kunneth_slope` | external_hypothesis | `core` | Literature [ZZ26] | `Paper.ExternalHypotheses.ZZ26KunnethAndSlopeLiterature` | `frozen` |
| `ext:vv22_koszul_thomason` | external_hypothesis | `core` | Literature [I13, VV22, Qui73] | `Paper.ExternalHypotheses.VV22KoszulThomasonLiterature` | `frozen` |
| `ext:nak01_quiver_freeness` | external_hypothesis | `core` | Literature [Nak98, Nak01, MN18] | `Paper.ExternalHypotheses.Nak01QuiverVarietyLiterature` | `frozen` |
| `ext:negut_shuffle_double` | external_hypothesis | `core` | Literature [N21, N22, N23, N26] | `Paper.ExternalHypotheses.NegutShuffleAndDoubleKHALiterature` | `frozen` |
| `ext:pt25_pa21_hls20_windows` | external_hypothesis | `core` | Literature [Pa21, Pa23-2, PT25, HLS20, COZZ25] | `Paper.ExternalHypotheses.PT25PadurariuHLSWindowLiterature` | `frozen` |
| `ext:okounkov_smirnov_stab` | external_hypothesis | `core` | Literature [O15, AO21, O21, OS22, Z24-2] | `Paper.ExternalHypotheses.OkounkovSmirnovStableEnvelopeLiterature` | `frozen` |
| `defn:3_5` | definition | `core` | Definition 3.5 (framed-cubic-potential:defn, L1161-L1170) | `Paper.Defs.Defn35FramedCubicPotential` | `frozen` |
| `defn:4_1` | definition | `core` | Definition 4.1 (L1580-L1585) | `Paper.Defs.Defn41MagicWindow` | `frozen` |
| `defn:4_2` | definition | `core` | Definition 4.2 (Slope-filtration:Definition, L1605-L1611) | `Paper.Defs.Defn42SlopeFiltration` | `frozen` |
| `defn:4_3` | definition | `core` | Definition 4.3 (Slope-subalgebra-definition-derived:label, L1615-L1621) | `Paper.Defs.Defn43IntegralSlopeSubalgebra` | `frozen` |
| `defn:4_5` | definition | `core` | Definition 4.5 (L1697-L1707) | `Paper.Defs.Defn45WheelShuffleAlgebra` | `frozen` |
| `defn:4_10` | definition | `core` | Definition 4.10 (positive-slope-condition, L2084-L2094) | `Paper.Defs.Defn410ShuffleSlopeBound` | `frozen` |
| `defn:4_16` | definition | `core` | Definition 4.16 (Definition-of-wall-subalgebra-in-root-subalgebra:Definition, L2394-L2396) | `Paper.Defs.Defn416RootSubalgebraAndGeneric` | `frozen` |
| `defn:4_18` | definition | `core` | Definition 4.18 (L2436-L2438) | `Paper.Defs.Defn418CattyCornerCurve` | `frozen` |
| `defn:4_19` | definition | `core` | Definition 4.19 (L2442-L2448) | `Paper.Defs.Defn419SlopeIntervalSubmodule` | `frozen` |
| `defn:5_2` | definition | `core` | Definition 5.2 (L2729-L2731) | `Paper.Defs.Defn52MOQuantumLoopGroup` | `frozen` |
| `defn:5_4` | definition | `core` | Definition 5.4 (normalised-wall-subalgebra:definition, L2901-L2903) | `Paper.Defs.Defn54NormalisedWallSubalgebra` | `frozen` |
| `defn:5_5` | definition | `core` | Definition 5.5 (normalised-MO-quantum-loop:definition, L2966-L2968) | `Paper.Defs.Defn55IntegralMOQuantumLoopGroup` | `frozen` |
| `defn:5_18` | definition | `core` | Definition 5.18 (L3724-L3726) | `Paper.Defs.Defn518IntegralNilpotentMOQuantumLoopGroup` | `frozen` |
| `thm:3_1` | theorem | `core` | Theorem 3.1 (Kunneth-isomorphism-for-KHA:label, L794-L796) | `Paper.Statements.Sec3.Thm_3_1_Spec` | `frozen` |
| `thm:3_2` | theorem | `core` | Theorem 3.2 (freeness-of-nilpotent-KHA-and-isomorphism-after-localisation:theorem, L905-L907) | `Paper.Statements.Sec3.Thm_3_2_Spec` | `frozen` |
| `prop:3_3` | proposition | `core` | Proposition 3.3 (minimal-set-generators-KHA:proposition, L1004-L1006) | `Paper.Statements.Sec3.Prop_3_3_Spec` | `frozen` |
| `thm:3_4` | theorem | `core` | Theorem 3.4 (perfect-pairing:label, L1120-L1126) | `Paper.Statements.Sec3.Thm_3_4_Spec` | `frozen` |
| `thm:3_6` | theorem | `core` | Theorem 3.6 (surjectivity-noetherian-lemma-localised:theorem, L1408-L1414) | `Paper.Statements.Sec3.Thm_3_6_Spec` | `frozen` |
| `thm:3_7` | theorem | `core` | Theorem 3.7 (injectivity-of-localised-double-KHA:theorem, L1416-L1421) | `Paper.Statements.Sec3.Thm_3_7_Spec` | `frozen` |
| `prop:3_8` | proposition | `core` | Proposition 3.8 (Integral-nilpotent-noetherian-lemam:label, L1465-L1470) | `Paper.Statements.Sec3.Prop_3_8_Spec` | `frozen` |
| `prop:4_4` | proposition | `core` | Proposition 4.4 (quasi-BPS=slope:prop, L1626-L1632) | `Paper.Statements.Sec4.Prop_4_4_Spec` | `frozen` |
| `thm:4_6` | theorem | `core` | Theorem 4.6 (wheel-shuffle-theorem:theorem, L1711-L1716) | `Paper.Statements.Sec4.Thm_4_6_Spec` | `frozen` |
| `lem:4_8` | lemma | `core` | Lemma 4.8 (L1871-L1881) | `Paper.Statements.Sec4.Lem_4_8_Spec` | `frozen` |
| `prop:4_7` | proposition | `core` | Proposition 4.7 (closed-formula-for-Hopf-pairing:prop, L1851-L1857) | `Paper.Statements.Sec4.Prop_4_7_Spec` | `frozen` |
| `lem:4_9` | lemma | `core` | Lemma 4.9 (nonzero-pairing-result:lem, L1989-L1994) | `Paper.Statements.Sec4.Lem_4_9_Spec` | `frozen` |
| `prop:4_12` | proposition | `core` | Proposition 4.12 (Drinfeld-pairing-to-slope-subalgebra:prop, L2204-L2206) | `Paper.Statements.Sec4.Prop_4_12_Spec` | `frozen` |
| `thm:4_13` | theorem | `core` | Theorem 4.13 (Main-theorem-on-slope-factorisation:Theorem, L2221-L2235) | `Paper.Statements.Sec4.Thm_4_13_Spec` | `frozen` |
| `lem:4_11` | lemma | `core` | Lemma 4.11 (L2097-L2099) | `Paper.Statements.Sec4.Lem_4_11_Spec` | `frozen` |
| `lem:4_15` | lemma | `core` | Lemma 4.15 (L2365-L2367) | `Paper.Statements.Sec4.Lem_4_15_Spec` | `frozen` |
| `thm:4_14` | theorem | `main` | Theorem 4.14 (primitivity:Theorem, L2319-L2321) | `Paper.Statements.Sec4.Thm_4_14_Spec` | `frozen` |
| `lem:4_17` | lemma | `core` | Lemma 4.17 (generic-path-slope-factorization:label, L2411-L2417) | `Paper.Statements.Sec4.Lem_4_17_Spec` | `frozen` |
| `thm:4_20` | theorem | `core` | Theorem 4.20 (general-integral-slope-factorisation:thm, L2452-L2462) | `Paper.Statements.Sec4.Thm_4_20_Spec` | `frozen` |
| `lem:5_1` | lemma | `core` | Lemma 5.1 (flow-condition:lemma, L2544-L2546) | `Paper.Statements.Sec5.Lem_5_1_Spec` | `frozen` |
| `prop:5_3` | proposition | `core` | Proposition 5.3 (wall-set:proposition, L2801-L2807) | `Paper.Statements.Sec5.Prop_5_3_Spec` | `frozen` |
| `prop:5_6` | proposition | `core` | Proposition 5.6 (wall-subalgebra-decomposition:label, L3075-L3081) | `Paper.Statements.Sec5.Prop_5_6_Spec` | `frozen` |
| `lem:5_7` | lemma | `core` | Lemma 5.7 (first-evaluation-injective-lemma:lemma, L3139-L3141) | `Paper.Statements.Sec5.Lem_5_7_Spec` | `frozen` |
| `lem:5_8` | lemma | `main` | Lemma 5.8 (second-evaluation-injective-lemma:lemma, L3180-L3186) | `Paper.Statements.Sec5.Lem_5_8_Spec` | `frozen` |
| `cor:5_9` | corollary | `glue` | Corollary 5.9 (torsion-freeness-of-wall-subalgebra:label, L3274-L3276) | `Paper.Statements.Sec5.Cor_5_9_Spec` | `frozen` |
| `thm:5_10` | theorem | `core` | Theorem 5.10 (Commutativity-of-infty-coproduct-with-infty-stable-envelopes, L3286-L3294) | `Paper.Statements.Sec5.Thm_5_10_Spec` | `frozen` |
| `cor:5_11` | corollary | `glue` | Corollary 5.11 (rationality-of-drinfeld-coproduct:corollary, L3344-L3346) | `Paper.Statements.Sec5.Cor_5_11_Spec` | `frozen` |
| `thm:5_12` | theorem | `core` | Theorem 5.12 (Integral-KHA-coproduct:label, L3352-L3366) | `Paper.Statements.Sec5.Thm_5_12_Spec` | `frozen` |
| `thm:5_13` | theorem | `core` | Theorem 5.13 (Integral-nilpotent-KHA-coproduct:label, L3537-L3551) | `Paper.Statements.Sec5.Thm_5_13_Spec` | `frozen` |
| `prop:5_14` | proposition | `core` | Proposition 5.14 (Description-of-full-attracting-set:label, L3588-L3617) | `Paper.Statements.Sec5.Prop_5_14_Spec` | `frozen` |
| `prop:5_15` | proposition | `core` | Proposition 5.15 (Integrality-for-slope-coproduct:Proposition, L3619-L3621) | `Paper.Statements.Sec5.Prop_5_15_Spec` | `frozen` |
| `lem:5_16` | lemma | `glue` | Lemma 5.16 (transpose-of-stable-envelopes:label, L3675-L3677) | `Paper.Statements.Sec5.Lem_5_16_Spec` | `frozen` |
| `lem:5_17` | lemma | `glue` | Lemma 5.17 (L3711-L3713) | `Paper.Statements.Sec5.Lem_5_17_Spec` | `frozen` |
| `lem:5_19` | lemma | `core` | Lemma 5.19 (Isomorphism-of-MO-and-nilpotent-MO-after-localisation:lemma, L3741-L3743) | `Paper.Statements.Sec5.Lem_5_19_Spec` | `frozen` |
| `thm:5_20` | theorem | `core` | Theorem 5.20 (transpose-map-anti-isomorphism:label, L3763-L3765) | `Paper.Statements.Sec5.Thm_5_20_Spec` | `frozen` |
| `prop:5_21` | proposition | `core` | Proposition 5.21 (transpose-map-anti-isomorphism-for-wall-subalgebra:label, L3779-L3781) | `Paper.Statements.Sec5.Prop_5_21_Spec` | `frozen` |
| `prop:5_22` | proposition | `core` | Proposition 5.22 (transpose-Hopf-algebra:proposition, L3802-L3804) | `Paper.Statements.Sec5.Prop_5_22_Spec` | `frozen` |
| `prop:5_23` | proposition | `core` | Proposition 5.23 (wall-factorization:label, L3812-L3818) | `Paper.Statements.Sec5.Prop_5_23_Spec` | `frozen` |
| `thm:5_24` | theorem | `core` | Theorem 5.24 (triangular-decomposition:thm, L3865-L3871) | `Paper.Statements.Sec5.Thm_5_24_Spec` | `frozen` |
| `lem:6_1` | lemma | `core` | Lemma 6.1 (positive-half-infinite-degree-bounding:lemma, L4131-L4141) | `Paper.Statements.Sec6.Lem_6_1_Spec` | `frozen` |
| `lem:6_2` | lemma | `core` | Lemma 6.2 (L4194-L4202) | `Paper.Statements.Sec6.Lem_6_2_Spec` | `frozen` |
| `lem:6_4` | lemma | `glue` | Lemma 6.4 (block-diagonal-lemma:lemma, L4391-L4397) | `Paper.Statements.Sec6.Lem_6_4_Spec` | `frozen` |
| `thm:6_3` | theorem | `main` | Theorem 6.3 (Hopf-embedding, L4308-L4313) | `Paper.Statements.Sec6.Thm_6_3_Spec` | `frozen` |
| `prop:6_5` | proposition | `core` | Proposition 6.5 (injeticivty-from-KHA-to-MO:label, L4631-L4636) | `Paper.Statements.Sec6.Prop_6_5_Spec` | `frozen` |
| `lem:7_3` | lemma | `core` | Lemma 7.3 (intermediate-lemma:label, L4720-L4725) | `Paper.Statements.Sec7.Lem_7_3_Spec` | `frozen` |
| `thm:7_4` | theorem | `core` | Theorem 7.4 (categorical-slope-factorisation:Theorem, L4763-L4772) | `Paper.Statements.Sec7.Thm_7_4_Spec` | `frozen` |
| `prop:7_5` | proposition | `core` | Proposition 7.5 (Integral-Hopf-embedding, L4785-L4790) | `Paper.Statements.Sec7.Prop_7_5_Spec` | `frozen` |
| `lem:7_6` | lemma | `core` | Lemma 7.6 (second-slope-evaluation:lem, L4835-L4841) | `Paper.Statements.Sec7.Lem_7_6_Spec` | `frozen` |
| `thm:7_2` | theorem | `main` | Theorem 7.2 (isomorphism-of-integral-positive-half:theorem, L4695-L4701) | `Paper.Statements.Sec7.Thm_7_2_Spec` | `frozen` |
| `prop:7_7` | proposition | `core` | Proposition 7.7 (injectivity-of-integral-negative-half:label, L5044-L5055) | `Paper.Statements.Sec7.Prop_7_7_Spec` | `frozen` |
| `thm:7_8` | theorem | `main` | Theorem 7.8 (Isomorphism-main-theorem-on-negative-half:label, L5105-L5111) | `Paper.Statements.Sec7.Thm_7_8_Spec` | `frozen` |
| `thm:7_1` | theorem | `main` | Theorem 7.1 (Main-theorem-on-integral-form:theorem, L4670-L4691) | `Paper.Statements.Sec7.Thm_7_1_Spec` | `frozen` |
| `prop:7_9` | proposition | `core` | Proposition 7.9 (isomorphism-of-localised-wall-subalgebra:proposition, L5542-L5548) | `Paper.Statements.Sec7.Prop_7_9_Spec` | `frozen` |
| `prop:7_10` | proposition | `core` | Proposition 7.10 (identification-of-wall-R-matrices:label, L5556-L5562) | `Paper.Statements.Sec7.Prop_7_10_Spec` | `frozen` |
| `thm:7_11` | theorem | `main` | Theorem 7.11 (isomorphism-of-slope-wall-quasi-triangular:label, L5605-L5611) | `Paper.Statements.Sec7.Thm_7_11_Spec` | `frozen` |
| `prop:7_12` | proposition | `core` | Proposition 7.12 (integrality-for-R-matrix:label, L5616-L5618) | `Paper.Statements.Sec7.Prop_7_12_Spec` | `frozen` |
| `thm:7_13` | theorem | `main` | Theorem 7.13 (main-theorem-just-localised-algebra, L5686-L5692) | `Paper.Statements.Sec7.Thm_7_13_Spec` | `frozen` |
| `prop:7_14` | proposition | `main` | Proposition 7.14 (isomorphism-of-integral-wall-subalgebra:proposition, L5732-L5739) | `Paper.Statements.Sec7.Prop_7_14_Spec` | `frozen` |
| `thm:1_1` | theorem | `main` | Theorem 1.1 (L440-L458) | `Paper.Statements.Sec1.Thm_1_1_Spec` | `frozen` |
| `prop:1_2` | proposition | `main` | Proposition 1.2 (L468-L475) | `Paper.Statements.Sec1.Prop_1_2_Spec` | `frozen` |
| `thm:1_3` | theorem | `main` | Theorem 1.3 (L479-L488) | `Paper.Statements.Sec1.Thm_1_3_Spec` | `frozen` |
| `conj:1_4` | conjecture | `core` | Conjecture 1.4 (L547-L549) | `Paper.Statements.Sec1.Conj_1_4_Spec` | `frozen` |

## Risk-Prioritized Side-by-Side Faithfulness Inspection

### `defn:3_5` — Definition 3.5 (framed-cubic-potential:defn, L1161-L1170) (`definition`, tier=`core`)

- **Paper Statement:** The canonical framed cubic potential W^f = sum_{e in E} (omega_{t(e)} e e^* - omega_{s(e)} e^* e) + sum_{i in I} b_i omega_i a_i over the framed tripled quiver Q_tilde^f and its trace function f_{W^f} = Tr(W^f)(X, Y, A, B, omega).
- **Standing Assumptions:** Q = (I, E) finite quiver permitting multiple parallel edges and self-loops; base ring K_T(pt) = Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E} and base field F = Q(q^{1/2}, t_e)_{e in E}, Integral Hall algebras and tensor products over K_T(pt) are taken modulo K_T(pt)-torsion; GIT stability parameter fixed to theta = (1, ..., 1)
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 3.5 (`framed-cubic-potential:defn`, L1161–L1170, eqs. 30–31)]
    Representation datum `(X_e, Y_e, ω_i, A_i, B_i)` of the framed tripled quiver `Q̃^f`
    for dimension vectors `v, w ∈ ℕ^I` over a commutative ring `R`, equipped with the
    canonical framed cubic potential `W^f = ∑_{e ∈ E} (ω_{t(e)} e e* - ω_{s(e)} e* e) + ∑_{i ∈ I} b_i ω_i a_i`
    and its trace function `f_{W^f} = Tr(W^f)(X, Y, A, B, ω)`. -/
structure Defn35FramedCubicPotential (Q : FiniteMultiQuiver) (v w : DimVec Q)
    (R : Type) [CommRing R] where
  /-- Linear maps `X_e : V_{s(e)} → V_{t(e)}` along `e ∈ E`. -/
  X : (e : Q.E) → Matrix (Fin (v (Q.tgt e))) (Fin (v (Q.src e))) R
  /-- Opposite linear maps `Y_e : V_{t(e)} → V_{s(e)}` along `e* ∈ E^{op}`. -/
  Y : (e : Q.E) → Matrix (Fin (v (Q.src e))) (Fin (v (Q.tgt e))) R
  /-- Vertex endomorphism loops `ω_i : V_i → V_i` for `i ∈ I`. -/
  omega : (i : Q.V) → Matrix (Fin (v i)) (Fin (v i)) R
  /-- Framing maps `A_i : W_i → V_i` for `i ∈ I`. -/
  A : (i : Q.V) → Matrix (Fin (v i)) (Fin (w i)) R
  /-- Coframing maps `B_i : V_i → W_i` for `i ∈ I`. -/
  B : (i : Q.V) → Matrix (Fin (w i)) (Fin (v i)) R
```

### `defn:4_1` — Definition 4.1 (L1580-L1585) (`definition`, tier=`core`)

- **Paper Statement:** The magic window subcategory M(v; delta) of slope delta in M(v)_R^{W_v} ~= R^I generated by equivariant bundles whose T_{G_v}-weights chi satisfy <lambda, chi> in [-(1/2) n_lambda(v) + <lambda, delta>, (1/2) n_lambda(v) + <lambda, delta>] for every cocharacter lambda in N(v).
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 4.1 (`L1580–L1585`, eq. 66)]
    Magic window weight condition `𝕄(v; δ)` of slope `δ ∈ M(v)_ℝ^{W_v} ≅ ℝ^I`:
    every `T_{G_v}`-weight `χ` satisfies
    `⟨λ, χ⟩ ∈ [-(1/2) n_λ(v) + ⟨λ, δ⟩, (1/2) n_λ(v) + ⟨λ, δ⟩]` for every cocharacter `λ ∈ N(v)`. -/
def Defn41MagicWindow (Q : FiniteMultiQuiver) (v : DimVec Q)
    (delta : Q.V → ℝ) (chi : RealWeight Q v) : Prop :=
  ∀ lam : CocharLattice Q v,
    -(1 / (2 : ℝ)) * unframedWindowWidth Q v (intToRealCochar lam) +
        weightPairing (intToRealCochar lam) (vertexToRealWeight delta) ≤
      weightPairing (intToRealCochar lam) chi ∧
    weightPairing (intToRealCochar lam) chi ≤
      (1 / (2 : ℝ)) * unframedWindowWidth Q v (intToRealCochar lam) +
        weightPairing (intToRealCochar lam) (vertexToRealWeight delta)
```

### `defn:4_10` — Definition 4.10 (positive-slope-condition, L2084-L2094) (`definition`, tier=`core`)

- **Paper Statement:** Shuffle slope <= m condition: for F in V_Q, lim_{xi -> infty} F(..., xi z_{i1}, ..., xi z_{ik_i}, z_{i,k_i+1}, ...) / xi^{m . k + <n - k, k>} is finite for all 0 <= k <= n; for G in A_Q^-, lim_{xi -> 0} G(..., xi z_{i1}, ..., xi z_{ik_i}, ...) / xi^{-m . k - <k, n - k>} is finite for all 0 <= k <= n.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 4.10 (`positive-slope-condition` & `negative-slope-condition`, L2084–L2094, eqs. 92–93)]
    Shuffle slope `≤ m` condition in degree `n ∈ ℕ^I`:
    - Positive half (`ξ → ∞`): upper `ξ`-scaling degree `maxDeg k` on the first `k` variables satisfies
      `maxDeg k ≤ m · k + ⟨n - k, k⟩` for all `0 ≤ k ≤ n`;
    - Negative half (`ξ → 0`): lower `ξ`-scaling degree `minDeg k` on the first `k` variables satisfies
      `minDeg k ≥ -m · k - ⟨k, n - k⟩` for all `0 ≤ k ≤ n`. -/
structure Defn410ShuffleSlopeBound (Q : FiniteMultiQuiver) (m : Q.V → ℝ) (n : DimVec Q)
    (isPositiveHalf : Bool) (scalingDeg : DimVec Q → ℝ) : Prop where
  bound_holds :
    ∀ k : DimVec Q, dimLe k n →
      if isPositiveHalf then
        scalingDeg k ≤ dotI m k.toReal + arrowForm (dimSub n k) k.toReal
      else
        -(dotI m k.toReal) - arrowForm k.toReal (dimSub n k) ≤ scalingDeg k
```

### `defn:4_16` — Definition 4.16 (Definition-of-wall-subalgebra-in-root-subalgebra:Definition, L2394-L2396) (`definition`, tier=`core`)

- **Paper Statement:** Given a wall w dual to a primitive vector alpha in N^I \ {0} (gcd(alpha_i) = 1), the root subalgebra B_{m, w} subset B_m generated by the Cartan part and primitive elements in oplus_{k >= 1} B_{m, +/- k alpha}^{+/-}, together with the generic slope subalgebra predicate requiring m . n in Z and n = k alpha for all active horizontal degrees n.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 4.16 (`Definition-of-wall-subalgebra-in-root-subalgebra:Definition`, L2394–L2396)]
    Root subalgebra and generic slope datum `(α, m)` associated to a primitive vector `α ∈ ℕ^I \ {0}`
    (`gcd(α_i)_{i ∈ I} = 1`): every active horizontal degree `n ∈ activeDegrees` resonates integrally
    at slope `m` (`m · n ∈ ℤ`) and lies on a nonnegative multiple `k α` (`k ≥ 0`) of the single
    primitive direction `α`. -/
structure Defn416RootSubalgebraAndGeneric (Q : FiniteMultiQuiver) (m : Q.V → ℝ)
    (alpha : DimVec Q) (activeDegrees : Set (DimVec Q)) : Prop where
  alpha_primitive : IsPrimitiveDimVec alpha
  wall_integral_on_support : ∀ n ∈ activeDegrees, ∃ d : ℤ, dotI m n.toReal = (d : ℝ)
  is_generic_support : ∀ n ∈ activeDegrees, ∃ k : ℕ, n = scaleDimVec k alpha
```

### `defn:4_18` — Definition 4.18 (L2436-L2438) (`definition`, tier=`core`)

- **Paper Statement:** A continuous curve mu : R -> R^I is catty-corner if each coordinate mu_i : R -> R is strictly increasing and mu_i(+/- infty) = +/- infty.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 4.18 (`L2436–L2438`)]
    Continuous catty-corner curve `μ : ℝ → ℝ^I`: each component `μ_i : ℝ → ℝ` is continuous,
    strictly increasing, and satisfies `μ_i(±∞) = ±∞`. -/
structure Defn418CattyCornerCurve (Q : FiniteMultiQuiver) (mu : ℝ → Q.V → ℝ) : Prop where
  continuous_coord : ∀ i : Q.V, Continuous (fun t => mu t i)
  strictMono_coord : ∀ i : Q.V, StrictMono (fun t => mu t i)
  tendsto_atTop : ∀ i : Q.V, Filter.Tendsto (fun t => mu t i) Filter.atTop Filter.atTop
  tendsto_atBot : ∀ i : Q.V, Filter.Tendsto (fun t => mu t i) Filter.atBot Filter.atBot
```

### `defn:4_19` — Definition 4.19 (L2442-L2448) (`definition`, tier=`core`)

- **Paper Statement:** For m', m in R^I with m'_i < m_i for all i in I, the bounded-slope interval Z[q^{+/-1/2}, t_e^{+/-1}]-submodule A_{Q, [m', m]}^{+, Z} (resp. A_{Q, [m', m]}^{+, nilp, Z}) defined by deg_k(F) subset [m' . k - <k, n - k>, m . k + <n - k, k>] for all 0 <= k <= n.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 4.19 (`L2442–L2448`, eq. 117)]
    Bounded-slope interval condition defining `𝒜^{+,ℤ}_{Q, [m', m]}` and `𝒜^{+,nilp,ℤ}_{Q, [m', m]}`:
    `m'_i < m_i` for all `i ∈ I`, and `deg_k(ℱ) ⊂ [m' · k - ⟨k, n - k⟩, m · k + ⟨n - k, k⟩]`
    for all `0 ≤ k ≤ n`. -/
def Defn419SlopeIntervalSubmodule (Q : FiniteMultiQuiver) (m' m : Q.V → ℝ) (n : DimVec Q)
    (degSet : DimVec Q → Set ℤ) : Prop :=
  (∀ i : Q.V, m' i < m i) ∧
  ∀ k : DimVec Q, dimLe k n → ∀ d ∈ degSet k,
    dotI m' k.toReal - arrowForm k.toReal (dimSub n k) ≤ (d : ℝ) ∧
    (d : ℝ) ≤ dotI m k.toReal + arrowForm (dimSub n k) k.toReal
```

### `defn:4_2` — Definition 4.2 (Slope-filtration:Definition, L1605-L1611) (`definition`, tier=`core`)

- **Paper Statement:** For m in R^I, the slope <= m subspace A_{Q, <= m}^{+, Z} (resp. A_{Q, <= m}^{+, nilp, Z}) generated modulo K_T(pt)-torsion by matrix factorisations F whose underlying equivariant bundles satisfy deg_k(F) subset (-infty, m . k + <n - k, k>] for all 0 <= k <= n.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 4.2 (`Slope-filtration:Definition`, L1605–L1611)]
    Slope `≤ m` filtration degree bound defining `𝒜^{+,ℤ}_{Q, ≤ m}` and `𝒜^{+,nilp,ℤ}_{Q, ≤ m}`:
    for all `0 ≤ k ≤ n`, `deg_k(ℱ) ⊂ (-∞, m · k + ⟨n - k, k⟩]`. -/
def Defn42SlopeFiltration (Q : FiniteMultiQuiver) (m : Q.V → ℝ) (n : DimVec Q)
    (degSet : DimVec Q → Set ℤ) : Prop :=
  ∀ k : DimVec Q, dimLe k n → ∀ d ∈ degSet k,
    (d : ℝ) ≤ dotI m k.toReal + arrowForm (dimSub n k) k.toReal
```

### `defn:4_3` — Definition 4.3 (Slope-subalgebra-definition-derived:label, L1615-L1621) (`definition`, tier=`core`)

- **Paper Statement:** For m in R^I, the integral slope subalgebra B_m^{+, Z} (resp. B_m^{+, nilp, Z}) generated modulo K_T(pt)-torsion by matrix factorisations F whose underlying equivariant bundles satisfy deg_k(F) subset [m . k - <k, n - k>, m . k + <n - k, k>] for all 0 <= k <= n.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 4.3 (`Slope-subalgebra-definition-derived:label`, L1615–L1621)]
    Integral slope subalgebra degree bound defining `ℬ^{+,ℤ}_m` and `ℬ^{+,nilp,ℤ}_m`:
    for all `0 ≤ k ≤ n`, `deg_k(ℱ) ⊂ [m · k - ⟨k, n - k⟩, m · k + ⟨n - k, k⟩]`
    (which at `k = n` fixes the total vertical degree `vdeg = m · n`). -/
def Defn43IntegralSlopeSubalgebra (Q : FiniteMultiQuiver) (m : Q.V → ℝ) (n : DimVec Q)
    (degSet : DimVec Q → Set ℤ) : Prop :=
  ∀ k : DimVec Q, dimLe k n → ∀ d ∈ degSet k,
    dotI m k.toReal - arrowForm k.toReal (dimSub n k) ≤ (d : ℝ) ∧
    (d : ℝ) ≤ dotI m k.toReal + arrowForm (dimSub n k) k.toReal
```

### `defn:4_5` — Definition 4.5 (L1697-L1707) (`definition`, tier=`core`)

- **Paper Statement:** The shuffle algebra S_Q^+ subset V_Q of color-symmetric Laurent polynomials F(..., z_{i1}, ..., z_{in_i}, ...) satisfying the wheel conditions F|_{z_{ia} = q z_{jb}/t_e = q z_{ic}} = F|_{z_{ja} = t_e z_{ib} = q z_{jc}} = 0 for all edges e = ij and a != c (pairwise distinct a, b, c when i = j).
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 4.5 (`L1697–L1707`)]
    Wheel-condition shuffle subspace `𝒮^+_Q ⊂ 𝒱_Q` in degree `n ∈ ℕ^I` over a commutative ring `R`
    with parameters `q = qHalf^2` and `(t_e)_{e ∈ E}`:
    `F` is color-symmetric under `∏_{i ∈ I} S_{n_i}` and vanishes on every wheel specialization
    `z_{ia} = (q / t_e) z_{jb} = q z_{ic}` and `z_{ja'} = t_e z_{ib'} = q z_{jc'}` for every arrow
    `e : i → j` and `a ≠ c` (with `a, b, c` pairwise distinct when `i = j`). -/
structure Defn45WheelShuffleAlgebra (Q : FiniteMultiQuiver) (n : DimVec Q)
    {R : Type} [CommRing R] (q : R) (t : Q.E → R)
    (evalFn : (GaugeIndex Q n → R) → R) : Prop where
  color_symm :
    ∀ (sigma : VertexWeylPerm Q n) (z : GaugeIndex Q n → R),
      evalFn (fun idx => z ⟨idx.1, sigma idx.1 idx.2⟩) = evalFn z
  wheel_first :
    ∀ (e : Q.E) (a c : Fin (n (Q.src e))) (b : Fin (n (Q.tgt e))) (z : GaugeIndex Q n → R),
      a ≠ c →
      (⟨Q.src e, a⟩ : GaugeIndex Q n) ≠ ⟨Q.tgt e, b⟩ →
      (⟨Q.tgt e, b⟩ : GaugeIndex Q n) ≠ ⟨Q.src e, c⟩ →
      z ⟨Q.src e, a⟩ * t e = q * z ⟨Q.tgt e, b⟩ →
      z ⟨Q.src e, a⟩ = q * z ⟨Q.src e, c⟩ →
      evalFn z = 0
  wheel_second :
    ∀ (e : Q.E) (a c : Fin (n (Q.tgt e))) (b : Fin (n (Q.src e))) (z : GaugeIndex Q n → R),
      a ≠ c →
      (⟨Q.tgt e, a⟩ : GaugeIndex Q n) ≠ ⟨Q.src e, b⟩ →
      (⟨Q.src e, b⟩ : GaugeIndex Q n) ≠ ⟨Q.tgt e, c⟩ →
      z ⟨Q.tgt e, a⟩ = t e * z ⟨Q.src e, b⟩ →
      z ⟨Q.tgt e, a⟩ = q * z ⟨Q.tgt e, c⟩ →
      evalFn z = 0
```

### `defn:5_18` — Definition 5.18 (L3724-L3726) (`definition`, tier=`core`)

- **Paper Statement:** The integral nilpotent Maulik-Okounkov quantum loop group U_q^{MO, nilp, Z}(g_hat_Q) subset prod_w End^{fin}_{K_{T_w}(pt)}(K_{T_w}(L_Q(w))) generated by one-sided Laurent matrix coefficients of R^{infty, L} at a = 0, infty and integral nilpotent wall subalgebras U_q^{MO, nilp, Z}(g_w) across all walls w.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 5.18 (`L3724–L3726`)]
    Integral nilpotent Maulik-Okounkov quantum loop group `U_q^{MO, nilp, ℤ}(ĝ_Q)` inside the
    sector-finite nilpotent endomorphism algebra `NilpEndAlg` (`∏_w End^{fin}_{K_{T_w}(pt)}(K_{T_w}(ℒ_Q(w)))`),
    generated by one-sided Laurent expansion matrix coefficients of `ℛ^{∞, ℒ}` at `a = 0, ∞`
    and integral nilpotent wall subalgebras `U_q^{MO, nilp, ℤ}(g_w)` across all walls `w`. -/
structure Defn518IntegralNilpotentMOQuantumLoopGroup (Q : FiniteMultiQuiver) (F NilpEndAlg : Type)
    [Field F] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (rings : NormalisedEquivariantRingDatum Q F) where
  nilpMoInt : Subalgebra rings.KTpt NilpEndAlg
  nilpMoPosInt : Subalgebra rings.KTpt NilpEndAlg
  nilpMoCartanInt : Subalgebra rings.KTpt NilpEndAlg
  nilpMoNegInt : Subalgebra rings.KTpt NilpEndAlg
  nilpWallInt : (Q.V → ℝ) → Subalgebra rings.KTpt NilpEndAlg
  nilpWallPosInt : (Q.V → ℝ) → Subalgebra rings.KTpt NilpEndAlg
  pos_le_nilpMo : nilpMoPosInt ≤ nilpMoInt
  cartan_le_nilpMo : nilpMoCartanInt ≤ nilpMoInt
  neg_le_nilpMo : nilpMoNegInt ≤ nilpMoInt
  wall_le_nilpMo : ∀ m : Q.V → ℝ, nilpWallInt m ≤ nilpMoInt
  wallPos_le_nilpWall : ∀ m : Q.V → ℝ, nilpWallPosInt m ≤ nilpWallInt m
```

### `defn:5_2` — Definition 5.2 (L2729-L2731) (`definition`, tier=`core`)

- **Paper Statement:** The localised Maulik-Okounkov quantum loop group U_q^{MO}(g_hat_Q) as the Q(q^{1/2}, t_e)_{e in E}-subalgebra of prod_w End(K(w)) generated by the separate one-sided Laurent expansion matrix coefficients of R_C^m(a/a_0) around a_0 = 0 and a_0 = infty across auxiliary spaces V_0 and duals V_0^v.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 5.2 (`L2729–L2731`, eq. 128)]
    Localised Maulik-Okounkov quantum loop group datum inside an ambient `𝔽`-operator algebra `EndAlg`
    (`∏_w End(K(w))`): generated as an `𝔽`-subalgebra by the separate one-sided Laurent expansion matrix
    coefficients of `ℛ^m_ℭ(a / a_0)` around `a_0 = 0` and `a_0 = ∞` across auxiliary and dual auxiliary
    spaces, independent of generic slope `m ∈ ℝ^I`, and equipped at each slope `m` with geometric
    coproduct `Δ^{MO}_m` (conjugation by `Stab_{ℭ, m}`), antipode `S^{MO}_m`, and counit `ϵ` on `K(0) = 𝔽`. -/
structure Defn52MOQuantumLoopGroup (F EndAlg : Type) [Field F] [Ring EndAlg] [Algebra F EndAlg] where
  /-- Localised MO quantum loop group `U_q^{MO}(ĝ_Q) ⊆ EndAlg`. -/
  carrier : Subalgebra F EndAlg
  /-- Positive, Cartan, and negative localised subalgebras `U_q^{MO, +}`, `U_q^{MO, 0}`, `U_q^{MO, -}`. -/
  posHalf : Subalgebra F EndAlg
  cartanHalf : Subalgebra F EndAlg
  negHalf : Subalgebra F EndAlg
  pos_le : posHalf ≤ carrier
  cartan_le : cartanHalf ≤ carrier
  neg_le : negHalf ≤ carrier
  /-- Counit homomorphism `ϵ : U_q^{MO}(ĝ_Q) → 𝔽` via restriction to the vacuum sector `K(0) = 𝔽`. -/
  counit : carrier →ₐ[F] F
  /-- Geometric antipode `S_m^{MO} : U_q^{MO}(ĝ_Q) → U_q^{MO}(ĝ_Q)^{op}` at slope `m`. -/
  antipodeOp : carrier →ₐ[F] MulOpposite carrier
```

### `defn:5_4` — Definition 5.4 (normalised-wall-subalgebra:definition, L2901-L2903) (`definition`, tier=`core`)

- **Paper Statement:** The normalised integral wall subalgebra U_q^{MO, Z, nor}(g_w) (and graded halves U_q^{MO, +/-, Z, nor}(g_w)_{+/- n}) obtained from U_q^{MO, Z}(g_w) by inverting (1 - q^{k/2}) for all k in Z \ {0}.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 5.4 (`normalised-wall-subalgebra:definition`, L2901–L2903)]
    Integral wall subalgebra `U_q^{MO, ℤ}(g_w)` (with `ℕ^I`-graded halves `U_q^{MO, ±, ℤ}(g_w)`)
    and its normalised integral form `U_q^{MO, ℤ, nor}(g_w)` obtained by inverting `(1 - q^{k/2})`
    for all `k ∈ ℤ \ {0}` inside `EndAlg`. -/
structure Defn54NormalisedWallSubalgebra (Q : FiniteMultiQuiver) (F EndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg]
    (rings : NormalisedEquivariantRingDatum Q F) where
  /-- Integral full, positive, Cartan, and negative wall subalgebras over `KTpt`. -/
  wallInt : Subalgebra rings.KTpt EndAlg
  wallPosInt : Subalgebra rings.KTpt EndAlg
  wallCartanInt : Subalgebra rings.KTpt EndAlg
  wallNegInt : Subalgebra rings.KTpt EndAlg
  /-- `ℕ^I`-graded pieces `U_q^{MO, +, ℤ}(g_w)_n` and `U_q^{MO, -, ℤ}(g_w)_{-n}`. -/
  wallPosPiece : DimVec Q → Submodule rings.KTpt EndAlg
  wallNegPiece : DimVec Q → Submodule rings.KTpt EndAlg
  pos_le_wall : wallPosInt ≤ wallInt
  cartan_le_wall : wallCartanInt ≤ wallInt
  neg_le_wall : wallNegInt ≤ wallInt
```

### `defn:5_5` — Definition 5.5 (normalised-MO-quantum-loop:definition, L2966-L2968) (`definition`, tier=`core`)

- **Paper Statement:** The integral Maulik-Okounkov quantum loop group U_q^{MO, Z}(g_hat_Q) subset prod_w End_{K_{T_w}(pt)}(K_{T_w}(M_Q(w))) generated by integral wall subalgebras U_q^{MO, +/-, Z}(g_w) across all walls w and U_q^{MO, 0, Z}(g_hat_Q) from R^infty at a = 0, infty, together with its normalised form U_q^{MO, Z, nor}(g_hat_Q).
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Defs.lean`):**

```lean
/-- [Paper Definition 5.5 (`normalised-MO-quantum-loop:definition`, L2966–L2968)]
    Integral Maulik-Okounkov quantum loop group `U_q^{MO, ℤ}(ĝ_Q)` generated over `KTpt` by
    all integral wall subalgebras `U_q^{MO, ±, ℤ}(g_w)` together with `U_q^{MO, 0, ℤ}(ĝ_Q)` (from
    one-sided Laurent coefficients of `ℛ^∞` at `a = 0, ∞`), and its normalised form
    `U_q^{MO, ℤ, nor}(ĝ_Q)` over `KTptNor`. -/
structure Defn55IntegralMOQuantumLoopGroup (Q : FiniteMultiQuiver) (F EndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg]
    (rings : NormalisedEquivariantRingDatum Q F) where
  moInt : Subalgebra rings.KTpt EndAlg
  moPosInt : Subalgebra rings.KTpt EndAlg
  moCartanInt : Subalgebra rings.KTpt EndAlg
  moNegInt : Subalgebra rings.KTpt EndAlg
  pos_le_mo : moPosInt ≤ moInt
  cartan_le_mo : moCartanInt ≤ moInt
  neg_le_mo : moNegInt ≤ moInt
```

### `ext:nak01_quiver_freeness` — Literature [Nak98, Nak01, MN18] (`external_hypothesis`, tier=`core`)

- **Paper Statement:** Freeness of equal finite rank of K_{T' x G_w}(M_Q(v, w)) and K_{T' x G_w}(L_Q(v, w)) over K_{T' x G_w}(pt), nondegenerate intersection pairing p_*(F (x)^L i_* G), and Kirwan surjectivity of tautological bundles.
- **Standing Assumptions:** Q = (I, E) finite quiver permitting multiple parallel edges and self-loops; base ring K_T(pt) = Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E} and base field F = Q(q^{1/2}, t_e)_{e in E}, Integral Hall algebras and tensor products over K_T(pt) are taken modulo K_T(pt)-torsion; GIT stability parameter fixed to theta = (1, ..., 1)
- **External Citation:** H. Nakajima (1998) Duke Math. J. 91; H. Nakajima (2001) JAMS 14, Theorem 7.3.5; K. McGerty and T. Nevins (2018) Invent. Math. 212.
- **Lean Source (`Paper/ExternalHypotheses.lean`):**

```lean
/-- `[Nak98, Nak01, MN18]` Nakajima (1998), Nakajima (2001) Theorem 7.3.5, McGerty–Nevins (2018):
    Freeness of equal finite rank of `K_{T' × G_w}(ℳ_Q(v, w))` and `K_{T' × G_w}(ℒ_Q(v, w))`
    over `K_{T' × G_w}(pt)`, nondegenerate intersection pairing `p_*(ℱ ⊗^𝕃 i_* 𝒢)` identifying
    `K_{T_w}(ℒ_Q(v, w)) ≃ K_{T_w}(ℳ_Q(v, w))^∨`, and Kirwan surjectivity of tautological bundles. -/
structure Nak01QuiverVarietyLiterature (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg) : Prop where
  /-- Transpose map `pkg.sectorTranspose` maps `KTpt`-integral MO operators bijectively onto
      nilpotent `KTpt`-integral MO operators. -/
  transpose_preserves_kt_rings :
    (pkg.rings.qHalf : F) ≠ 0 ∧
    (∀ x ∈ pkg.moGlobalInt.moInt, (pkg.sectorTranspose x).unop ∈ pkg.moNilpInt.nilpMoInt) ∧
    (∀ y ∈ pkg.moNilpInt.nilpMoInt,
      pkg.sectorTranspose.symm (MulOpposite.op y) ∈ pkg.moGlobalInt.moInt)
```

### `ext:negut_shuffle_double` — Literature [N21, N22, N23, N26] (`external_hypothesis`, tier=`core`)

- **Paper Statement:** Normalised wheel-shuffle isomorphism Y : A_Q^+ ~= S_Q^+, minimal generation of A_Q^{ext}, localised cyclic surjectivity and faithful action on prod_w End(K(w)), reduced nondegeneracy of the Drinfeld pairing on B_m^+ x B_m^-, localised slope factorisation of A_Q^{ext} and its universal R-matrix, interval shuffle slope bounds, and quasi-orthogonality of ordered dual slope bases.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **External Citation:** A. Negut (2023) Crelles J. 795; A. Negut (2023) JIMJ 22.4, Thm 1.1, Prop 3.18, Cor 3.20-3.21; A. Negut (2023) arXiv:2303.12041, Prop 2.10, 2.17, 2.18; A. Negut (2026) arXiv:2602.01130, Prop 3.3.
- **Lean Source (`Paper/ExternalHypotheses.lean`):**

```lean
/-- `[N21, N22, N23, N26]` Neguț (2021, 2022, 2023, 2026):
    (1) Normalised wheel-shuffle isomorphism `Y : 𝒜_Q^+ ≃ 𝒮_Q^+` (`[N21]`, `[N23, (2.26)]`);
    (2) Minimal generation of `𝒜_Q^{ext}` (`[N23, Prop 2.10]`), cyclic surjectivity on `K(v, w)` (`[N23, Prop 2.18]`),
        and faithful representation `𝒜_Q^{ext} ↪ ∏_w End(K(w))` (`[N23, Prop 2.17]`);
    (3) Bialgebra property and horizontal-degree nondegeneracy of the Drinfeld pairing on `ℬ_m^+ × ℬ_m^- → 𝔽`
        (`[N22, Prop 3.18]`);
    (4) Localised slope factorisation of `𝒜_Q^±`, `𝒜_Q^{ext}`, and universal `R`-matrix (`[N22, Thm 1.1]`),
        bounded-interval shuffle characterisation (`[N26, Prop 3.3]`), and quasi-orthogonality of ordered
        dual slope bases (`[N22, Cor 3.20–3.21]`). -/
structure NegutShuffleAndDoubleKHALiterature (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg) : Prop where
  /-- Localised slope subalgebras generate `𝒜_Q^+` and `𝒜_Q^-` along any positive direction. -/
  loc_slope_gen_pos :
    ∀ (m : Q.V → ℝ),
      (⨆ r : ℝ, pkg.bSlopePosLoc (fun i => m i + r * stabilityTheta Q i)) = pkg.aPosLoc
  loc_slope_gen_neg :
    ∀ (m : Q.V → ℝ),
      (⨆ r : ℝ, pkg.bSlopeNegLoc (fun i => m i + r * stabilityTheta Q i)) = pkg.aNegLoc
  /-- Extended double KHA `𝒜_Q^{ext}` is generated inside `EndAlg` by `𝒜_Q^+`, `𝒜_Q^{0, ext}`, and `𝒜_Q^-`. -/
  ext_double_triangular_gen :
    pkg.aPosLoc ⊔ pkg.aCartanExtLoc ⊔ pkg.aNegLoc = pkg.aExt
```

### `ext:okounkov_smirnov_stab` — Literature [O15, AO21, O21, OS22, Z24-2] (`external_hypothesis`, tier=`core`)

- **Paper Statement:** Existence, uniqueness, and triangle lemma for K-theoretic stable envelopes Stab_{C, m}, closed-flow correspondence characterization of Attr_C^f, local constancy outside affine root walls w_{alpha, n}, Yang-Baxter equation and spectral monomiality of wall R-matrices, dual convolution inverse of Stab_{C, m}, and asymptotic block-diagonality relative to Stab_infty.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **External Citation:** A. Okounkov (2017) IAS/Park City, Ex 10.2.14; M. Aganagic and A. Okounkov (2021) JAMS 34; A. Okounkov (2021) LMP 111; A. Okounkov and A. Smirnov (2022) Invent. Math. 229, Prop 1, 3, 4; T. Zhu (2024) arXiv:2408.15560; A. Negut (2023) Lem 3.11.
- **Lean Source (`Paper/ExternalHypotheses.lean`):**

```lean
/-- `[O15, AO21, O21, OS22, Z24-2]` Okounkov (2015, 2021), Aganagic–Okounkov (2021),
    Okounkov–Smirnov (2022), Zhu (2024):
    Existence, uniqueness, and triangle lemma of `K`-theoretic stable envelopes `Stab_{ℭ, m}`,
    closed-flow correspondence characterization of `Attr_ℭ^f`, wall hyperplane local constancy `w_{α, n}`,
    Yang-Baxter equation and spectral monomiality of wall `R`-matrices `q^{-Ω} R_w^±` and `R_w^± q^{-Ω}`,
    dual stable envelope convolution inverse, and asymptotic block-diagonality relative to `Stab_∞`. -/
structure OkounkovSmirnovStableEnvelopeLiterature (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg) : Prop where
  /-- Global positive/negative integral MO halves are generated by the wall subalgebras across all walls. -/
  mo_pos_gen_by_walls :
    ∀ (m : Q.V → ℝ),
      (⨆ t : ℝ, (pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallPosInt) =
        pkg.moGlobalInt.moPosInt
  mo_neg_gen_by_walls :
    ∀ (m : Q.V → ℝ),
      (⨆ t : ℝ, (pkg.moWall (fun i => m i + t * stabilityTheta Q i)).wallNegInt) =
        pkg.moGlobalInt.moNegInt
  mo_nilp_pos_gen_by_walls :
    ∀ (m : Q.V → ℝ),
      (⨆ t : ℝ, pkg.moNilpInt.nilpWallPosInt (fun i => m i + t * stabilityTheta Q i)) =
        pkg.moNilpInt.nilpMoPosInt
  /-- Localised MO halves and Cartan coincide with the `𝔽`-spans of their integral generators,
      and `U_q^{MO}(ĝ_Q)` is generated by `U_q^{MO, +}`, `U_q^{MO, 0}`, and `U_q^{MO, -}`. -/
  mo_loc_from_int :
    Algebra.adjoin F (pkg.moGlobalInt.moPosInt : Set EndAlg) = pkg.moLoc.posHalf ∧
    Algebra.adjoin F (pkg.moGlobalInt.moNegInt : Set EndAlg) = pkg.moLoc.negHalf ∧
    pkg.moLoc.posHalf ⊔ pkg.moLoc.cartanHalf ⊔ pkg.moLoc.negHalf = pkg.moLoc.carrier
```

### `ext:pt25_pa21_hls20_windows` — Literature [Pa21, Pa23-2, PT25, HLS20, COZZ25] (`external_hypothesis`, tier=`core`)

- **Paper Statement:** Subset-cocharacter facet description and Weyl convexity of magic window polytopes, Hall coproduct coassociativity, Crawley-Boevey framed window semiorthogonal decomposition, and critical nonabelian stable envelope window equivalence inverse to GIT restriction.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **External Citation:** T. Padurariu (2021) arXiv:2106.05176 Thm 1.1; T. Padurariu (2023) IMRN; T. Padurariu and Y. Toda (2025) Compositio Math. 161.8, Prop 2.9, 2.31, Thm 3.1, 4.1; D. Halpern-Leistner and S. Sam (2020) JAMS 33; Y. Cao, A. Okounkov, Y. Zhou, Z. Zhou (2025).
- **Lean Source (`Paper/ExternalHypotheses.lean`):**

```lean
/-- `[Pa21, Pa23-2, PT25, HLS20, COZZ25]` Pădurariu (2021, 2023), Pădurariu–Toda (2025),
    Halpern-Leistner–Sam (2020), Cao–Okounkov–Zhou–Zhou (2025):
    (1) Convexity & subset/block cocharacter characterisation of unframed and framed magic window polytopes
        (`[PT25, Prop 2.9 & Prop 2.31]`);
    (2) Coassociativity of the integral Hall coproduct (`[Pa23-2]`);
    (3) Single-wall and global Crawley-Boevey framed window semiorthogonal decompositions
        (`[Pa21, Thm 1.1]`, `[PT25, Thm 3.1 & Thm 4.1]`);
    (4) Nonabelian stable envelope functor `Ψ^A_m` inverse to `j_θ^*` on framed magic windows
        (`[HLS20]`, `[COZZ25]`). -/
structure PT25PadurariuHLSWindowLiterature (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg) : Prop where
  /-- Unnormalised integral positive wall operators decompose via framed single-wall SOD into `ℬ_{m + μθ}^{+, ℤ}`. -/
  single_wall_sod_pos_inclusion :
    ∀ (m : Q.V → ℝ) (mu : ℝ),
      (pkg.moWall (fun i => m i + mu * stabilityTheta Q i)).wallPosInt ≤
        pkg.bSlopePosInt (fun i => m i + mu * stabilityTheta Q i)
```

### `ext:vv22_koszul_thomason` — Literature [I13, VV22, Qui73] (`external_hypothesis`, tier=`core`)

- **Paper Statement:** Derived Koszul equivalence Theta : MF_T^{gr}(X_n^{Q_tilde}, f_W) ~= D^b Coh_T(Y_n) (and framed/nilpotent-support versions), equivariant Thomason localisation along positive-weight contracting torus actions, and equivariant Quillen G_0 devissage + open restriction surjectivity.
- **Standing Assumptions:** Q = (I, E) finite quiver permitting multiple parallel edges and self-loops; base ring K_T(pt) = Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E} and base field F = Q(q^{1/2}, t_e)_{e in E}, Integral Hall algebras and tensor products over K_T(pt) are taken modulo K_T(pt)-torsion; GIT stability parameter fixed to theta = (1, ..., 1)
- **External Citation:** M. U. Isik (2013) IMRN; M. Varagnolo and E. Vasserot (2022) Selecta Math. 28:7, Lemma 2.4.1; D. Quillen (1973).
- **Lean Source (`Paper/ExternalHypotheses.lean`):**

```lean
/-- `[I13, VV22, Qui73]` Isik (2013), Varagnolo–Vasserot (2022) Lemma 2.4.1, Quillen (1973):
    (1) Derived Koszul equivalence `Θ : MF_T^{gr}(𝒳_n^{Q̃}, f_W) ≃ D^b Coh_T(𝒴_n)` (and framed/nilpotent-support
        versions, eqs. 11, 16, 35, 37);
    (2) Equivariant Thomason localisation: whenever a 1-PS `γ : ℂ^* → T` acts with strictly positive weights
        on all double-quiver arrows and no nontrivial `γ`-character vanishes in `𝔽`, pushforward
        `i_* : K_T(Λ_n)_{loc} → K_T(𝒴_n)_{loc}` is an isomorphism (`Theorem 3.2`);
    (3) Equivariant Quillen `G_0` dévissage (`G_0^G(Z) ≃ G_0^G(Z_{red})`), flat vector-bundle pullback
        isomorphism, and open `G_0`-restriction surjectivity (`Proposition 3.8` & `Theorem 7.8` Step 2). -/
structure VV22KoszulThomasonLiterature (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg) : Prop where
  /-- Localising `𝒜_Q^{+, ℤ}` and `i_*(𝒜_Q^{+, nilp, ℤ})` to `𝔽` both recover `𝒜_Q^+`. -/
  nilp_loc_eq_preproj_loc :
    Algebra.adjoin F (pkg.aPosInt : Set EndAlg) = pkg.aPosLoc ∧
    Algebra.adjoin F (pkg.aNegNilpOpInt : Set EndAlg) = pkg.aNegLoc
  /-- Quillen `G_0` localisation right-exactness (`G_0(X) / i_* G_0(Z) ≃ G_0(U)`): open restriction
      `j^* = equiv ∘ mkQ` onto the open complement is surjective. -/
  open_g0_restriction_surjective :
    ∀ {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (Z : Submodule R M) (equiv : (M ⧸ Z) ≃ₗ[R] N),
      Function.Surjective (equiv.toLinearMap.comp (Submodule.mkQ Z))
```

### `ext:zz26_kunneth_slope` — Literature [ZZ26] (`external_hypothesis`, tier=`core`)

- **Paper Statement:** Integral Kunneth isomorphism TS : K_T(Y_{n_1}) (x)_{K_T(pt)} K_T(Y_{n_2}) -> K_T(Y_{n_1} x Y_{n_2}) for preprojective and strictly nilpotent stacks, and ordered integral slope factorisation along catty-corner curves.
- **Standing Assumptions:** Q = (I, E) finite quiver permitting multiple parallel edges and self-loops; base ring K_T(pt) = Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E} and base field F = Q(q^{1/2}, t_e)_{e in E}, Integral Hall algebras and tensor products over K_T(pt) are taken modulo K_T(pt)-torsion; GIT stability parameter fixed to theta = (1, ..., 1)
- **External Citation:** Yehao Zhou and Tianqing Zhu (2026), The Kunneth formula for preprojective stacks and integral slope factorization for the twisted Hall product, arXiv:2612.13185.
- **Lean Source (`Paper/ExternalHypotheses.lean`):**

```lean
/-- `[ZZ26]` Yehao Zhou and Tianqing Zhu (2026), *The Künneth formula for preprojective stacks
    and integral slope factorization for the twisted Hall product*, arXiv:2612.13185:
    (1) Integral Künneth isomorphism `TS : K_T(𝒴_{n_1}) ⊗_{K_T(pt)} K_T(𝒴_{n_2}) ≃ K_T(𝒴_{n_1} × 𝒴_{n_2})`
        and its strictly nilpotent counterpart (eq. 18);
    (2) Closure of quasi-BPS window subcategories under the twisted Hall product (`Proposition 4.4`);
    (3) Ordered integral slope factorisation `⨂^→_{t ∈ ℝ} ℬ_{μ(t)}^{+, (nilp), ℤ} ≃ 𝒜_Q^{+, (nilp), ℤ}`
        along any continuous catty-corner curve `μ` (`(104)`, `Theorem 4.20`), yielding split
        `K_T(pt)`-saturated direct summands. -/
structure ZZ26KunnethAndSlopeLiterature (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg) : Prop where
  /-- Integral Künneth isomorphism across all dimension pairs `(n_1, n_2) ∈ ℕ^I × ℕ^I` and
      torsion-free `KTpt`-lattice injectivity inside `𝔽`-vector spaces (§2.1, Item 3). -/
  preproj_kunneth_iso :
    (∀ {R : Type} [CommRing R] (M1 M2 : Type) [AddCommGroup M1] [Module R M1]
      [AddCommGroup M2] [Module R M2] {P : Type} [AddCommGroup P] [Module R P]
      (ts : TensorProduct R M1 M2 ≃ₗ[R] P), Function.Bijective ts) ∧
    (∀ {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
      (f : V →ₗ[F] W) (MV : Submodule pkg.rings.KTpt V),
      Function.Injective f → ∀ x y : MV, f x.1 = f y.1 → x = y)
  /-- Integral positive Hall algebra is generated by its slope subalgebras along any generic line `m + t θ`. -/
  global_slope_gen_pos :
    ∀ (m : Q.V → ℝ),
      (⨆ t : ℝ, pkg.bSlopePosInt (fun i => m i + t * stabilityTheta Q i)) = pkg.aPosInt
  /-- Integral nilpotent positive Hall algebra is generated by its slope subalgebras along `m + t θ`. -/
  global_slope_gen_nilp :
    ∀ (m : Q.V → ℝ),
      (⨆ t : ℝ, pkg.bSlopeNilpPosInt (fun i => m i + t * stabilityTheta Q i)) = pkg.aPosNilpInt
  /-- Integral opposite nilpotent Hall algebra is generated by its negative slope subalgebras along `m + t θ`. -/
  global_slope_gen_neg :
    ∀ (m : Q.V → ℝ),
      (⨆ t : ℝ, pkg.bSlopeNegInt (fun i => m i + t * stabilityTheta Q i)) = pkg.aNegNilpOpInt
```

### `conj:1_4` — Conjecture 1.4 (L547-L549) (`conjecture`, tier=`core`)

- **Paper Statement:** The extended positive slope subalgebra B_0^{>=} (resp. the braided positive half B_0^+ inside B_0^{>=}) is a Hopf algebra (resp. braided algebra) deformation of the universal enveloping algebra of the extended (resp. positive half) BPS Lie algebra U(n_Q^{BPS}).
- **Standing Assumptions:** Q = (I, E) is a finite quiver permitting multiple parallel edges and self-loops, Every integral Hall algebra object denotes the N^I-graded Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-module modulo its K_T(pt)-torsion submodule; F = Q(q^{1/2}, t_e)_{e in E}; M^{nor} inverts (1 - q^{k/2}) for k in Z \ {0}
- **Lean Source (`Paper/Statements/Sec1.lean`):**

```lean
/-- [Paper Conjecture 1.4 (`L547–L549`)]
    Open conjecture (`"kind": "conjecture"` — stated faithfully and frozen; never asserted as proved):
    For every finite multi-quiver `Q = (I, E)`, the extended positive slope-`0` subalgebra `ℬ_0^≥`
    (resp. the braided positive half `ℬ_0^+` inside `ℬ_0^≥`, governed integrally by
    `Defn43IntegralSlopeSubalgebra Q (fun _ => 0)`) is a flat Hopf algebra (resp. braided algebra)
    deformation over `R = ℤ[q^{±1/2}, t_e^{±1}]_{e ∈ E}` of the universal enveloping algebra of the
    extended (resp. positive half) preprojective BPS Lie algebra `U(𝔫_Q^{BPS})`: i.e., modulo the
    augmentation ideal `I_1 = (q^{1/2} - 1, t_e - 1)_{e ∈ E}` corresponding to `(q^{1/2}, t_e) ↦ (1, 1)`,
    `ℬ_0^+ / I_1 ℬ_0^+` is isomorphic as an `ℕ^I`-graded algebra to `U(𝔫_Q^{BPS})` with `deg_k`
    degree bounds specialized to `[-⟨k, n - k⟩, ⟨n - k, k⟩]`. -/
def Conj_1_4_Spec : Prop :=
  ∀ (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg)
    (_hZZ : ZZ26KunnethAndSlopeLiterature Q F EndAlg NilpEndAlg pkg)
    (augIdeal : Ideal pkg.rings.KTpt),
    (⟨(pkg.rings.qHalf : F) - 1,
        pkg.rings.KTpt.sub_mem pkg.rings.qHalf_mem pkg.rings.KTpt.one_mem⟩ : pkg.rings.KTpt) ∈
      augIdeal →
    (∀ e : Q.E,
      (⟨(pkg.rings.tParam e : F) - 1,
          pkg.rings.KTpt.sub_mem (pkg.rings.tParam_mem e) pkg.rings.KTpt.one_mem⟩ : pkg.rings.KTpt) ∈
        augIdeal) →
    ∃ (pieceB0 : DimVec Q → Submodule pkg.rings.KTpt (pkg.bSlopePosInt (fun _ => 0)))
      (degSupport : DimVec Q → DimVec Q → Set ℤ)
      (UBPS : Type) (_ : Ring UBPS) (_ : Algebra pkg.rings.KTpt UBPS)
      (pieceBPS : DimVec Q → Submodule pkg.rings.KTpt UBPS)
      (specHom : pkg.bSlopePosInt (fun _ => 0) →ₐ[pkg.rings.KTpt] UBPS),
      (∀ n : DimVec Q, Defn43IntegralSlopeSubalgebra Q (fun _ => 0) n (degSupport n)) ∧
      (∀ n : DimVec Q, ∃ r : ℕ, Nonempty (Module.Basis (Fin r) pkg.rings.KTpt (pieceB0 n))) ∧
      Function.Surjective specHom ∧
      RingHom.ker specHom.toRingHom =
        Ideal.map (algebraMap pkg.rings.KTpt (pkg.bSlopePosInt (fun _ => 0))) augIdeal ∧
      ∀ n : DimVec Q, Submodule.map specHom.toLinearMap (pieceB0 n) = pieceBPS n
```

### `thm:1_1` — Theorem 1.1 (L440-L458) (`theorem`, tier=`main`)

- **Paper Statement:** Summary Main Theorem 1: Localised triangular decomposition U_q^{MO}(g_hat_Q) ~= U_q^{MO, +} (x) U_q^{MO, 0} (x) U_q^{MO, -}, unnormalised integral embeddings into A_Q^{+, Z} and (A_Q^{+, nilp, Z})^{op}, Cartan isomorphism U_q^{MO, 0}(g_hat_Q) ~= A_Q^{0, ext}, and normalised integral isomorphisms A_Q^{+, Z, nor} ~= U_q^{MO, +, Z, nor}(g_hat_Q) and (A_Q^{+, nilp, Z, nor})^{op} ~= U_q^{MO, -, Z, nor}(g_hat_Q) intertwining actions on K_{T_w}(M_Q(w))^{nor} and K_{T_w}(L_Q(w))^{nor}.
- **Standing Assumptions:** Q = (I, E) is a finite quiver permitting multiple parallel edges and self-loops, Every integral Hall algebra object denotes the N^I-graded Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-module modulo its K_T(pt)-torsion submodule; F = Q(q^{1/2}, t_e)_{e in E}; M^{nor} inverts (1 - q^{k/2}) for k in Z \ {0}
- **Lean Source (`Paper/Statements/Sec1.lean`):**

```lean
/-- [Paper Theorem 1.1 (`L440–L458`; see Theorems 7.1, 7.2, and 7.8)]
    Standing assumptions (§1–§2): `Q = (I, E)` finite multi-quiver; `KTpt = ℤ[q^{±1/2}, t_e^{±1}]_{e ∈ E}`;
    `KTptNor = KTpt[(1 - q^{k/2})^{-1}]_{k ∈ ℤ \ {0}}`; `𝔽 = ℚ(q^{1/2}, t_e)_{e ∈ E}`.
    Dependencies: `Theorem 7.1`, `Theorem 7.2`, `Theorem 7.8`.
    Claim: `U_q^{MO, ℤ}(ĝ_Q)` admits a localised triangular decomposition
    `U_q^{MO}(ĝ_Q) = U_q^{MO, +} ⊔ U_q^{MO, 0} ⊔ U_q^{MO, -} = 𝒜_Q^{ext}`, injective `KTpt`-algebra
    homomorphisms `U_q^{MO, +, ℤ}(ĝ_Q) ↪ 𝒜_Q^{+, ℤ}` and `U_q^{MO, -, ℤ}(ĝ_Q) ↪ (𝒜_Q^{+, nilp, ℤ})^{op}`,
    a localised Cartan isomorphism `U_q^{MO, 0}(ĝ_Q) ≅ 𝒜_Q^{0, ext}`, and normalised integral
    isomorphisms `𝒜_Q^{+, ℤ, nor} ≅ U_q^{MO, +, ℤ, nor}(ĝ_Q)` and
    `(𝒜_Q^{+, nilp, ℤ, nor})^{op} ≅ U_q^{MO, -, ℤ, nor}(ĝ_Q)` intertwining the representation actions
    on `EndAlg` (and via `pkg.sectorTranspose` on `NilpEndAlg`). -/
def Thm_1_1_Spec : Prop :=
  Thm_7_1_Spec
```

### `thm:1_3` — Theorem 1.3 (L479-L488) (`theorem`, tier=`main`)

- **Paper Statement:** Summary Main Theorem 2: For any generic slope m in R^I, there is a Hopf Q(q^{1/2}, t_e)_{e in E}-algebra isomorphism (U_q^{MO}(g_hat_Q), Delta_m^{MO}, S_m^{MO}, epsilon, eta) ~= (A_Q^{ext}, Delta_{(m)}, S_m, epsilon, eta) intertwining the action on K(w), restricting on any generic single wall w to the normalised quasi-triangular Hopf isomorphism.
- **Standing Assumptions:** Q = (I, E) is a finite quiver permitting multiple parallel edges and self-loops, Every integral Hall algebra object denotes the N^I-graded Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-module modulo its K_T(pt)-torsion submodule; F = Q(q^{1/2}, t_e)_{e in E}; M^{nor} inverts (1 - q^{k/2}) for k in Z \ {0}
- **Lean Source (`Paper/Statements/Sec1.lean`):**

```lean
/-- [Paper Theorem 1.3 (`L479–L488`; see Theorems 7.11 and 7.13 and Proposition 7.14)]
    Standing assumptions (§1): generic slope `m ∈ ℝ^I`.
    Dependencies: `Theorem 7.11`, `Theorem 7.13`, `Proposition 7.14`.
    Claim: For any generic slope `m ∈ ℝ^I`, there is an `𝔽`-Hopf algebra isomorphism
    `(U_q^{MO}(ĝ_Q), Δ_m^{MO}, S_m^{MO}, ϵ, η) ≅ (𝒜_Q^{ext}, Δ_{(m)}, S_m, ϵ, η)` intertwining the
    action on `K(w)`, and when `m` lies generically on a single wall `w`, restricting to the wall
    subalgebra on both sides yields the quasi-triangular localised and normalised integral Hopf
    isomorphisms of `Theorem 7.11` and `Proposition 7.14`. -/
def Thm_1_3_Spec : Prop :=
  Thm_7_13_Spec ∧ Thm_7_11_Spec ∧ Prop_7_14_Spec
```

### `thm:4_14` — Theorem 4.14 (primitivity:Theorem, L2319-L2321) (`theorem`, tier=`main`)

- **Paper Statement:** Every slope subalgebra B_m is generated by its primitive elements with respect to the slope coproduct Delta_m together with the Cartan zero modes h_n^{+/-1}.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `thm:6_3` — Theorem 6.3 (Hopf-embedding, L4308-L4313) (`theorem`, tier=`main`)

- **Paper Statement:** For a slope m in R^I lying generically on a single wall w, there is a Hopf Q(q^{1/2}, t_e)_{e in E}-algebra embedding (B_m, Delta_m, S_m, epsilon, eta) -> (U_q^{MO}(g_w), Delta_m^{MO}, S_m^{MO}, epsilon, eta).
- **Standing Assumptions:** Framing torus action w = w_1 + a w_2 for positive half (w = a' w_1 + w_2 for negative half); wall slopes m in R^I lie generically on a single wall w
- **Lean Source (`Paper/Statements/Sec6.lean`):**

```lean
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
```

### `thm:7_1` — Theorem 7.1 (Main-theorem-on-integral-form:theorem, L4670-L4691) (`theorem`, tier=`main`)

- **Paper Statement:** U_q^{MO, Z}(g_hat_Q) admits a localised triangular decomposition U_q^{MO}(g_hat_Q) ~= U_q^{MO, +}(g_hat_Q) (x) U_q^{MO, 0}(g_hat_Q) (x) U_q^{MO, -}(g_hat_Q) with injective Z[q^{+/-1/2}, t_e^{+/-1}]-algebra maps U_q^{MO, +, Z}(g_hat_Q) -> A_Q^{+, Z} and U_q^{MO, -, Z}(g_hat_Q) -> (A_Q^{+, nilp, Z})^{op}, localised Cartan isomorphism U_q^{MO, 0}(g_hat_Q) ~= A_Q^{0, ext}, and normalised integral isomorphisms A_Q^{+, Z, nor} ~= U_q^{MO, +, Z, nor}(g_hat_Q) and (A_Q^{+, nilp, Z, nor})^{op} ~= U_q^{MO, -, Z, nor}(g_hat_Q) intertwining actions on K_{T_w}(M_Q(w))^{nor}.
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `thm:7_11` — Theorem 7.11 (isomorphism-of-slope-wall-quasi-triangular:label, L5605-L5611) (`theorem`, tier=`main`)

- **Paper Statement:** For a slope m in R^I lying generically on a single wall w, there is a quasi-triangular Q(q^{1/2}, t_e)_{e in E}-Hopf algebra isomorphism (B_m, R_m^+, Delta_m, S_m, epsilon, eta) ~= (U_q^{MO}(g_w), R_w^- q^{-Omega}, Delta_m^{MO}, S_m^{MO}, epsilon, eta) intertwining the actions over K(w).
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `thm:7_13` — Theorem 7.13 (main-theorem-just-localised-algebra, L5686-L5692) (`theorem`, tier=`main`)

- **Paper Statement:** For any generic slope m in R^I, there exists an isomorphism of Hopf Q(q^{1/2}, t_e)_{e in E}-algebras (U_q^{MO}(g_hat_Q), Delta_m^{MO}, S_m^{MO}, epsilon, eta) ~= (A_Q^{ext}, Delta_{(m)}, S_m, epsilon, eta) intertwining the actions over K(w), where Delta_{(m)} is the infinite-product conjugated coproduct.
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `thm:7_2` — Theorem 7.2 (isomorphism-of-integral-positive-half:theorem, L4695-L4701) (`theorem`, tier=`main`)

- **Paper Statement:** There exists an isomorphism of Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-algebras U_q^{MO, +, Z, nor}(g_hat_Q) ~= A_Q^{+, Z, nor} intertwining the actions over K_{T_w}(M_Q(w))^{nor}, induced by an unnormalised injective homomorphism U_q^{MO, +, Z}(g_hat_Q) -> A_Q^{+, Z}.
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `thm:7_8` — Theorem 7.8 (Isomorphism-main-theorem-on-negative-half:label, L5105-L5111) (`theorem`, tier=`main`)

- **Paper Statement:** There is an isomorphism of Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-algebras (A_Q^{+, nilp, Z, nor})^{op} ~= U_q^{MO, -, Z, nor}(g_hat_Q) intertwining the action over oplus_{v in N^I} K_{T_w}(M_Q(v, w))^{nor}, together with an unnormalised injective homomorphism U_q^{MO, -, Z}(g_hat_Q) -> (A_Q^{+, nilp, Z})^{op}.
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `prop:1_2` — Proposition 1.2 (L468-L475) (`proposition`, tier=`main`)

- **Paper Statement:** Summary Wall Proposition: For a slope m in R^I lying generically on a single wall w, there is an isomorphism of normalised quasi-triangular Hopf algebras (B_m^{Z, nor}, R_m^+, Delta_m, S_m, epsilon, eta) ~= (U_q^{MO, Z, nor}(g_w), R_w^- q^{-Omega}, Delta_m^{MO}, S_m^{MO}, epsilon, eta) intertwining the action on K_{T_w}(M_Q(w))^{nor}.
- **Standing Assumptions:** Q = (I, E) is a finite quiver permitting multiple parallel edges and self-loops, Every integral Hall algebra object denotes the N^I-graded Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-module modulo its K_T(pt)-torsion submodule; F = Q(q^{1/2}, t_e)_{e in E}; M^{nor} inverts (1 - q^{k/2}) for k in Z \ {0}
- **Lean Source (`Paper/Statements/Sec1.lean`):**

```lean
/-- [Paper Proposition 1.2 (`L468–L475`; see Propositions 7.9 and 7.14 and Theorem 7.11)]
    Standing assumptions (§1): slope `m ∈ ℝ^I` lying generically on a single wall `w`.
    Dependencies: `Proposition 7.9`, `Theorem 7.11`, `Proposition 7.14`.
    Claim: On any generic single wall `w` at slope `m ∈ ℝ^I`, there is a normalised quasi-triangular
    Hopf algebra isomorphism `(ℬ_m^{ℤ, nor}, R_m^+, Δ_m, S_m, ϵ, η) ≅ (U_q^{MO, ℤ, nor}(g_w), R_w^- q^{-Ω}, Δ_m^{MO}, S_m^{MO}, ϵ, η)`
    intertwining the action over `K_{T_w}(ℳ_Q(w))^{nor}` (refining `Proposition 7.9` and `Theorem 7.11`). -/
def Prop_1_2_Spec : Prop :=
  Prop_7_9_Spec ∧ Thm_7_11_Spec ∧ Prop_7_14_Spec
```

### `prop:7_14` — Proposition 7.14 (isomorphism-of-integral-wall-subalgebra:proposition, L5732-L5739) (`proposition`, tier=`main`)

- **Paper Statement:** For a slope m lying generically on a single wall w, there is an isomorphism of quasi-triangular normalised integral Hopf algebras (B_m^{Z, nor}, R_m^+, Delta_m, S_m, epsilon, eta) ~= (U_q^{MO, Z, nor}(g_w), R_w^- q^{-Omega}, Delta_m^{MO}, S_m^{MO}, epsilon, eta) over Z[q^{+/-1/2}, t_e^{+/-1}, (1 - q^{k/2})^{-1}]_{e in E, k != 0} intertwining the actions on K_{T_w}(M_Q(w))^{nor}.
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `lem:5_8` — Lemma 5.8 (second-evaluation-injective-lemma:lemma, L3180-L3186) (`lemma`, tier=`main`)

- **Paper Statement:** For each fixed horizontal degree v in N^I, there exists a framing dimension vector w_*(v) in N^I such that for every w >= w_*(v) the vacuum evaluation map U_q^{MO, +, Z}(g_w)_v (x)_{K_T(pt)} K_{T_w}(pt) -> K_{T_w}(M_Q(v, w)), E |-> E v_{empty, w}, is an injective map of K_{T_w}(pt)-modules.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `thm:3_1` — Theorem 3.1 (Kunneth-isomorphism-for-KHA:label, L794-L796) (`theorem`, tier=`core`)

- **Paper Statement:** The Kunneth map TS : K_T(Y_{n_1}) (x)_{K_T(pt)} K_T(Y_{n_2}) -> K_T(Y_{n_1} x Y_{n_2}) is an isomorphism of K_T(pt)-modules.
- **Standing Assumptions:** Q = (I, E) finite quiver permitting multiple parallel edges and self-loops; base ring K_T(pt) = Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E} and base field F = Q(q^{1/2}, t_e)_{e in E}, Integral Hall algebras and tensor products over K_T(pt) are taken modulo K_T(pt)-torsion; GIT stability parameter fixed to theta = (1, ..., 1)
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `thm:3_2` — Theorem 3.2 (freeness-of-nilpotent-KHA-and-isomorphism-after-localisation:theorem, L905-L907) (`theorem`, tier=`core`)

- **Paper Statement:** After localising to F := Q(q^{1/2}, t_e)_{e in E}, the pushforward morphism i_* induces an isomorphism between (A_Q^{+, nilp, Z})_{loc} and (A_Q^{+, Z})_{loc}.
- **Standing Assumptions:** Q = (I, E) finite quiver permitting multiple parallel edges and self-loops; base ring K_T(pt) = Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E} and base field F = Q(q^{1/2}, t_e)_{e in E}, Integral Hall algebras and tensor products over K_T(pt) are taken modulo K_T(pt)-torsion; GIT stability parameter fixed to theta = (1, ..., 1)
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `thm:3_4` — Theorem 3.4 (perfect-pairing:label, L1120-L1126) (`theorem`, tier=`core`)

- **Paper Statement:** For any subtorus T' subset T containing a cocharacter acting with strictly positive weights on all arrows of Q_bar (in particular T' = T), K_{T' x G_w}(M_Q(v, w)) and K_{T' x G_w}(L_Q(v, w)) are free K_{T' x G_w}(pt)-modules of equal finite rank equipped with a perfect pairing p_*(F (x)^L i_* G).
- **Standing Assumptions:** Q = (I, E) finite quiver permitting multiple parallel edges and self-loops; base ring K_T(pt) = Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E} and base field F = Q(q^{1/2}, t_e)_{e in E}, Integral Hall algebras and tensor products over K_T(pt) are taken modulo K_T(pt)-torsion; GIT stability parameter fixed to theta = (1, ..., 1)
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `thm:3_6` — Theorem 3.6 (surjectivity-noetherian-lemma-localised:theorem, L1408-L1414) (`theorem`, tier=`core`)

- **Paper Statement:** The positive shuffle/geometric action gives a surjective map A_{Q, v}^+ (x) F_w ->> K_{T_w}(M_Q(v, w))_{loc}, and under the perfect pairing of Theorem 3.4 every covector in Hom_{F_w}(K_{T_w}(M_Q(v, w))_{loc}, F_w) is generated by A_{Q, -v}^-.
- **Standing Assumptions:** Q = (I, E) finite quiver permitting multiple parallel edges and self-loops; base ring K_T(pt) = Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E} and base field F = Q(q^{1/2}, t_e)_{e in E}, Integral Hall algebras and tensor products over K_T(pt) are taken modulo K_T(pt)-torsion; GIT stability parameter fixed to theta = (1, ..., 1)
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `thm:3_7` — Theorem 3.7 (injectivity-of-localised-double-KHA:theorem, L1416-L1421) (`theorem`, tier=`core`)

- **Paper Statement:** There is an injective map of K_T(pt)_{loc} = Q(q^{1/2}, t_e)_{e in E}-algebras A_Q^{ext} -> prod_w End(K(w)).
- **Standing Assumptions:** Q = (I, E) finite quiver permitting multiple parallel edges and self-loops; base ring K_T(pt) = Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E} and base field F = Q(q^{1/2}, t_e)_{e in E}, Integral Hall algebras and tensor products over K_T(pt) are taken modulo K_T(pt)-torsion; GIT stability parameter fixed to theta = (1, ..., 1)
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `thm:4_13` — Theorem 4.13 (Main-theorem-on-slope-factorisation:Theorem, L2221-L2235) (`theorem`, tier=`core`)

- **Paper Statement:** Fixing m in R^I and theta in (R^+)^I, ordered multiplication induces isomorphisms otimes_{r in R}^-> B_{m + r theta}^{+/-} -> A_Q^{+/-} and (otimes_{r in R}^-> B_{m + r theta}^+) (x) A_Q^{0, ext} (x) (otimes_{r in R}^-> B_{m + r theta}^-) -> A_Q^{ext}, preserving the Drinfeld pairing and factorising R = (prod_{r in R}^-> R_{m + r theta}^{+, '}) R_infty^{+, '}.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `thm:4_20` — Theorem 4.20 (general-integral-slope-factorisation:thm, L2452-L2462) (`theorem`, tier=`core`)

- **Paper Statement:** For any catty-corner curve mu : R -> R^I with mu(t_1) = m' and mu(t_2) = m (t_1 < t_2), ordered multiplication (under the torsion-free tensor product convention) induces Z[q^{+/-1/2}, t_e^{+/-1}]-module isomorphisms on bounded intervals [t_1, t_2] onto A_{Q, [m', m]}^{+, (nilp), Z} and globally over R onto A_Q^{+, (nilp), Z}.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `thm:4_6` — Theorem 4.6 (wheel-shuffle-theorem:theorem, L1711-L1716) (`theorem`, tier=`core`)

- **Paper Statement:** After loop-Euler rescaling over F, there is an isomorphism of F-algebras Y : A_Q^+ -> S_Q^+ sending e_{i, d} |-> z_{i1}^d.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `thm:5_10` — Theorem 5.10 (Commutativity-of-infty-coproduct-with-infty-stable-envelopes, L3286-L3294) (`theorem`, tier=`core`)

- **Paper Statement:** For every F in A_Q^{ext}, the infinite-slope stable envelope Stab_infty := Stab_{sigma, infty} intertwines the Drinfeld coproduct: F o Stab_infty = Stab_infty o Delta(F) : K(w_1) (x) K(w_2) -> K(w_1 + w_2).
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `thm:5_12` — Theorem 5.12 (Integral-KHA-coproduct:label, L3352-L3366) (`theorem`, tier=`core`)

- **Paper Statement:** For every F in A_Q^{+, Z}, F o Stab_infty = Stab_infty o Delta_infty(F); moreover Delta_infty(A_Q^{>=, Z}) subset A_Q^{>=, Z} (x)_hat A_Q^{>=, Z} via Theorem 3.1, and every leading constant-mode Cartan term (involving only h_{j, +0}^{+/-1}) has integral coefficients in Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `thm:5_13` — Theorem 5.13 (Integral-nilpotent-KHA-coproduct:label, L3537-L3551) (`theorem`, tier=`core`)

- **Paper Statement:** For every G in A_Q^{-, Z} = (A_Q^{+, nilp, Z})^{op}, G o Stab_infty = Stab_infty o Delta_infty(G); moreover Delta_infty(A_Q^{<=, Z}) subset A_Q^{<=, Z} (x)_hat A_Q^{<=, Z}, and every leading constant-mode Cartan term (involving only h_{j, -0}^{+/-1}) has integral coefficients in Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `thm:5_20` — Theorem 5.20 (transpose-map-anti-isomorphism:label, L3763-L3765) (`theorem`, tier=`core`)

- **Paper Statement:** The sector-finite transpose map (-)^T induces an anti-isomorphism of Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-algebras (-)^T : U_q^{MO, Z}(g_hat_Q) ~= U_q^{MO, nilp, Z}(g_hat_Q).
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `thm:5_24` — Theorem 5.24 (triangular-decomposition:thm, L3865-L3871) (`theorem`, tier=`core`)

- **Paper Statement:** After localising to F = Q(q^{1/2}, t_e)_{e in E}, the three-factor multiplication map mu : U_q^{MO, +}(g_hat_Q) (x)_F U_q^{MO, 0}(g_hat_Q) (x)_F U_q^{MO, -}(g_hat_Q) -> U_q^{MO}(g_hat_Q) is injective.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `thm:7_4` — Theorem 7.4 (categorical-slope-factorisation:Theorem, L4763-L4772) (`theorem`, tier=`core`)

- **Paper Statement:** For theta = (1, ..., 1) and w = n theta (n in N), pullback p^* induces N^I-graded K_T(pt)-module and K_{T_w}(pt)-module isomorphisms between A_{Q, [m + eta theta, m + (n + eta) theta)}^{+, Z} ~= otimes_{mu in [eta, n + eta)}^-> B_{m + mu theta}^{+, Z} and oplus_{v in N^I} K_T(X_{(0, v, w)}^{Q_tilde^f, theta}, f_W) (resp. K_{T_w}).
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `prop:3_3` — Proposition 3.3 (minimal-set-generators-KHA:proposition, L1004-L1006) (`proposition`, tier=`core`)

- **Paper Statement:** The extended localised double KHA A_Q^{ext} is generated by {e_{i, 0}, f_{i, 0}, q^{+/- v_i / 2}, a_{i, +/- 1}}_{i in I} and {q^{+/- w_i / 2}, b_{i, +/- d}}_{i in I, d >= 1}.
- **Standing Assumptions:** Q = (I, E) finite quiver permitting multiple parallel edges and self-loops; base ring K_T(pt) = Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E} and base field F = Q(q^{1/2}, t_e)_{e in E}, Integral Hall algebras and tensor products over K_T(pt) are taken modulo K_T(pt)-torsion; GIT stability parameter fixed to theta = (1, ..., 1)
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `prop:3_8` — Proposition 3.8 (Integral-nilpotent-noetherian-lemam:label, L1465-L1470) (`proposition`, tier=`core`)

- **Paper Statement:** There is a surjective map of K_{T_w}(pt)-modules A_{Q, v}^{+, nilp, Z} (x) K_{T_w}(pt) ->> K_{T_w}(L_Q(v, w)).
- **Standing Assumptions:** Q = (I, E) finite quiver permitting multiple parallel edges and self-loops; base ring K_T(pt) = Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E} and base field F = Q(q^{1/2}, t_e)_{e in E}, Integral Hall algebras and tensor products over K_T(pt) are taken modulo K_T(pt)-torsion; GIT stability parameter fixed to theta = (1, ..., 1)
- **Lean Source (`Paper/Statements/Sec3.lean`):**

```lean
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
```

### `prop:4_12` — Proposition 4.12 (Drinfeld-pairing-to-slope-subalgebra:prop, L2204-L2206) (`proposition`, tier=`core`)

- **Paper Statement:** The restriction of the Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F to B_m^{>=, <=} is a bialgebra pairing with respect to Delta_m whose restriction to the reduced halves B_m^+ x B_m^- -> F is nondegenerate in every horizontal degree.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `prop:4_4` — Proposition 4.4 (quasi-BPS=slope:prop, L1626-L1632) (`proposition`, tier=`core`)

- **Paper Statement:** The integral slope subalgebra piece B_{m, v}^{+, Z} (resp. B_{m, v}^{+, nilp, Z}) coincides with the Grothendieck image of the quasi-BPS subcategory S(v; m + delta(v)) (resp. S_Lambda(v; m + delta(v))) with delta(v)_i = sum_j ((#_{ji} - #_{ij})/2) v_j, and forms a subalgebra of A_Q^{+, Z} (resp. A_Q^{+, nilp, Z}).
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `prop:4_7` — Proposition 4.7 (closed-formula-for-Hopf-pairing:prop, L1851-L1857) (`proposition`, tier=`core`)

- **Paper Statement:** For F in S_{Q, n}^+ and G in S_{Q, -n}^-, the rescaled Drinfeld pairing (F, G)_{res} = (prod_i gamma_i^{-n_i}) <F, G> equals sum_lambda (1 / prod_{i, d} m_{i, d}!) int_{|w_A|=1} Res_lambda^-[F(z) G(z) / Z(z)] prod_A dw_A / (2 pi i w_A) over all colored partition profiles lambda of n.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `prop:5_14` — Proposition 5.14 (Description-of-full-attracting-set:label, L3588-L3617) (`proposition`, tier=`core`)

- **Paper Statement:** For sigma : C^* -> A with w = w_1 + a w_2, Attr_sigma^f subset X^A x X parametrises triples (V', V'', V) equipped with quiver-compatible maps V' -f-> V -g-> V'' satisfying g o f = 0, split framing exact compatibility, and subquotient filtrations on Im(f) and V / Im(f) with isomorphic consecutive kernels.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `prop:5_15` — Proposition 5.15 (Integrality-for-slope-coproduct:Proposition, L3619-L3621) (`proposition`, tier=`core`)

- **Paper Statement:** For any F in A_Q^{+/-, Z} of horizontal degree +/- n, on every sector X = M_Q(v, w) and Y = M_Q(v +/- n, w) the operator Stab_m^{-1} F Stab_m : K_{T_w}(X^A) -> K_{T_w}(Y^A) is induced by an integral correspondence class in K_{T_w}(Y^A x X^A), so its matrix entries are Laurent polynomials in a.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `prop:5_21` — Proposition 5.21 (transpose-map-anti-isomorphism-for-wall-subalgebra:label, L3779-L3781) (`proposition`, tier=`core`)

- **Paper Statement:** The sector-finite transpose map (-)^T restricts on each wall w to an anti-isomorphism of Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-algebras (-)^T : U_q^{MO, Z}(g_w) ~= U_q^{MO, nilp, Z}(g_w) (and on normalised forms).
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `prop:5_22` — Proposition 5.22 (transpose-Hopf-algebra:proposition, L3802-L3804) (`proposition`, tier=`core`)

- **Paper Statement:** For each slope point m in R^I, the transpose map (-)^T : (U_q^{MO}(g_hat_Q))^{op} ~= U_q^{MO, nilp}(g_hat_Q) is an isomorphism of Hopf algebras intertwining Delta_m^{MO} with Delta_m^{MO, L} and (S_m^{MO})^{-1} with S_m^{MO, L}.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `prop:5_23` — Proposition 5.23 (wall-factorization:label, L3812-L3818) (`proposition`, tier=`core`)

- **Paper Statement:** For a generic base slope m in R^I along theta = (1, ..., 1), the ordered wall multiplication map mu : otimes_{t in R}^-> U_q^{MO, +/-, Z}(g_{m + t theta}) -> U_q^{MO, +/-, Z}(g_hat_Q) is injective over Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E} (under the torsion-free tensor product convention) and after localising to Q(q^{1/2}, t_e)_{e in E}.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `prop:5_3` — Proposition 5.3 (wall-set:proposition, L2801-L2807) (`proposition`, tier=`core`)

- **Paper Statement:** On a given quiver variety X = M_Q(v, w), the K-theoretic stable envelope Stab_{C, m} is locally constant on the complement of the finitely many affine hyperplanes w_{alpha, n} = {m in R^I | (m, alpha) + n = 0} for 0 != alpha <= v and n in Z.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `prop:5_6` — Proposition 5.6 (wall-subalgebra-decomposition:label, L3075-L3081) (`proposition`, tier=`core`)

- **Paper Statement:** The wall subalgebra U_q^{MO, Z}(g_w) admits a triangular decomposition after localisation: mu : U_q^{MO, +}(g_w) (x) U_q^{MO, 0}(g_w) (x) U_q^{MO, -}(g_w) ~= U_q^{MO}(g_w) via multiplication.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `prop:6_5` — Proposition 6.5 (injeticivty-from-KHA-to-MO:label, L4631-L4636) (`proposition`, tier=`core`)

- **Paper Statement:** There is an injective homomorphism of Q(q^{1/2}, t_e)_{e in E}-algebras A_Q^{ext} -> U_q^{MO}(g_hat_Q).
- **Standing Assumptions:** Framing torus action w = w_1 + a w_2 for positive half (w = a' w_1 + w_2 for negative half); wall slopes m in R^I lie generically on a single wall w
- **Lean Source (`Paper/Statements/Sec6.lean`):**

```lean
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
```

### `prop:7_10` — Proposition 7.10 (identification-of-wall-R-matrices:label, L5556-L5562) (`proposition`, tier=`core`)

- **Paper Statement:** For a slope m lying generically on a single wall w, the evaluated universal R-matrices coincide: R_w^- q^{-Omega} = R_m^{+, '} q^{-Omega} = R_m^+ (with reduced part R_w^- = R_m^{+, '} in B_m^+ (x)_hat_F B_m^-).
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `prop:7_12` — Proposition 7.12 (integrality-for-R-matrix:label, L5616-L5618) (`proposition`, tier=`core`)

- **Paper Statement:** For arbitrary m in R^I, the evaluation (pi_{w_1} (x) pi_{w_2})(R_m^+) of the universal R-matrix of B_m on K(w_1) (x) K(w_2) preserves the integral K-theory lattice K_{T_{w_1}}(M_Q(w_1)) (x)_{K_T(pt)} K_{T_{w_2}}(M_Q(w_2)).
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `prop:7_5` — Proposition 7.5 (Integral-Hopf-embedding, L4785-L4790) (`proposition`, tier=`core`)

- **Paper Statement:** There is an injective homomorphism of Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-algebras B_m^{+, Z} -> U_q^{MO, +, Z, nor}(g_w) (inducing B_m^{+, Z, nor} -> U_q^{MO, +, Z, nor}(g_w)).
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `prop:7_7` — Proposition 7.7 (injectivity-of-integral-negative-half:label, L5044-L5055) (`proposition`, tier=`core`)

- **Paper Statement:** There is an injective homomorphism of Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-algebras (A_Q^{+, nilp, Z})^{op} -> U_q^{MO, -, Z, nor}(g_hat_Q) intertwining the action on K_{T_w}(M_Q(w))^{nor}, restricting via transpose to a bialgebra embedding (B_{m, w}^{>=, nilp, Z}, (Delta_m)^T) -> (U_q^{MO, nilp, >=, Z, nor}(g_w), Delta_m^{MO, L}).
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `prop:7_9` — Proposition 7.9 (isomorphism-of-localised-wall-subalgebra:proposition, L5542-L5548) (`proposition`, tier=`core`)

- **Paper Statement:** For a slope m lying generically on a single wall w, there is a Q(q^{1/2}, t_e)_{e in E}-Hopf algebra isomorphism (B_m, Delta_m, S_m, epsilon, eta) ~= (U_q^{MO}(g_w), Delta_m^{MO}, S_m^{MO}, epsilon, eta) intertwining the actions over K(w).
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `lem:4_11` — Lemma 4.11 (L2097-L2099) (`lemma`, tier=`core`)

- **Paper Statement:** The image of A_{Q, <= m}^+ in the shuffle algebra V_Q consists precisely of the elements in S_Q^+ ~= A_Q^+ satisfying the shuffle slope <= m bound of Definition 4.10.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `lem:4_15` — Lemma 4.15 (L2365-L2367) (`lemma`, tier=`core`)

- **Paper Statement:** The restriction of the Drinfeld pairing to the decomposable subspaces D_{m, n}^+ (x) D_{m, -n}^- -> F is a perfect pairing for every n in N^I.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `lem:4_17` — Lemma 4.17 (generic-path-slope-factorization:label, L2411-L2417) (`lemma`, tier=`core`)

- **Paper Statement:** For theta in (R^+)^I and m in R^I with {1, m_1, ..., m_{|I|}} linearly independent over Q(theta_1, ..., theta_{|I|}), every slope subalgebra B_{m + t theta}^{+, Z} in the integral slope factorisation otimes_{t in R}^-> B_{m + t theta}^{+, Z} ~= A_Q^{+, Z} is generic.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `lem:4_8` — Lemma 4.8 (L1871-L1881) (`lemma`, tier=`core`)

- **Paper Statement:** For a wheel-shuffle element F and labeled Laurent monomial nu, the tail-symmetrised colored-partition residue contour integrals X_m on T_m = {m, ..., N} satisfy X_{N+1} = X_N = ... = X_1 for generic parameters q, t_e.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `lem:4_9` — Lemma 4.9 (nonzero-pairing-result:lem, L1989-L1994) (`lemma`, tier=`core`)

- **Paper Statement:** For every nonzero homogeneous element F in S_Q^+, the Drinfeld pairing with its sigma-semilinear image J(F) satisfies <F, J(F)> != 0 in F.
- **Standing Assumptions:** Q = (I, E) finite multi-quiver; integral slope submodules and subalgebras are quotiented by K_T(pt)-torsion, Normalized wheel-shuffle isomorphism Y : A_Q^+ -> S_Q^+ over F = Q(q^{1/2}, t_e)_{e in E}; Drinfeld pairing <-, -> : A_Q^{>=} (x) A_Q^{<=} -> F
- **Lean Source (`Paper/Statements/Sec4.lean`):**

```lean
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
```

### `lem:5_1` — Lemma 5.1 (flow-condition:lemma, L2544-L2546) (`lemma`, tier=`core`)

- **Paper Statement:** Given n in N^I, there is a closed attracting flow from (V_tilde', V_tilde'') in M_Q(v' - n, w') x M_Q(v'' + n, w'') to (V', V'') in M_Q(v', w') x M_Q(v'', w'') iff (V_tilde', V') and (V'', V_tilde'') lie in the Hecke correspondences with isomorphic kernel representations in Y_n.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `lem:5_19` — Lemma 5.19 (Isomorphism-of-MO-and-nilpotent-MO-after-localisation:lemma, L3741-L3743) (`lemma`, tier=`core`)

- **Paper Statement:** Sectorwise transposition induces an anti-isomorphism (and, composed with the antipode S_m^{MO}, an isomorphism) of Q(q^{1/2}, t_e)_{e in E}-algebras between U_q^{MO, nilp}(g_hat_Q) and U_q^{MO}(g_hat_Q).
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `lem:5_7` — Lemma 5.7 (first-evaluation-injective-lemma:lemma, L3139-L3141) (`lemma`, tier=`core`)

- **Paper Statement:** The N^I-graded pieces of the positive and negative halves of the integral wall subalgebra U_q^{MO, +/-, Z}(g_w)_{+/- v} are finitely generated Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-modules.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `lem:6_1` — Lemma 6.1 (positive-half-infinite-degree-bounding:lemma, L4131-L4141) (`lemma`, tier=`core`)

- **Paper Statement:** For F in B_{m, n}^+, the rational matrix coefficients of Delta_infty(F) on F_alpha x F_beta (with shift n - k on the second factor under w = w_1 + a w_2) satisfy max deg_A Delta_infty(F)|_{F_alpha x F_beta} <= m . (n - k) and min deg_A Delta_infty(F)|_{F_alpha x F_beta} >= m . (n - k).
- **Standing Assumptions:** Framing torus action w = w_1 + a w_2 for positive half (w = a' w_1 + w_2 for negative half); wall slopes m in R^I lie generically on a single wall w
- **Lean Source (`Paper/Statements/Sec6.lean`):**

```lean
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
```

### `lem:6_2` — Lemma 6.2 (L4194-L4202) (`lemma`, tier=`core`)

- **Paper Statement:** For G in B_{m, -n}^-, the rational matrix coefficients of Delta_infty(G) on F_beta x F_alpha (with shift k on the first factor under w = a w_1 + w_2) satisfy max deg_A Delta_infty(G)|_{F_beta x F_alpha} <= -m . k and min deg_A Delta_infty(G)|_{F_beta x F_alpha} >= -m . k.
- **Standing Assumptions:** Framing torus action w = w_1 + a w_2 for positive half (w = a' w_1 + w_2 for negative half); wall slopes m in R^I lie generically on a single wall w
- **Lean Source (`Paper/Statements/Sec6.lean`):**

```lean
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
```

### `lem:7_3` — Lemma 7.3 (intermediate-lemma:label, L4720-L4725) (`lemma`, tier=`core`)

- **Paper Statement:** Both U_q^{MO, +/-, Z}(g_hat_Q)_{[m, m')} and A_{Q, [m, m')}^{+/-, Z} are Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-algebras, and there is a Q(q^{1/2}, t_e)_{e in E}-algebra embedding A_{Q, [m, m')}^{+/-} -> U_q^{MO, +/-}(g_hat_Q)_{[m, m')}.
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `lem:7_6` — Lemma 7.6 (second-slope-evaluation:lem, L4835-L4841) (`lemma`, tier=`core`)

- **Paper Statement:** For each horizontal degree v in N^I and w >= w_*(v) as in Lemma 5.8, the vacuum evaluation map ev_w : B_{m, v}^{+, Z} (x)_{K_T(pt)} K_{T_w}(pt) -> K_{T_w}(M_Q(v, w)), E |-> E v_{empty, w}, is an injective map of K_{T_w}(pt)-modules.
- **Standing Assumptions:** Normalised integral form M^{nor} obtained by inverting (1 - q^{k/2}) for all k in Z \ {0}; torsion-free tensor product convention over K_T(pt); single-wall slopes m in R^I lie generically on w
- **Lean Source (`Paper/Statements/Sec7.lean`):**

```lean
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
```

### `lem:5_16` — Lemma 5.16 (transpose-of-stable-envelopes:label, L3675-L3677) (`lemma`, tier=`glue`)

- **Paper Statement:** The nilpotent stable envelope Stab_{C, m}^{L, v} : K_{T_w}(L_Q(v, w)) -> K_{T_w}(L_Q(v, w)^A) is the transpose of Stab_{C, m} under the perfect pairing of Theorem 3.4.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `lem:5_17` — Lemma 5.17 (L3711-L3713) (`lemma`, tier=`glue`)

- **Paper Statement:** The nilpotent geometric R-matrix R_{C_1, C_2}^{m, L} := Stab_{C_1, m}^{L, v} o (Stab_{C_2, m}^{L, v})^{-1} is the transpose of (R_{C_1, C_2}^m)^{-1} under the perfect pairing.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `lem:6_4` — Lemma 6.4 (block-diagonal-lemma:lemma, L4391-L4397) (`lemma`, tier=`glue`)

- **Paper Statement:** Given a generic slope m' in R^I on a finite dimension sector, lim_{a -> infty} a^{-<m', ->} (i^* Stab_infty)^{-1} i^* Stab_{m'} = Id is the block-diagonal identity operator.
- **Standing Assumptions:** Framing torus action w = w_1 + a w_2 for positive half (w = a' w_1 + w_2 for negative half); wall slopes m in R^I lie generically on a single wall w
- **Lean Source (`Paper/Statements/Sec6.lean`):**

```lean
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
```

### `cor:5_11` — Corollary 5.11 (rationality-of-drinfeld-coproduct:corollary, L3344-L3346) (`corollary`, tier=`glue`)

- **Paper Statement:** On every dimension sector K(v_1, w_1) (x) K(v_2, w_2), the action of Delta(F) (F in A_Q^{ext}) is given by the expansion of the rational operator Stab_infty^{-1} o F o Stab_infty in tautological classes.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```

### `cor:5_9` — Corollary 5.9 (torsion-freeness-of-wall-subalgebra:label, L3274-L3276) (`corollary`, tier=`glue`)

- **Paper Statement:** The positive integral wall subalgebra U_q^{MO, +, Z}(g_w) is an N^I-graded torsion-free Z[q^{+/-1/2}, t_e^{+/-1}]_{e in E}-module.
- **Standing Assumptions:** Nakajima quiver varieties M_Q(v, w) and nilpotent subvarieties L_Q(v, w) at stability theta = (1, ..., 1) with fixed polarisation T^{1/2} M_Q(v, w), Framing subtorus A subset ker(q) subset T_w; wall stable envelopes evaluated at perturbed slope m - epsilon * theta (0 < epsilon << 1)
- **Lean Source (`Paper/Statements/Sec5.lean`):**

```lean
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
```
