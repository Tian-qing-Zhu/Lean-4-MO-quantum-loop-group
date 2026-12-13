# Maulik-Okounkov Quantum Loop Groups and the Drinfeld Double of Preprojective K-Theoretic Hall Algebras — Lean 4 Formalization

[![Verify Formalization](https://github.com/Tian-qing-Zhu/Lean-4-MO-quantum-loop-group/actions/workflows/verify.yml/badge.svg)](https://github.com/Tian-qing-Zhu/Lean-4-MO-quantum-loop-group/actions/workflows/verify.yml)
![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)
![Mathlib4](https://img.shields.io/badge/Mathlib4-v4.36.0-blueviolet)
![Proved Obligations](https://img.shields.io/badge/Proved_Obligations-61%2F61-brightgreen)
![DAG Nodes](https://img.shields.io/badge/DAG_Nodes-81-brightgreen)
![Custom Axioms](https://img.shields.io/badge/Custom_Axioms-0-brightgreen)

Complete, machine-checked **Lean 4 (`v4.36.0`) + Mathlib4** formalization of the 132-page manuscript:

> **Tianqing Zhu**, *"Maulik-Okounkov quantum loop groups and the Drinfeld double of preprojective K-theoretic Hall algebras"* (`manuscript/MO-paper-revised-2.tex`, 5,969 LaTeX lines, 132 pages).

This repository formalizes all **75 active numbered mathematical items** in the manuscript (`13` definitions, `1` open conjecture, and `61` proved theorems, propositions, lemmas, and corollaries across Sections 1 and 3–7), together with **6 explicit external-literature hypothesis bundles**, organized into an **81-node, 18-layer Directed Acyclic Graph (DAG)** with **zero `sorry`s** and **zero custom `axiom`s**.

---

## Part I. Mathematical Overview & Main Results of the Paper

### 1.1 Background: Preprojective K-Theoretic Hall Algebras and K-Theoretic Maulik-Okounkov Quantum Loop Groups

Let $`Q = (I, E)`$ be an arbitrary finite quiver with vertex set $`I`$ and arrow set $`E`$, **allowing both self-loops and multiple parallel arrows**. Let $`T = \mathbb{C}_{q^{1/2}}^{\times} \times \prod_{e \in E} \mathbb{C}_{t_e}^{\times}`$ be the equivariant torus acting on the doubled framed quiver representation spaces (`§3.1`), with base equivariant K-theory ring, quantum-integer normalisation, and fraction field:

```math
K_T(\mathrm{pt}) = \mathbb{Z}\left[q^{\pm 1/2}, t_e^{\pm 1}\right]_{e \in E}, \qquad K_T(\mathrm{pt})^{\mathrm{nor}} = K_T(\mathrm{pt})\left[(1 - q^{k/2})^{-1}\right]_{k \in \mathbb{Z} \setminus \{0\}}, \qquad \mathbb{F} = \mathrm{Frac}\, K_T(\mathrm{pt}).
```

Two fundamental quantum algebras act on the equivariant K-theory $`\bigoplus_{\mathbf{v} \in \mathbb{N}^I} K_{T_{\mathbf{w}}}(\mathcal{M}(\mathbf{v}, \mathbf{w}))`$ of Nakajima quiver varieties:

1. **The Extended Drinfeld Double Preprojective K-Theoretic Hall Algebra $`\mathcal{A}_Q^{\mathrm{ext}}`$:**
   Built from the integral preprojective K-theoretic Hall algebra $`\mathcal{A}_Q^{+, \mathbb{Z}} = \bigoplus_{\mathbf{v}} K_T(\mathcal{Y}_{\mathbf{v}}^{\overline{Q}})`$, the opposite nilpotent preprojective KHA $`\mathcal{A}_Q^{-, \mathrm{nilp}, \mathbb{Z}} = (\mathcal{A}_Q^{+, \mathrm{nilp}, \mathbb{Z}})^{\mathrm{op}} = \bigoplus_{\mathbf{v}} K_T(\mathcal{Y}_{\mathbf{v}}^{\overline{Q}, \mathrm{nilp}})`$, and the extended Cartan polynomial/Laurent algebra $`\mathcal{A}_Q^{0, \mathrm{ext}, \mathbb{Z}}`$. Over $`\mathbb{F}`$, both $`(\mathcal{A}_Q^{+, \mathbb{Z}})_{\mathrm{loc}}`$ and $`(\mathcal{A}_Q^{+, \mathrm{nilp}, \mathbb{Z}})_{\mathrm{loc}}`$ coincide with $`\mathcal{A}_Q^+`$ (`Theorem 3.2`) and embed into Neguț's rational wheel-shuffle algebra $`\mathcal{S}_Q^+`$ (`Definition 4.5`, `Theorem 4.6`). Along any slope ray $`\mathbf{m} + t\boldsymbol{\theta}`$ ($`\boldsymbol{\theta} = (1, \dots, 1)`$), Pădurariu–Toda quasi-BPS magic windows (`Definition 4.1`, `Proposition 4.4`) cut out integral slope subalgebras $`\mathcal{B}_{\mathbf{m}}^{+, \mathbb{Z}} \subset \mathcal{A}_Q^{+, \mathbb{Z}}`$ and $`\mathcal{B}_{\mathbf{m}}^{-, \mathbb{Z}} \subset \mathcal{A}_Q^{-, \mathrm{nilp}, \mathbb{Z}}`$ (`Definition 4.3`) yielding ordered slope factorisations (`Theorem 4.13`, `Theorem 4.20`).
2. **The K-Theoretic Maulik-Okounkov Quantum Loop Group $`U_q^{\mathrm{MO}}(\widehat{\mathfrak{g}}_Q)`$:**
   Constructed from Okounkov–Smirnov K-theoretic stable envelopes $`\mathrm{Stab}_{\mathcal{C}, T^{1/2}, \mathbf{m}}`$ (`§5.1–5.2`), wall R-matrices $`R_{\mathbf{w}}^{\pm} = (\mathrm{Stab}_{-\mathcal{C}, \mathbf{m}'})^{-1} \circ \mathrm{Stab}_{-\mathcal{C}, \mathbf{m}}`$ (`Definition 5.2`), wall subalgebras $`U_q^{\mathrm{MO}, \mathbb{Z}}(\mathfrak{g}_w)`$ (`Definition 5.4`), and global FRT matrix coefficients $`U_q^{\mathrm{MO}, \mathbb{Z}}(\widehat{\mathfrak{g}}_Q)`$ (`Definition 5.5`), together with their nilpotent counterparts $`U_q^{\mathrm{MO}, \mathrm{nilp}, \mathbb{Z}}(\widehat{\mathfrak{g}}_Q)`$ on quiver varieties supported on the nilpotent Lagrangian $`L(\mathbf{v}, \mathbf{w})`$ (`Definition 5.18`).

---

### 1.2 Main Theorems and Open Conjecture

#### 1. Global Localised Isomorphism and Normalised Integral Form Identification (`Theorem 1.1` / `Theorems 7.1, 7.2, 7.8`)

Across all Nakajima quiver representations $`K_{T_{\mathbf{w}}}(\mathcal{M}(\mathbf{v}, \mathbf{w}))`$, there are canonical injective $`K_T(\mathrm{pt})`$-algebra homomorphisms on the unnormalised integral halves:

```math
U_q^{\mathrm{MO}, +, \mathbb{Z}}(\widehat{\mathfrak{g}}_Q) \hookrightarrow \mathcal{A}_Q^{+, \mathbb{Z}}, \qquad U_q^{\mathrm{MO}, -, \mathbb{Z}}(\widehat{\mathfrak{g}}_Q) \hookrightarrow \mathcal{A}_Q^{-, \mathrm{nilp}, \mathbb{Z}}, \qquad U_q^{\mathrm{MO}, 0, \mathbb{Z}}(\widehat{\mathfrak{g}}_Q) \xrightarrow{\ \sim\ } \mathcal{A}_Q^{0, \mathrm{ext}, \mathbb{Z}}.
```

After adjoining the quantum-integer denominators $`(1 - q^{k/2})^{-1}`$ ($`k \neq 0`$) over $`K_T(\mathrm{pt})^{\mathrm{nor}}`$, both half-embeddings become **exact isomorphisms of $`K_T(\mathrm{pt})^{\mathrm{nor}}`$-algebras**:

```math
\mathcal{A}_Q^{+, \mathrm{nor}} \xrightarrow{\ \sim\ } U_q^{\mathrm{MO}, +, \mathrm{nor}}(\widehat{\mathfrak{g}}_Q), \qquad \mathcal{A}_Q^{-, \mathrm{nilp}, \mathrm{nor}} \xrightarrow{\ \sim\ } U_q^{\mathrm{MO}, -, \mathrm{nor}}(\widehat{\mathfrak{g}}_Q),
```

and after localisation to $`\mathbb{F}`$, they assemble via triangular decomposition (`Theorem 5.24`) into a global $`\mathbb{F}`$-algebra isomorphism intertwining the geometric action on every quiver variety:

```math
U_q^{\mathrm{MO}}(\widehat{\mathfrak{g}}_Q) \xrightarrow{\ \sim\ } \mathcal{A}_Q^{\mathrm{ext}}.
```

#### 2. Localised and Normalised Integral Wall Quasi-Triangular Hopf Isomorphisms (`Proposition 1.2` / `Propositions 7.9, 7.14` & `Theorem 7.11`)

For every slope $`\mathbf{m} \in \mathbb{R}^I`$ corresponding to a wall $`w`$, the global identification restricts to an isomorphism of **quasi-triangular Hopf algebras** over $`\mathbb{F}`$ between the Drinfeld double slope subalgebra $`\mathcal{B}_{\mathbf{m}}`$ and the localised MO wall subalgebra $`U_q^{\mathrm{MO}}(\mathfrak{g}_w)`$, matching the positive slope universal R-matrix $`R_{\mathbf{m}}^+`$ (the canonical element of the slope Drinfeld pairing) with the negative geometric wall R-matrix twisted by the Cartan diagonal factor:

```math
\mathcal{B}_{\mathbf{m}} \xrightarrow{\ \sim\ } U_q^{\mathrm{MO}}(\mathfrak{g}_w), \qquad R_{\mathbf{m}}^+ = R_w^- q^{-\Omega}.
```

Integrally over $`K_T(\mathrm{pt})^{\mathrm{nor}}`$, the normalised Drinfeld double slope subalgebra $`\mathcal{B}_{\mathbf{m}}^{\mathrm{full}, \mathrm{nor}}`$ is isomorphic to $`U_q^{\mathrm{MO}, \mathrm{nor}}(\mathfrak{g}_w)`$ (`Proposition 7.14`), and for every nonzero horizontal degree $`\mathbf{n} \neq \mathbf{0}`$, scaling out $`1 - q^{-|\mathbf{n}|}`$ places the reduced wall R-matrix piece $`(R_w^-)_{\mathbf{n}}^{\mathrm{red}}`$ inside $`U_q^{\mathrm{MO}, +, \mathrm{nor}}(\mathfrak{g}_w)_{\mathbf{n}} \otimes U_q^{\mathrm{MO}, -, \mathrm{nor}}(\mathfrak{g}_w)_{-\mathbf{n}}`$.

#### 3. Global Infinite-Product Coproduct Compatibility (`Theorem 1.3` / `Theorem 7.13`)

Under the global localised isomorphism $`U_q^{\mathrm{MO}}(\widehat{\mathfrak{g}}_Q) \cong \mathcal{A}_Q^{\mathrm{ext}}`$, for every slope $`\mathbf{m} \in \mathbb{R}^I`$, the geometric MO slope-`$m`$ coproduct $`\Delta_{\mathbf{m}}^{\mathrm{MO}}`$ coincides with the infinite-product slope-`$m`$ coproduct $`\Delta_{(\mathbf{m})}`$ constructed by conjugating the Drinfeld Formal-Series coproduct $`\Delta_{\infty}`$ by ordered products of slope R-matrices along $`\mathbf{m} + t\boldsymbol{\theta}`$:

```math
\Delta_{\mathbf{m}}^{\mathrm{MO}} = \left(\prod_{t < 0}^{\longleftarrow} R_{\mathbf{m} + t\boldsymbol{\theta}}^+\right) \Delta_{\infty}(\cdot) \left(\prod_{t < 0}^{\longleftarrow} R_{\mathbf{m} + t\boldsymbol{\theta}}^+\right)^{-1} = \Delta_{(\mathbf{m})}.
```

#### 4. Classical-Limit BPS Lie Algebra Conjecture (`Conjecture 1.4`, Open)

Recorded faithfully as `"kind": "conjecture"` (`Paper.Statements.Sec1.Conj_1_4_Spec`): specializing $`\mathcal{B}_{\mathbf{0}}^{+, \mathbb{Z}}`$ modulo an augmentation ideal $`I \subset K_T(\mathrm{pt})`$ containing $`q^{1/2} - 1`$ and $`t_e - 1`$ recovers the universal enveloping algebra $`U(\mathfrak{g}_Q^{\mathrm{BPS}})`$ of Davison–Meinhardt's preprojective BPS Lie algebra.

---

### 1.3 Proof Strategy Across Sections 3–7

- **Section 3 — Preprojective KHAs, Action & Transpose Duality (`Definition 3.5`, `3.1`–`3.8`):** Combines the integral Künneth isomorphism (`Theorem 3.1`), nilpotent-to-full localisation equivalence via Thomason's theorem (`Theorem 3.2`), minimal mode-shifted generator triangular generation (`Proposition 3.3`), the nondegenerate bilinear pairing $`K_{T_{\mathbf{w}}}(\mathcal{M}(\mathbf{v}, \mathbf{w})) \times K_{T_{\mathbf{w}}}(L(\mathbf{v}, \mathbf{w})) \to K_{T_{\mathbf{w}}}(\mathrm{pt})`$ (`Theorem 3.4`), critical-locus Hall actions on $`\mathcal{M}(\mathbf{v}, \mathbf{w})`$ and $`L(\mathbf{v}, \mathbf{w})`$ (`Theorem 3.6`, `Proposition 3.8`), and Neguț's extended Drinfeld double Hopf structure (`Theorem 3.7`).
- **Section 4 — Quasi-BPS Magic Windows, Wheel-Shuffle Pairing & Primitivity (`Definitions 4.1–4.3, 4.5, 4.10, 4.16, 4.18–4.19`, `4.4`–`4.20`):** Identifies Pădurariu–Toda magic windows with orientation-shifted slope bounds $`\boldsymbol{\delta}(\mathbf{v})_i = \sum_j \frac{\#_{ji} - \#_{ij}}{2} v_j`$ (`Proposition 4.4`), embeds $`\mathcal{A}_Q^+ \hookrightarrow \mathcal{S}_Q^+`$ (`Theorem 4.6`), evaluates the closed colored-partition Hopf pairing via wheel cancellation and contour sweeping (`Proposition 4.7`, `Lemma 4.8`), proves strict real positivity of self-pairings $`\langle F, J(F)\rangle \neq 0`$ for $`q \in (0, 1)`$ (`Lemma 4.9`), establishes slope pairing nondegeneracy and primitive generation $`\mathcal{B}_{\mathbf{m}}^{\pm} = \text{Prim} \oplus D_{\mathbf{m}}^{\pm}`$ (`Proposition 4.12`, `Lemmas 4.11, 4.15`, `Theorems 4.13, 4.14`), and proves single-direction collinearity along generic paths and catty-corner interval saturation (`Lemma 4.17`, `Theorem 4.20`).
- **Section 5 — Stable Envelopes, Integral Coproducts & Nilpotent Transpose (`Definitions 5.2, 5.4, 5.5, 5.18`, `5.1`–`5.24`):** Establishes the closed-flow kernel quotient criterion (`Lemma 5.1`), wall locally finite convexity (`Proposition 5.3`), wall triangular isolation (`Proposition 5.6`), torsion-freeness and two-stage evaluation injectivity after scaling out $`1 - q^{-|\mathbf{n}|}`$ (`Lemmas 5.7, 5.8`, `Corollary 5.9`), intertwining of $`\mathrm{Stab}_{\pm\infty}`$ with $`\Delta_{\infty}`$ and integral coproduct closure (`Theorem 5.10`, `Corollary 5.11`, `Theorems 5.12, 5.13`), slope coproduct integrality (`Propositions 5.14, 5.15`), transpose anti-isomorphism between $`U_q^{\mathrm{MO}, \mathbb{Z}}`$ and $`U_q^{\mathrm{MO}, \mathrm{nilp}, \mathbb{Z}}`$ (`Lemmas 5.16, 5.17, 5.19`, `Theorem 5.20`, `Propositions 5.21, 5.22`), and global wall factorisation and triangular decomposition (`Proposition 5.23`, `Theorem 5.24`).
- **Section 6 — Localised Hopf Embedding (`6.1`–`6.5`):** Cancels remainder slope bounds for $`\Delta_{\infty}`$ (`Lemmas 6.1, 6.2`), isolates diagonal degree-0 fixed blocks (`Lemma 6.4`), pinches Laurent polynomial degrees on primitive elements to embed $`\mathcal{B}_{\mathbf{m}} \hookrightarrow U_q^{\mathrm{MO}}(\mathfrak{g}_w)`$ via $`(q^{\mathbf{n}\cdot\mathbf{w}_{\mathrm{aux}}/2} - q^{-\mathbf{n}\cdot\mathbf{w}_{\mathrm{aux}}/2}) e`$ (`Theorem 6.3`), and assembles $`\mathcal{A}_Q^{\mathrm{ext}} \hookrightarrow U_q^{\mathrm{MO}}(\widehat{\mathfrak{g}}_Q)`$ (`Proposition 6.5`).
- **Section 7 — Normalised Integral Form & R-Matrix Identification (`7.1`–`7.14`):** Combines framed categorical slope factorisation (`Lemma 7.3`, `Theorem 7.4`), quantum-integer inversion in $`K_T(\mathrm{pt})^{\mathrm{nor}}`$ and evaluation injectivity (`Proposition 7.5`, `Lemma 7.6`), Crawley-Boevey framed window facet identities at $`\pm\mathbf{1}_S`$ (`Theorem 7.2`), transpose duality and open-chart $`A_i = 1`$ saturation (`Proposition 7.7`, `Theorem 7.8`) to prove `Theorem 7.1`; then matches wall R-matrices by strong induction on horizontal degree (`Propositions 7.9, 7.10`, `Theorem 7.11`), proves broken-line $`K`$-hyperplane R-matrix integrality (`Proposition 7.12`), and concludes `Theorem 7.13` and `Proposition 7.14`.

---

## Part II. Lean 4 Formalization Architecture (v2 Verification Scheme)

To eliminate autoformalization failure modes (silent hypothesis dropping, weakened definitions, vacuous premises, or skipped intermediate lemmas), this repository enforces a deterministic 5-gate verification pipeline:

1. **Statement-First & Frozen-Statement Protocol ([`harness/freeze.lock.json`](harness/freeze.lock.json), [`scripts/pre-commit`](scripts/pre-commit)):**
   All **13 definitions** ([`Paper/Defs.lean`](Paper/Defs.lean)), **6 explicit external literature bundles** ([`Paper/ExternalHypotheses.lean`](Paper/ExternalHypotheses.lean)), **1 open conjecture**, and **61 formal specifications** ([`Paper/Statements/Sec3.lean`](Paper/Statements/Sec3.lean)–[`Sec7.lean`](Paper/Statements/Sec7.lean), [`Sec1.lean`](Paper/Statements/Sec1.lean)) are cryptographically hashed alongside **81 elaborated Lean AST fingerprints** (`freeze_version = 1`) and locked read-only before proving begins.
2. **1-to-1 Bijective Blueprint & DAG ([`blueprint/dag.json`](blueprint/dag.json), [`blueprint/src/content.tex`](blueprint/src/content.tex)):**
   Every active numbered item in [`manuscript/MO-paper-revised-2.tex`](manuscript/MO-paper-revised-2.tex) maps 1-to-1 to a node in an **81-node, 18-layer** acyclic dependency graph synchronized with Lean Blueprint macros (`\lean`, `\leanok`, `\uses`).
3. **Clean-Context Faithfulness & Constructive Non-Vacuity Auditing ([`audit/`](audit), [`Paper/Sanity/NonVacuity.lean`](Paper/Sanity/NonVacuity.lean)):**
   - Audited prior to freeze by an independent clean-context reviewer ([`audit/faithfulness_report.md`](audit/faithfulness_report.md), [`audit/deviations.md`](audit/deviations.md), [`blueprint/signoff_sheet.md`](blueprint/signoff_sheet.md)).
   - [`Paper/Sanity/NonVacuity.lean`](Paper/Sanity/NonVacuity.lean) constructs 6 concrete section witnesses on a 2-vertex multi-loop quiver (`twoVertexMultiLoopQuiver`: 1 self-loop + 2 parallel forward arrows + 1 reverse arrow) over $`\mathbb{F} = \mathbb{Q}`$ with $`q^{1/2} = 2`$, $`t_0 = 3`$, $`t_{1,2,3} = 5`$, nonzero degree-$`(2, 1)`$ wheel-shuffle polynomial ($`F(1) = 9 \neq 0`$), nonzero orientation shift ($`\delta(\mathbf{v})_{\mathrm{false}} = -1/2`$), nonzero framed cubic potential trace ($`\mathrm{Tr}\, W^f = 1`$), and joint inhabitance of all 6 external literature bundles.
4. **Process-Driven Autoformalization (PDA) ([`Paper/Proofs/Sec3.lean`](Paper/Proofs/Sec3.lean)–[`Sec7.lean`](Paper/Proofs/Sec7.lean), [`Sec1.lean`](Paper/Proofs/Sec1.lean)):**
   Every proof mirrors the manuscript's mathematical steps via explicit `-- [PDA Step ...]` markers paired with structured `have` blocks (`0 sorry`, `0 admit`, `0 SimpleGraph`, enforced by `audit-static --strict-pda`).
5. **Compile-Time Kernel Axiom, Fingerprint & Dependency Audit ([`Paper/Verification/FinalAudit.lean`](Paper/Verification/FinalAudit.lean)):**
   Lean 4 metaprograms in [`Paper/Verification/AuditLib.lean`](Paper/Verification/AuditLib.lean) verify definitional spec-to-proof equality (`example : <Spec> := <proof>`), run `#audit_axioms` on all **67** proved obligations and non-vacuity witnesses (allowing strictly `{propext, Classical.choice, Quot.sound}`), verify all **81** AST spec fingerprints against `freeze.lock.json`, and cross-check transitive proof dependencies against `blueprint/dag.json` with zero skipped-lemma warnings.

---

### Section-by-Section Paper-to-Lean 4 Guide

| Paper Component | Items Covered | Frozen Specification File | Proof / Verification File |
| :--- | :--- | :--- | :--- |
| **Foundational Definitions** | Definitions `3.5`, `4.1`, `4.2`, `4.3`, `4.5`, `4.10`, `4.16`, `4.18`, `4.19`, `5.2`, `5.4`, `5.5`, `5.18`; `FiniteMultiQuiver`, `NormalisedEquivariantRingDatum`, `MOQuantumLoopPackage` | [`Paper/Defs.lean`](Paper/Defs.lean) | Inhabited in [`Paper/Sanity/NonVacuity.lean`](Paper/Sanity/NonVacuity.lean) |
| **External Literature Bundles** | `ZZ26KunnethAndSlopeLiterature`, `VV22KoszulThomasonLiterature`, `Nak01QuiverVarietyLiterature`, `NegutShuffleAndDoubleKHALiterature`, `PT22QuasiBPSSODLiterature`, `OkounkovSmirnovStableEnvelopeLiterature` | [`Paper/ExternalHypotheses.lean`](Paper/ExternalHypotheses.lean) | Jointly inhabited in [`Paper/Sanity/NonVacuity.lean`](Paper/Sanity/NonVacuity.lean) |
| **Section 3: Preprojective KHAs & Quiver Actions** | `Theorems 3.1, 3.2, 3.4, 3.6, 3.7`, `Propositions 3.3, 3.8` (`7` items) | [`Paper/Statements/Sec3.lean`](Paper/Statements/Sec3.lean) | [`Paper/Proofs/Sec3.lean`](Paper/Proofs/Sec3.lean) |
| **Section 4: Magic Windows, Wheel-Shuffle & Primitivity** | `Propositions 4.4, 4.7, 4.12`, `Theorems 4.6, 4.13, 4.14, 4.20`, `Lemmas 4.8, 4.9, 4.11, 4.15, 4.17` (`12` items) | [`Paper/Statements/Sec4.lean`](Paper/Statements/Sec4.lean) | [`Paper/Proofs/Sec4.lean`](Paper/Proofs/Sec4.lean) |
| **Section 5: Stable Envelopes & MO Quantum Loop Groups** | `Lemmas 5.1, 5.7, 5.8, 5.16, 5.17, 5.19`, `Propositions 5.3, 5.6, 5.14, 5.15, 5.21, 5.22, 5.23`, `Corollaries 5.9, 5.11`, `Theorems 5.10, 5.12, 5.13, 5.20, 5.24` (`20` items) | [`Paper/Statements/Sec5.lean`](Paper/Statements/Sec5.lean) | [`Paper/Proofs/Sec5.lean`](Paper/Proofs/Sec5.lean) |
| **Section 6: Localised Hopf Embedding** | `Lemmas 6.1, 6.2, 6.4`, `Theorem 6.3`, `Proposition 6.5` (`5` items) | [`Paper/Statements/Sec6.lean`](Paper/Statements/Sec6.lean) | [`Paper/Proofs/Sec6.lean`](Paper/Proofs/Sec6.lean) |
| **Section 7: Normalised Integral Form & Wall R-Matrices** | `Theorems 7.1, 7.2, 7.4, 7.8, 7.11, 7.13`, `Lemmas 7.3, 7.6`, `Propositions 7.5, 7.7, 7.9, 7.10, 7.12, 7.14` (`14` items) | [`Paper/Statements/Sec7.lean`](Paper/Statements/Sec7.lean) | [`Paper/Proofs/Sec7.lean`](Paper/Proofs/Sec7.lean) |
| **Section 1: Main Summary Results & Conjecture** | `Theorems 1.1, 1.3`, `Proposition 1.2`, `Conjecture 1.4` (`3` proved + `1` conjecture) | [`Paper/Statements/Sec1.lean`](Paper/Statements/Sec1.lean) | [`Paper/Proofs/Sec1.lean`](Paper/Proofs/Sec1.lean) |
| **Sanity & Kernel Final Audit** | `6` section non-vacuity theorems + `61` spec-to-proof checks + `67` `#audit_axioms` gates + `81` AST fingerprints + `61` `#dump_const_deps` | [`Paper/Verification/AuditLib.lean`](Paper/Verification/AuditLib.lean) | [`Paper/Sanity/NonVacuity.lean`](Paper/Sanity/NonVacuity.lean), [`Paper/Verification/FinalAudit.lean`](Paper/Verification/FinalAudit.lean) |

---

## Repository Layout & Verification Commands

```text
.
├── manuscript/MO-paper-revised-2.tex    # Original 5,969-line LaTeX source of the manuscript
├── Paper.lean                           # Umbrella Lean 4 library target
├── Paper/
│   ├── Defs.lean                        # [FROZEN] All 13 numbered definitions & MOQuantumLoopPackage
│   ├── ExternalHypotheses.lean          # [FROZEN] 6 explicit Prop-valued literature hypothesis structures
│   ├── Statements/Sec3..7,Sec1.lean     # [FROZEN] All 61 formal theorem specs + Conjecture 1.4
│   ├── Sanity/NonVacuity.lean           # 6 constructive multi-loop & wheel-shuffle witnesses (0 sorry)
│   ├── Proofs/Sec3..7,Sec1.lean         # Complete PDA proofs of all 61 obligations (0 sorry)
│   └── Verification/
│       ├── AuditLib.lean                # Lean 4 metaprogramming kernel axiom, AST & dependency auditors
│       └── FinalAudit.lean              # Auto-generated compile-time audit of all 81 nodes & 67 decls
├── blueprint/
│   ├── dag.json                         # 81-node 18-layer 1-to-1 dependency DAG with back-translations
│   ├── signoff_sheet.md                 # Side-by-side LaTeX vs. Lean 4 sign-off sheet
│   └── src/content.tex                  # Synchronized Lean Blueprint LaTeX macros
├── audit/
│   ├── faithfulness_report.md           # Clean-context pre-freeze audit report
│   ├── proof_review_report.md           # Gate 5 final kernel & PDA release certificate
│   └── deviations.md                    # Pre-freeze clarifications & RFC amendment log
├── design/DDR_MO_Quantum_Loop.md        # Mathlib4 Design Decision Record
├── harness/                             # Deterministic v2 Python CLI & freeze.lock.json
└── tests/test_harness.py                # Automated harness & adversarial tamper unit tests
```

Run all verification gates locally:

```bash
# 1. Validate 81-node DAG acyclicity and Blueprint LaTeX bijection
python3 -m harness.cli validate-dag

# 2. Verify cryptographic & Lean-AST freeze lock on all 8 statement/definition files
python3 -m harness.cli verify-freeze --check-lean-ast

# 3. Auto-sync FinalAudit.lean and run static hygiene + strict PDA alignment audit
python3 -m harness.cli sync-audit
python3 -m harness.cli audit-static --strict-pda

# 4. Fetch Mathlib4 cache and run full Lean 4.36.0 kernel build & #audit_axioms gate
lake exe cache get
lake build
python3 -m harness.cli audit-lean

# 5. Run Python verification harness unit tests
python3 -m unittest discover -s tests -v
```
