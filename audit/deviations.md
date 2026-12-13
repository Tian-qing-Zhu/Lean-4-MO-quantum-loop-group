# Manuscript Clarifications & Post-Freeze Amendment Log

- **Project:** `MOQuantumLoopGroup` (`leanprover/lean4:v4.36.0` + Mathlib4 `v4.36.0`)
- **Manuscript:** Tianqing Zhu, *"Maulik-Okounkov quantum loop groups and the Drinfeld double of preprojective K-theoretic Hall algebras"* (`manuscript/MO-paper-revised-2.tex`)
- **Current Freeze Version:** `freeze_version = 1` (zero post-freeze RFC amendments required)

---

## 1. Pre-Freeze Mathematical Clarifications Recorded Before Gate 3 Freeze

All clarifications below were caught by the independent clean-context auditor (`MO Quantum Loop Faithfulness Auditor`) and incorporated **prior to Gate 3 cryptographic freeze** (`freeze_version = 1`):

1. **Definition 4.16 & Lemma 4.17 (`wall_integral_on_support`):**
   In Definition 4.16 (`root-subalgebra-def:defn`) and Lemma 4.17 (`generic-path-slope-factorization:label`), wall integrality `(m + tθ) · n ∈ ℤ` holds on every active resonant dimension vector `n = kα` along the wall, whereas `m · α` on the primitive root vector `α` (`gcd(α) = 1`) may be rational (e.g., `1/2` when active degrees are `2α`). `Defn416RootSubalgebraAndGeneric` accordingly states `wall_integral_on_support : ∀ n ∈ activeDegrees, ∃ d : ℤ, dotI m n.toReal = (d : ℝ)`.
2. **Theorem 4.6 (`loopEulerFactor` self-loop invertibility guard):**
   In eq. (74), the self-loop Euler factor `∏_{i} (∏_{e : i → i} (1 - t_e)(1 - q/t_e))^{n_i}` divides by `t_e` on self-loops `e : i → i`; `Thm_4_6_Spec` includes the explicit nonvanishing guard `t e ≠ 0` alongside `1 - t e ≠ 0` and `1 - q / t e ≠ 0`.
3. **Proposition 7.12 (`K`-hyperplane avoidance along broken-line segments):**
   In the proof of Proposition 7.12 (`L5631–L5649`), the intermediate slope `c ∈ ℝ^I` avoids all proper `K`-rational hyperplanes through the endpoints `a, b`, where `K = ℚ(a_i, b_i) ⊂ ℝ`. `Prop_7_12_Spec` makes the subring `K : Subring ℝ` and endpoint coordinates `p : Q.V → K` explicit.
4. **Conjecture 1.4 (open classical-limit BPS specialization conjecture):**
   Conjecture 1.4 (`L530–L535`) is recorded with `"kind": "conjecture"` (`Paper.Statements.Sec1.Conj_1_4_Spec`) and existentially quantifies the universal enveloping BPS target algebra `(UBPS, pieceBPS, specHom)` modulo an augmentation ideal containing `q^{1/2} - 1` and `t_e - 1`.

---

## 2. Post-Freeze Amendment RFC Log

*None.* (`freeze_version = 1` locked at Gate 3 Sign-Off; all 61 proved obligations in Sections 3, 4, 5, 6, 7, and 1 were proved directly against the frozen specifications without modifying a single byte of any frozen file.)
