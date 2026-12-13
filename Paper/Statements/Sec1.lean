import Paper.Defs
import Paper.ExternalHypotheses
import Paper.Statements.Sec3
import Paper.Statements.Sec4
import Paper.Statements.Sec5
import Paper.Statements.Sec6
import Paper.Statements.Sec7

/-!
# Section 1 Statements: Main Summary Theorems and Open BPS Lie Algebra Conjecture

FROZEN FILE (locked at Gate 3 Sign-Off).
Formalizes all 4 numbered items in Section 1 of Tianqing Zhu's manuscript:
- `Theorem 1.1` (`Thm_1_1_Spec`, summarizing Theorems 7.1, 7.2, 7.8)
- `Proposition 1.2` (`Prop_1_2_Spec`, summarizing Propositions 7.9, 7.14)
- `Theorem 1.3` (`Thm_1_3_Spec`, summarizing Theorems 7.11, 7.13 and Proposition 7.14)
- `Conjecture 1.4` (`Conj_1_4_Spec`, open BPS Lie algebra deformation conjecture at slope `0`,
  recorded with `"kind": "conjecture"` and never asserted as a proved theorem)
-/

open scoped BigOperators
open Paper.Defs
open Paper.ExternalHypotheses
open Paper.Statements.Sec7

namespace Paper.Statements.Sec1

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

/-- [Paper Proposition 1.2 (`L468–L475`; see Propositions 7.9 and 7.14 and Theorem 7.11)]
    Standing assumptions (§1): slope `m ∈ ℝ^I` lying generically on a single wall `w`.
    Dependencies: `Proposition 7.9`, `Theorem 7.11`, `Proposition 7.14`.
    Claim: On any generic single wall `w` at slope `m ∈ ℝ^I`, there is a normalised quasi-triangular
    Hopf algebra isomorphism `(ℬ_m^{ℤ, nor}, R_m^+, Δ_m, S_m, ϵ, η) ≅ (U_q^{MO, ℤ, nor}(g_w), R_w^- q^{-Ω}, Δ_m^{MO}, S_m^{MO}, ϵ, η)`
    intertwining the action over `K_{T_w}(ℳ_Q(w))^{nor}` (refining `Proposition 7.9` and `Theorem 7.11`). -/
def Prop_1_2_Spec : Prop :=
  Prop_7_9_Spec ∧ Thm_7_11_Spec ∧ Prop_7_14_Spec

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

end Paper.Statements.Sec1
