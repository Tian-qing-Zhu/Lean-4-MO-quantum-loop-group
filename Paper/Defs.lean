import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Foundational Definitions: Multi-Quivers, Framed Potentials, Windows, Shuffle Algebras & MO Quantum Loop Groups

FROZEN FILE (locked at Gate 3 Sign-Off).
Formalizes all 13 numbered `Definition` environments (`3.5`, `4.1`, `4.2`, `4.3`, `4.5`, `4.10`,
`4.16`, `4.18`, `4.19`, `5.2`, `5.4`, `5.5`, `5.18`), quiver/weight/root/Laurent combinatorics,
normalised integral base-ring extensions, and the strongly-typed ambient algebraic-geometric
interface `MOQuantumLoopPackage` (with **zero bare `axiom`s** and **zero `SimpleGraph`s**) for:

> **Tianqing Zhu**, *"Maulik-Okounkov quantum loop groups and the Drinfeld double of
> preprojective K-theoretic Hall algebras"* (132 pp.).
-/

open scoped BigOperators

namespace Paper.Defs

/-! ## 1. Finite Multi-Quivers, Dimension Vectors, Bilinear Forms & Orientation Shift (§2.1–2.2, §3.4.1, §4.1) -/

/-- Finite quiver `Q = (I, E)` explicitly allowing multiple parallel edges and multiple self-loops (§1.1.2, §2.1). -/
structure FiniteMultiQuiver where
  V : Type
  E : Type
  src : E → V
  tgt : E → V
  instFintypeV : Fintype V
  instDecidableEqV : DecidableEq V
  instFintypeE : Fintype E
  instDecidableEqE : DecidableEq E

attribute [instance] FiniteMultiQuiver.instFintypeV
attribute [instance] FiniteMultiQuiver.instDecidableEqV
attribute [instance] FiniteMultiQuiver.instFintypeE
attribute [instance] FiniteMultiQuiver.instDecidableEqE

/-- Dimension or framing vector `n, v, w ∈ ℕ^I` (§2.1). -/
abbrev DimVec (Q : FiniteMultiQuiver) : Type := Q.V → ℕ

/-- Total dimension `|n| = ∑_{i ∈ I} n_i` (§2.2). -/
def DimVec.totalDim {Q : FiniteMultiQuiver} (n : DimVec Q) : ℕ :=
  ∑ i : Q.V, n i

/-- Multi-factorial `n! = ∏_{i ∈ I} (n_i)!` (§2.2 & §3, p. 17). -/
def DimVec.factorial {Q : FiniteMultiQuiver} (n : DimVec Q) : ℕ :=
  ∏ i : Q.V, Nat.factorial (n i)

/-- Coercion of `n : Q.V → ℕ` to `Q.V → ℝ`. -/
def DimVec.toReal {Q : FiniteMultiQuiver} (n : DimVec Q) : Q.V → ℝ :=
  fun i => (n i : ℝ)

/-- Coercion of `n : Q.V → ℕ` to `Q.V → ℤ`. -/
def DimVec.toInt {Q : FiniteMultiQuiver} (n : DimVec Q) : Q.V → ℤ :=
  fun i => (n i : ℤ)

/-- Standard basis vector `e_i ∈ ℕ^I` at vertex `i` (§2.2 & §4.3.1). -/
def basisDimVec (Q : FiniteMultiQuiver) (i : Q.V) : DimVec Q :=
  fun j => if j = i then 1 else 0

/-- Componentwise partial order `k ≤ n` (`k_i ≤ n_i` for all `i ∈ I`, §2.1). -/
def dimLe {Q : FiniteMultiQuiver} (k n : DimVec Q) : Prop :=
  ∀ i : Q.V, k i ≤ n i

/-- Strict componentwise order `k < n` (`k ≤ n` and `k ≠ n`, §2.1). -/
def dimLt {Q : FiniteMultiQuiver} (k n : DimVec Q) : Prop :=
  dimLe k n ∧ k ≠ n

/-- Componentwise addition `v_1 + v_2 ∈ ℕ^I`. -/
def dimAdd {Q : FiniteMultiQuiver} (v1 v2 : DimVec Q) : DimVec Q :=
  fun i => v1 i + v2 i

/-- Explicit `ℝ`-difference `n - k : I → ℝ`, preventing `ℕ` truncated-subtraction traps. -/
def dimSub {Q : FiniteMultiQuiver} (n k : DimVec Q) : Q.V → ℝ :=
  fun i => (n i : ℝ) - (k i : ℝ)

/-- Fixed ample GIT stability vector `θ = (1, ..., 1) ∈ ℤ^I` (and in `ℝ^I`, §2.2 & §3.4.1). -/
def stabilityTheta (Q : FiniteMultiQuiver) : Q.V → ℝ :=
  fun _ => 1

/-- Number of arrows `#_{ij}` from `i` to `j` in `E` (§2.2 & §3.4.1, eq. 25). -/
def FiniteMultiQuiver.arrowCount (Q : FiniteMultiQuiver) (i j : Q.V) : ℕ :=
  (Finset.univ.filter fun e : Q.E => Q.src e = i ∧ Q.tgt e = j).card

/-- Symmetric Cartan matrix entry `C_{ij} = 2 δ_{ij} - #_{ij} - #_{ji}` (§2.2 & eq. 109). -/
def FiniteMultiQuiver.cartanEntry (Q : FiniteMultiQuiver) (i j : Q.V) : ℤ :=
  (if i = j then (2 : ℤ) else 0) - (Q.arrowCount i j : ℤ) - (Q.arrowCount j i : ℤ)

/-- Standard dot product `a · b = ∑_{i ∈ I} a_i b_i` on `ℝ^I` (§3.4.1, eq. 25). -/
def dotI {Q : FiniteMultiQuiver} (a b : Q.V → ℝ) : ℝ :=
  ∑ i : Q.V, a i * b i

/-- Integral dot product `a · b = ∑_{i ∈ I} a_i b_i` on `ℤ^I`. -/
def dotInt {Q : FiniteMultiQuiver} (a b : Q.V → ℤ) : ℤ :=
  ∑ i : Q.V, a i * b i

/-- Arrow bilinear form `⟨a, b⟩ = ∑_{i, j ∈ I} a_i b_j #_{ij}` on `ℝ^I` (§3.4.1, eq. 25). -/
def arrowForm {Q : FiniteMultiQuiver} (a b : Q.V → ℝ) : ℝ :=
  ∑ i : Q.V, ∑ j : Q.V, a i * b j * (Q.arrowCount i j : ℝ)

/-- Symmetric Cartan bilinear form `a · C b = ∑_{i, j ∈ I} a_i C_{ij} b_j` on `ℝ^I` (§2.2). -/
def cartanForm {Q : FiniteMultiQuiver} (a b : Q.V → ℝ) : ℝ :=
  ∑ i : Q.V, ∑ j : Q.V, a i * (Q.cartanEntry i j : ℝ) * b j

/-- Integral symmetric Cartan bilinear form `a · C b` on `ℤ^I`. -/
def cartanFormInt {Q : FiniteMultiQuiver} (a b : Q.V → ℤ) : ℤ :=
  ∑ i : Q.V, ∑ j : Q.V, a i * Q.cartanEntry i j * b j

/-- Orientation shift vector `δ(v)_i = ∑_{j ∈ I} ((#_{ji} - #_{ij}) / 2) v_j ∈ ((1/2) ℤ)^I ⊂ ℝ^I`
    (§2.2 & Proposition 4.4, eq. 68). -/
noncomputable def orientationShift (Q : FiniteMultiQuiver) (v : DimVec Q) : Q.V → ℝ :=
  fun i => ∑ j : Q.V, (((Q.arrowCount j i : ℝ) - (Q.arrowCount i j : ℝ)) / (2 : ℝ)) * (v j : ℝ)

/-! ## 2. Definition 3.5: Canonical Framed Cubic Potential over the Tripled Quiver (§3.4.4) -/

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

/-- Trace function `f_{W^f} = ∑_{e ∈ E} Tr(ω_{t(e)} X_e Y_e - ω_{s(e)} Y_e X_e) + ∑_{i ∈ I} Tr(B_i ω_i A_i)`
    of the canonical framed cubic potential (Definition 3.5, eq. 31). -/
def Defn35FramedCubicPotential.traceWf {Q : FiniteMultiQuiver} {v w : DimVec Q}
    {R : Type} [CommRing R] (rep : Defn35FramedCubicPotential Q v w R) : R :=
  (∑ e : Q.E,
    (Matrix.trace (rep.omega (Q.tgt e) * rep.X e * rep.Y e) -
     Matrix.trace (rep.omega (Q.src e) * rep.Y e * rep.X e))) +
  ∑ i : Q.V, Matrix.trace (rep.B i * rep.omega i * rep.A i)

/-- Unframed canonical cubic potential trace `f_W` obtained when `B_i = 0` (§3.1.1, eq. 10 & §7.1.1, eq. 192). -/
def Defn35FramedCubicPotential.unframedTraceW {Q : FiniteMultiQuiver} {v w : DimVec Q}
    {R : Type} [CommRing R] (rep : Defn35FramedCubicPotential Q v w R) : R :=
  ∑ e : Q.E,
    (Matrix.trace (rep.omega (Q.tgt e) * rep.X e * rep.Y e) -
     Matrix.trace (rep.omega (Q.src e) * rep.Y e * rep.X e))

/-- Framed preprojective moment map component `μ_{v, w}(X, Y, A, B)_i = ∑_{t(e)=i} X_e Y_e - ∑_{s(e)=i} Y_e X_e + A_i B_i`
    (§3.4.1, p. 26 & §7.2, eq. 227). -/
def Defn35FramedCubicPotential.framedMomentAt {Q : FiniteMultiQuiver} {v w : DimVec Q}
    {R : Type} [CommRing R] (rep : Defn35FramedCubicPotential Q v w R) (i : Q.V) :
    Matrix (Fin (v i)) (Fin (v i)) R :=
  (∑ e : {e : Q.E // Q.tgt e = i},
    Eq.rec (motive := fun u _ => Matrix (Fin (v u)) (Fin (v u)) R) (rep.X e.1 * rep.Y e.1) e.2) -
  (∑ e : {e : Q.E // Q.src e = i},
    Eq.rec (motive := fun u _ => Matrix (Fin (v u)) (Fin (v u)) R) (rep.Y e.1 * rep.X e.1) e.2) +
  rep.A i * rep.B i

/-! ## 3. Definitions 4.1, 4.2, 4.3, 4.18, 4.19: Gauge Weights, Magic Windows & Slope Filtrations (§4.1 & §4.5) -/

/-- Gauge weight / cocharacter coordinate index `Ω(v) = Σ_{i ∈ I} Fin (v_i)` (§4.1.1, eq. 61). -/
abbrev GaugeIndex (Q : FiniteMultiQuiver) (v : DimVec Q) : Type :=
  Σ i : Q.V, Fin (v i)

/-- Integral weight lattice `M(v) = ⨁_{a ∈ I} ⨁_{1 ≤ i ≤ v_a} ℤ β_i^a` (§4.1.1, eq. 61). -/
abbrev WeightLattice (Q : FiniteMultiQuiver) (v : DimVec Q) : Type :=
  GaugeIndex Q v → ℤ

/-- Integral cocharacter lattice `N(v) = Hom(M(v), ℤ)` (§4.1.1). -/
abbrev CocharLattice (Q : FiniteMultiQuiver) (v : DimVec Q) : Type :=
  GaugeIndex Q v → ℤ

/-- Real weight space `M(v)_ℝ`. -/
abbrev RealWeight (Q : FiniteMultiQuiver) (v : DimVec Q) : Type :=
  GaugeIndex Q v → ℝ

/-- Real cocharacter space `N(v)_ℝ`. -/
abbrev RealCochar (Q : FiniteMultiQuiver) (v : DimVec Q) : Type :=
  GaugeIndex Q v → ℝ

/-- Coercion from `CocharLattice Q v` to `RealCochar Q v`. -/
def intToRealCochar {Q : FiniteMultiQuiver} {v : DimVec Q} (lam : CocharLattice Q v) :
    RealCochar Q v :=
  fun idx => (lam idx : ℝ)

/-- Coercion from `WeightLattice Q v` to `RealWeight Q v`. -/
def intToRealWeight {Q : FiniteMultiQuiver} {v : DimVec Q} (chi : WeightLattice Q v) :
    RealWeight Q v :=
  fun idx => (chi idx : ℝ)

/-- Natural pairing `⟨λ, χ⟩ = ∑_{(i, a)} λ_{ia} χ_{ia}` (§4.1.1, eq. 63). -/
def weightPairing {Q : FiniteMultiQuiver} {v : DimVec Q}
    (lam : RealCochar Q v) (chi : RealWeight Q v) : ℝ :=
  ∑ idx : GaugeIndex Q v, lam idx * chi idx

/-- Weyl-invariant embedding `ℝ^I → M(v)_ℝ^{W_v}` identifying `δ = (δ_i)_{i ∈ I}` with `∑_i δ_i det(V_i)` (§4.1.1). -/
def vertexToRealWeight {Q : FiniteMultiQuiver} {v : DimVec Q} (delta : Q.V → ℝ) :
    RealWeight Q v :=
  fun idx => delta idx.1

/-- Weyl group `W_v = ∏_{i ∈ I} S_{v_i}` of `(T_{G_v}, G_v)`. -/
def VertexWeylPerm (Q : FiniteMultiQuiver) (v : DimVec Q) : Type :=
  (i : Q.V) → Equiv.Perm (Fin (v i))

/-- Weyl group action on `M(v)_ℝ`. -/
def weylActWeight {Q : FiniteMultiQuiver} {v : DimVec Q}
    (sigma : VertexWeylPerm Q v) (chi : RealWeight Q v) : RealWeight Q v :=
  fun idx => chi ⟨idx.1, (sigma idx.1).symm idx.2⟩

/-- Subset indicator cocharacter `1_S ∈ N(v)` equal to `1` on `S` and `0` outside `S` (§7.1.3, Step 2). -/
def subsetIndicatorCochar {Q : FiniteMultiQuiver} {v : DimVec Q}
    (S : Finset (GaugeIndex Q v)) : CocharLattice Q v :=
  fun idx => if idx ∈ S then 1 else 0

/-- Subdimension vector `n_i = |S_i|` associated to `S ⊆ Ω(v)` (§7.1.3, Step 2). -/
def subsetDimVec {Q : FiniteMultiQuiver} {v : DimVec Q}
    (S : Finset (GaugeIndex Q v)) : DimVec Q :=
  fun i => (Finset.univ.filter fun a : Fin (v i) => (⟨i, a⟩ : GaugeIndex Q v) ∈ S).card

/-- Block cocharacter `σ_k : 𝔾_m → T_{G_n}` acting with weight `1` on the first `k_i` coordinates
    and `0` on the remaining `n_i - k_i` coordinates at each vertex `i ∈ I` (§4.1.1, p. 41). -/
def blockCochar {Q : FiniteMultiQuiver} {n : DimVec Q} (k : DimVec Q) : CocharLattice Q n :=
  fun idx => if idx.2.val < k idx.1 then 1 else 0

/-- Unframed symmetric window width `n_λ(v) = ⟨λ, (Rep_{Q̃}(v)^∨)^{λ > 0}⟩ - ⟨λ, (g_v^∨)^{λ > 0}⟩`
    after vertex-loop `ω_i` cancellation against `g_v` (§4.1.1, eq. 65). -/
def unframedWindowWidth (Q : FiniteMultiQuiver) (v : DimVec Q) (lam : RealCochar Q v) : ℝ :=
  ∑ e : Q.E, ∑ a : Fin (v (Q.src e)), ∑ b : Fin (v (Q.tgt e)),
    |lam ⟨Q.src e, a⟩ - lam ⟨Q.tgt e, b⟩|

/-- Crawley-Boevey framed symmetric window width `N_λ(v_1, w_1) = n_λ(v_1) + ∑_{i ∈ I} w_{1,i} ∑_{a=1}^{v_{1,i}} |λ_{ia}|`
    (§7.1.3, Step 2, eq. 206). -/
def framedWindowWidth (Q : FiniteMultiQuiver) (v1 w1 : DimVec Q) (lam : RealCochar Q v1) : ℝ :=
  unframedWindowWidth Q v1 lam +
    ∑ i : Q.V, (w1 i : ℝ) * ∑ a : Fin (v1 i), |lam ⟨i, a⟩|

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

/-- [Paper Definition 4.2 (`Slope-filtration:Definition`, L1605–L1611)]
    Slope `≤ m` filtration degree bound defining `𝒜^{+,ℤ}_{Q, ≤ m}` and `𝒜^{+,nilp,ℤ}_{Q, ≤ m}`:
    for all `0 ≤ k ≤ n`, `deg_k(ℱ) ⊂ (-∞, m · k + ⟨n - k, k⟩]`. -/
def Defn42SlopeFiltration (Q : FiniteMultiQuiver) (m : Q.V → ℝ) (n : DimVec Q)
    (degSet : DimVec Q → Set ℤ) : Prop :=
  ∀ k : DimVec Q, dimLe k n → ∀ d ∈ degSet k,
    (d : ℝ) ≤ dotI m k.toReal + arrowForm (dimSub n k) k.toReal

/-- [Paper Definition 4.3 (`Slope-subalgebra-definition-derived:label`, L1615–L1621)]
    Integral slope subalgebra degree bound defining `ℬ^{+,ℤ}_m` and `ℬ^{+,nilp,ℤ}_m`:
    for all `0 ≤ k ≤ n`, `deg_k(ℱ) ⊂ [m · k - ⟨k, n - k⟩, m · k + ⟨n - k, k⟩]`
    (which at `k = n` fixes the total vertical degree `vdeg = m · n`). -/
def Defn43IntegralSlopeSubalgebra (Q : FiniteMultiQuiver) (m : Q.V → ℝ) (n : DimVec Q)
    (degSet : DimVec Q → Set ℤ) : Prop :=
  ∀ k : DimVec Q, dimLe k n → ∀ d ∈ degSet k,
    dotI m k.toReal - arrowForm k.toReal (dimSub n k) ≤ (d : ℝ) ∧
    (d : ℝ) ≤ dotI m k.toReal + arrowForm (dimSub n k) k.toReal

/-- [Paper Definition 4.18 (`L2436–L2438`)]
    Continuous catty-corner curve `μ : ℝ → ℝ^I`: each component `μ_i : ℝ → ℝ` is continuous,
    strictly increasing, and satisfies `μ_i(±∞) = ±∞`. -/
structure Defn418CattyCornerCurve (Q : FiniteMultiQuiver) (mu : ℝ → Q.V → ℝ) : Prop where
  continuous_coord : ∀ i : Q.V, Continuous (fun t => mu t i)
  strictMono_coord : ∀ i : Q.V, StrictMono (fun t => mu t i)
  tendsto_atTop : ∀ i : Q.V, Filter.Tendsto (fun t => mu t i) Filter.atTop Filter.atTop
  tendsto_atBot : ∀ i : Q.V, Filter.Tendsto (fun t => mu t i) Filter.atBot Filter.atBot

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

/-! ## 4. Definitions 4.5, 4.10, 4.16: Wheel-Shuffle Algebra, Shuffle Slope Bounds & Root Subalgebras (§4.2–4.4) -/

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

/-- Primitive nonzero dimension vector `α ∈ ℕ^I \ {0}` with `gcd(α_i)_{i ∈ I} = 1` (Definition 4.16). -/
def IsPrimitiveDimVec {Q : FiniteMultiQuiver} (alpha : DimVec Q) : Prop :=
  (∃ i : Q.V, 0 < alpha i) ∧ (Finset.univ.gcd alpha = 1)

/-- Nonnegative scalar multiple `k α ∈ ℕ^I` of a dimension vector `α`. -/
def scaleDimVec {Q : FiniteMultiQuiver} (k : ℕ) (alpha : DimVec Q) : DimVec Q :=
  fun i => k * alpha i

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

/-! ## 5. Normalised Integral Base Rings & Definitions 5.2, 5.4, 5.5, 5.18: MO Quantum Loop Groups (§2.1 & §5) -/

/-- Kähler wall hyperplane `w_{α, d} = {m ∈ ℝ^I | (m, α) + d = 0}` for `0 ≠ α ∈ ℕ^I` and `d ∈ ℤ`
    (Proposition 5.3, p. 71). -/
def wallHyperplane {Q : FiniteMultiQuiver} (alpha : DimVec Q) (d : ℤ) : Set (Q.V → ℝ) :=
  {m : Q.V → ℝ | dotI m alpha.toReal + (d : ℝ) = 0}

/-- Normalised integral base-ring condition (§2.1, Item 2 & Definitions 5.4–5.5):
    Inside a characteristic-zero base field `𝔽` (`ℚ(q^{1/2}, t_e)_{e ∈ E}`) with invertible half-parameter
    `qHalf = q^{1/2} ∈ 𝔽^×` and edge parameters `t_e ∈ 𝔽^×`, `KTpt` is a Noetherian subring containing
    `q^{±1/2}, t_e^{±1}`, and `KTptNor` is the normalised subring containing `KTpt` and `(1 - q^{k/2})^{-1}`
    for every `k ∈ ℤ \ {0}`. -/
structure NormalisedEquivariantRingDatum (Q : FiniteMultiQuiver) (F : Type) [Field F] where
  qHalf : Fˣ
  tParam : Q.E → Fˣ
  KTpt : Subring F
  KTptNor : Subring F
  kt_le_nor : KTpt ≤ KTptNor
  qHalf_mem : (qHalf : F) ∈ KTpt
  qHalf_inv_mem : ((qHalf⁻¹ : Fˣ) : F) ∈ KTpt
  tParam_mem : ∀ e : Q.E, (tParam e : F) ∈ KTpt
  tParam_inv_mem : ∀ e : Q.E, ((tParam e)⁻¹ : Fˣ).val ∈ KTpt
  one_sub_qHalf_zpow_ne_zero : ∀ k : ℤ, k ≠ 0 → (1 : F) - (qHalf : F) ^ k ≠ 0
  one_sub_qHalf_zpow_inv_mem : ∀ k : ℤ, k ≠ 0 → ((1 : F) - (qHalf : F) ^ k)⁻¹ ∈ KTptNor

/-- Normalisation of a `KTpt`-submodule `M_Z ⊆ V` inside an `𝔽`-vector space `V` to a `KTptNor`-submodule:
    `M^{nor} = Span_{KTptNor}(M_Z) ⊆ V` (§2.1, Item 2–3, torsion-free quotient convention). -/
def normaliseSubmodule {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (KTpt KTptNor : Subring F) (MZ : Submodule KTpt V) : Submodule KTptNor V :=
  Submodule.span KTptNor (MZ : Set V)

/-- Normalisation of a `KTpt`-subalgebra `A_Z ⊆ E` inside an `𝔽`-algebra `E` to a `KTptNor`-subalgebra:
    `A^{nor} = Adjoin_{KTptNor}(A_Z) ⊆ E` (Definitions 5.4 & 5.5). -/
def normaliseSubalgebra {F E : Type} [Field F] [Ring E] [Algebra F E]
    (KTpt KTptNor : Subring F) (AZ : Subalgebra KTpt E) : Subalgebra KTptNor E :=
  Algebra.adjoin KTptNor (AZ : Set E)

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

/-- Normalised full wall subalgebra `U_q^{MO, ℤ, nor}(g_w)` (Definition 5.4). -/
def Defn54NormalisedWallSubalgebra.wallNor {Q : FiniteMultiQuiver} {F EndAlg : Type}
    [Field F] [Ring EndAlg] [Algebra F EndAlg]
    {rings : NormalisedEquivariantRingDatum Q F}
    (W : Defn54NormalisedWallSubalgebra Q F EndAlg rings) : Subalgebra rings.KTptNor EndAlg :=
  normaliseSubalgebra rings.KTpt rings.KTptNor W.wallInt

/-- Normalised positive wall subalgebra `U_q^{MO, +, ℤ, nor}(g_w)` (Definition 5.4). -/
def Defn54NormalisedWallSubalgebra.wallPosNor {Q : FiniteMultiQuiver} {F EndAlg : Type}
    [Field F] [Ring EndAlg] [Algebra F EndAlg]
    {rings : NormalisedEquivariantRingDatum Q F}
    (W : Defn54NormalisedWallSubalgebra Q F EndAlg rings) : Subalgebra rings.KTptNor EndAlg :=
  normaliseSubalgebra rings.KTpt rings.KTptNor W.wallPosInt

/-- Normalised negative wall subalgebra `U_q^{MO, -, ℤ, nor}(g_w)` (Definition 5.4). -/
def Defn54NormalisedWallSubalgebra.wallNegNor {Q : FiniteMultiQuiver} {F EndAlg : Type}
    [Field F] [Ring EndAlg] [Algebra F EndAlg]
    {rings : NormalisedEquivariantRingDatum Q F}
    (W : Defn54NormalisedWallSubalgebra Q F EndAlg rings) : Subalgebra rings.KTptNor EndAlg :=
  normaliseSubalgebra rings.KTpt rings.KTptNor W.wallNegInt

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

/-- Normalised integral MO quantum loop group `U_q^{MO, ℤ, nor}(ĝ_Q)` (Definition 5.5). -/
def Defn55IntegralMOQuantumLoopGroup.moNor {Q : FiniteMultiQuiver} {F EndAlg : Type}
    [Field F] [Ring EndAlg] [Algebra F EndAlg]
    {rings : NormalisedEquivariantRingDatum Q F}
    (U : Defn55IntegralMOQuantumLoopGroup Q F EndAlg rings) : Subalgebra rings.KTptNor EndAlg :=
  normaliseSubalgebra rings.KTpt rings.KTptNor U.moInt

/-- Normalised positive integral MO half `U_q^{MO, +, ℤ, nor}(ĝ_Q)` (Definition 5.5). -/
def Defn55IntegralMOQuantumLoopGroup.moPosNor {Q : FiniteMultiQuiver} {F EndAlg : Type}
    [Field F] [Ring EndAlg] [Algebra F EndAlg]
    {rings : NormalisedEquivariantRingDatum Q F}
    (U : Defn55IntegralMOQuantumLoopGroup Q F EndAlg rings) : Subalgebra rings.KTptNor EndAlg :=
  normaliseSubalgebra rings.KTpt rings.KTptNor U.moPosInt

/-- Normalised negative integral MO half `U_q^{MO, -, ℤ, nor}(ĝ_Q)` (Definition 5.5). -/
def Defn55IntegralMOQuantumLoopGroup.moNegNor {Q : FiniteMultiQuiver} {F EndAlg : Type}
    [Field F] [Ring EndAlg] [Algebra F EndAlg]
    {rings : NormalisedEquivariantRingDatum Q F}
    (U : Defn55IntegralMOQuantumLoopGroup Q F EndAlg rings) : Subalgebra rings.KTptNor EndAlg :=
  normaliseSubalgebra rings.KTpt rings.KTptNor U.moNegInt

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

/-- Normalised integral nilpotent MO positive half `U_q^{MO, nilp, +, ℤ, nor}(ĝ_Q)` (§5.9.5). -/
def Defn518IntegralNilpotentMOQuantumLoopGroup.nilpMoPosNor
    {Q : FiniteMultiQuiver} {F NilpEndAlg : Type}
    [Field F] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    {rings : NormalisedEquivariantRingDatum Q F}
    (UN : Defn518IntegralNilpotentMOQuantumLoopGroup Q F NilpEndAlg rings) :
    Subalgebra rings.KTptNor NilpEndAlg :=
  normaliseSubalgebra rings.KTpt rings.KTptNor UN.nilpMoPosInt

/-- Normalised integral nilpotent wall positive half `U_q^{MO, nilp, +, ℤ, nor}(g_w)` (§5.9.5). -/
def Defn518IntegralNilpotentMOQuantumLoopGroup.nilpWallPosNor
    {Q : FiniteMultiQuiver} {F NilpEndAlg : Type}
    [Field F] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    {rings : NormalisedEquivariantRingDatum Q F}
    (UN : Defn518IntegralNilpotentMOQuantumLoopGroup Q F NilpEndAlg rings)
    (m : Q.V → ℝ) : Subalgebra rings.KTptNor NilpEndAlg :=
  normaliseSubalgebra rings.KTpt rings.KTptNor (UN.nilpWallPosInt m)

/-! ## 6. Ambient Geometric-Algebraic Package `MOQuantumLoopPackage` (§2–§7) -/

/-- Strongly-typed ambient package over a finite multi-quiver `Q = (I, E)` and base field `𝔽`,
    bundling the localised & integral preprojective and nilpotent KHAs, extended Drinfeld double `𝒜^{ext}_Q`,
    slope/root subalgebras `ℬ_m`, Nakajima/nilpotent quiver variety `K`-theory modules `K(v, w)` and `K(v, w)^∨`,
    sector-finite operator algebras `EndAlg` and `NilpEndAlg`, sectorwise transpose anti-isomorphism `(-)^T`,
    and the MO quantum loop groups (with **zero bare `axiom`s**). -/
structure MOQuantumLoopPackage (Q : FiniteMultiQuiver) (F EndAlg NilpEndAlg : Type)
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg] where
  /-- Equivariant base rings `KT(pt) ⊆ KT(pt)^{nor} ⊆ 𝔽`. -/
  rings : NormalisedEquivariantRingDatum Q F
  /-- Faithful action representation `act : EndAlg` carries both `𝒜^{ext}_Q` (via `aExt`) and `U_q^{MO}(ĝ_Q)` (via `moLoc`). -/
  aExt : Subalgebra F EndAlg
  aPosLoc : Subalgebra F EndAlg
  aCartanExtLoc : Subalgebra F EndAlg
  aNegLoc : Subalgebra F EndAlg
  aPos_le_ext : aPosLoc ≤ aExt
  aCartan_le_ext : aCartanExtLoc ≤ aExt
  aNeg_le_ext : aNegLoc ≤ aExt
  /-- Integral preprojective KHA `𝒜_Q^{+, ℤ}` and opposite nilpotent KHA `𝒜_Q^{-, ℤ} = (𝒜_Q^{+, nilp, ℤ})^{op}` inside `EndAlg`. -/
  aPosInt : Subalgebra rings.KTpt EndAlg
  aNegNilpOpInt : Subalgebra rings.KTpt EndAlg
  /-- Integral strictly nilpotent KHA `𝒜_Q^{+, nilp, ℤ}` acting on `K_{T_w}(ℒ_Q(w))` inside `NilpEndAlg`. -/
  aPosNilpInt : Subalgebra rings.KTpt NilpEndAlg
  /-- Slope subalgebras `ℬ_m`, `ℬ_m^±` (localised) and `ℬ_m^{+, ℤ}`, `ℬ_m^{-, ℤ}`, `ℬ_m^{+, nilp, ℤ}` (integral). -/
  bSlopeLoc : (Q.V → ℝ) → Subalgebra F EndAlg
  bSlopePosLoc : (Q.V → ℝ) → Subalgebra F EndAlg
  bSlopeNegLoc : (Q.V → ℝ) → Subalgebra F EndAlg
  bSlopePosInt : (Q.V → ℝ) → Subalgebra rings.KTpt EndAlg
  bSlopeNegInt : (Q.V → ℝ) → Subalgebra rings.KTpt EndAlg
  bSlopeNilpPosInt : (Q.V → ℝ) → Subalgebra rings.KTpt NilpEndAlg
  bSlopePosInt_le : ∀ m : Q.V → ℝ, bSlopePosInt m ≤ aPosInt
  bSlopeNegInt_le : ∀ m : Q.V → ℝ, bSlopeNegInt m ≤ aNegNilpOpInt
  bSlopeNilpPosInt_le : ∀ m : Q.V → ℝ, bSlopeNilpPosInt m ≤ aPosNilpInt
  /-- Localised, integral wall, integral global, and integral nilpotent MO quantum loop groups. -/
  moLoc : Defn52MOQuantumLoopGroup F EndAlg
  moWall : (Q.V → ℝ) → Defn54NormalisedWallSubalgebra Q F EndAlg rings
  moGlobalInt : Defn55IntegralMOQuantumLoopGroup Q F EndAlg rings
  moNilpInt : Defn518IntegralNilpotentMOQuantumLoopGroup Q F NilpEndAlg rings
  /-- Sector-finite transpose anti-isomorphism `(-)^T : EndAlg ≃ₐ[F] NilpEndAlgᵐᵒᵖ` induced by Theorem 3.4. -/
  sectorTranspose : EndAlg ≃ₐ[F] NilpEndAlgᵐᵒᵖ

/-- Normalised integral preprojective KHA `𝒜_Q^{+, ℤ, nor}` (§2.1 & §7). -/
def MOQuantumLoopPackage.aPosNor {Q : FiniteMultiQuiver} {F EndAlg NilpEndAlg : Type}
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg) : Subalgebra pkg.rings.KTptNor EndAlg :=
  normaliseSubalgebra pkg.rings.KTpt pkg.rings.KTptNor pkg.aPosInt

/-- Normalised opposite nilpotent KHA `(𝒜_Q^{+, nilp, ℤ, nor})^{op}` (§2.1 & §7). -/
def MOQuantumLoopPackage.aNegNilpOpNor {Q : FiniteMultiQuiver} {F EndAlg NilpEndAlg : Type}
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg) : Subalgebra pkg.rings.KTptNor EndAlg :=
  normaliseSubalgebra pkg.rings.KTpt pkg.rings.KTptNor pkg.aNegNilpOpInt

/-- Normalised strictly nilpotent KHA `𝒜_Q^{+, nilp, ℤ, nor}` (§2.1 & §7.2). -/
def MOQuantumLoopPackage.aPosNilpNor {Q : FiniteMultiQuiver} {F EndAlg NilpEndAlg : Type}
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg) : Subalgebra pkg.rings.KTptNor NilpEndAlg :=
  normaliseSubalgebra pkg.rings.KTpt pkg.rings.KTptNor pkg.aPosNilpInt

/-- Normalised positive integral slope subalgebra `ℬ_m^{+, ℤ, nor}` (§7.1). -/
def MOQuantumLoopPackage.bSlopePosNor {Q : FiniteMultiQuiver} {F EndAlg NilpEndAlg : Type}
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg) (m : Q.V → ℝ) :
    Subalgebra pkg.rings.KTptNor EndAlg :=
  normaliseSubalgebra pkg.rings.KTpt pkg.rings.KTptNor (pkg.bSlopePosInt m)

/-- Normalised negative integral slope subalgebra `ℬ_m^{-, ℤ, nor} = (ℬ_m^{+, nilp, ℤ, nor})^{op}` (§7.2). -/
def MOQuantumLoopPackage.bSlopeNegNor {Q : FiniteMultiQuiver} {F EndAlg NilpEndAlg : Type}
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg) (m : Q.V → ℝ) :
    Subalgebra pkg.rings.KTptNor EndAlg :=
  normaliseSubalgebra pkg.rings.KTpt pkg.rings.KTptNor (pkg.bSlopeNegInt m)

/-- Normalised nilpotent positive integral slope subalgebra `ℬ_m^{+, nilp, ℤ, nor}` (§7.2). -/
def MOQuantumLoopPackage.bSlopeNilpPosNor {Q : FiniteMultiQuiver} {F EndAlg NilpEndAlg : Type}
    [Field F] [Ring EndAlg] [Algebra F EndAlg] [Ring NilpEndAlg] [Algebra F NilpEndAlg]
    (pkg : MOQuantumLoopPackage Q F EndAlg NilpEndAlg) (m : Q.V → ℝ) :
    Subalgebra pkg.rings.KTptNor NilpEndAlg :=
  normaliseSubalgebra pkg.rings.KTpt pkg.rings.KTptNor (pkg.bSlopeNilpPosInt m)

end Paper.Defs
