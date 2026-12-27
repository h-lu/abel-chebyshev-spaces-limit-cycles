module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Limit cycles of Abel equations in Chebyshev spaces of dimension four and higher

Statement candidate for Haibo Lu, Theorems A, B, C and Corollary 3.3 (December 2026).
The four missing proofs are intentional. All time functions are representatives on ℝ.
Only their restrictions to the indicated intervals matter. Index 0 denotes the first
entry in each prescription. The multiplicity at the origin is a separate datum.
-/

open Set Filter
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section
namespace AbelChebyshev
@[expose] public section

/-! ## Solutions and return in the initial value -/

/-- A single real solution on the whole time interval, with inward derivatives at 0 and T. -/
def Solves (T : ℝ) (A B : ℝ → ℝ) (r : ℝ) (x : ℝ → ℝ) : Prop :=
  x 0 = r ∧ ContinuousOn x (Icc 0 T) ∧
  ∀ t ∈ Icc 0 T, HasDerivWithinAt x (A t * x t ^ 3 + B t * x t ^ 2) (Icc 0 T) t

/-- All initial values whose solutions reach T, whether closed or not. -/
def domain (T : ℝ) (A B : ℝ → ℝ) : Set ℝ :=
  {r | ∃ x, Solves T A B r x}

/-- Initial values of actual closed solutions. This set needs no choice of return function. -/
def closed (T : ℝ) (A B : ℝ → ℝ) : Set ℝ :=
  {r | ∃ x, Solves T A B r x ∧ x T = r}

/-- Terminal value of a full solution on the domain. The exterior 0 is unused padding. -/
def terminal (T : ℝ) (A B : ℝ → ℝ) (r : ℝ) : ℝ :=
  open Classical in
  if h : ∃ x, Solves T A B r x then h.choose T else 0

/-- The return properties used from §2. They are conclusions for the constructed equation.
Uniqueness concerns restrictions of trajectories, including both endpoints. -/
def ReturnFacts (T : ℝ) (A B : ℝ → ℝ) : Prop :=
  (∀ r x, Solves T A B r x →
    x T = terminal T A B r ∧ ∀ y, Solves T A B r y → EqOn x y (Icc 0 T)) ∧
  0 ∈ domain T A B ∧ IsOpen (domain T A B) ∧ OrdConnected (domain T A B) ∧
  AnalyticOnNhd ℝ (terminal T A B) (domain T A B) ∧
  (∀ r ∈ domain T A B, 0 < deriv (terminal T A B) r) ∧ deriv (terminal T A B) 0 = 1

/-- A fixed point isolated among all closed solutions in the actual return domain. -/
def Isolated (T : ℝ) (A B : ℝ → ℝ) (r : ℝ) : Prop :=
  r ∈ closed T A B ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ s ∈ domain T A B, |s - r| < ε → s ∈ closed T A B → s = r

/-- Return minus identity in the original initial coordinate. -/
def displacement (T : ℝ) (A B : ℝ → ℝ) (s : ℝ) : ℝ := terminal T A B s - s

/-- Exact order at an isolated fixed point, including the possibility r = 0. -/
def AtOrder (T : ℝ) (A B : ℝ → ℝ) (r : ℝ) (m : ℕ) : Prop :=
  Isolated T A B r ∧ 0 < m ∧
  (∀ j < m, iteratedDeriv j (displacement T A B) r = 0) ∧
  iteratedDeriv m (displacement T A B) r ≠ 0

/-- A nonzero limit cycle, counted by its initial value and exact multiplicity. -/
def Cycle (T : ℝ) (A B : ℝ → ℝ) (r : ℝ) (m : ℕ) : Prop :=
  r ≠ 0 ∧ AtOrder T A B r m

/-- Sign of the degree m Taylor coefficient of the displacement at r, used at exact order m. -/
def leadingSign (T : ℝ) (A B : ℝ → ℝ) (r : ℝ) (m : ℕ) : ℝ :=
  Real.sign (iteratedDeriv m (displacement T A B) r / (m.factorial : ℝ))

/-! ## Definition 1.1 and the coefficient space -/

/-- The real linear span of the restrictions of a family to I. -/
def spanOn {d : ℕ} (I : Set ℝ) (F : Fin d → ℝ → ℝ) : Submodule ℝ (I → ℝ) :=
  Submodule.span ℝ (range fun i => I.domRestrict (F i))

/-- Any finite selection of distinct zeros with certified multiplicities has weight at most j.
Weights through j+1 suffice even for flat zeros. The zeroth derivative is the value. -/
def ZeroBound (I : Set ℝ) (j : ℕ) (g : ℝ → ℝ) : Prop :=
  ∀ s : Finset ℝ, (↑s : Set ℝ) ⊆ I → ∀ w : ℝ → ℕ,
    (∀ t ∈ s, 1 ≤ w t ∧ w t ≤ j + 1 ∧ ∀ q < w t, iteratedDerivWithin q g I t = 0) →
    ∑ t ∈ s, w t ≤ j

/-- Extended Chebyshev on I, either [0,T) or [0,T]. Independence and nonzeroness are
tested on I itself. In both conventions the generators are continuous up to T. -/
def ET {d : ℕ} (T : ℝ) (I : Set ℝ) (F : Fin d → ℝ → ℝ) : Prop :=
  0 < d ∧ (∀ i, ContinuousOn (F i) (Icc 0 T) ∧ ContDiffOn ℝ (↑(d - 1) : ℕ∞ω) (F i) I) ∧
  LinearIndependent ℝ (fun i => I.domRestrict (F i)) ∧
  ∀ g : ℝ → ℝ, I.domRestrict g ∈ spanOn I F → I.domRestrict g ≠ 0 → ZeroBound I (d - 1) g

/-- Extended complete Chebyshev with the paper's positive first generator convention.
Every nonempty prefix of length j+1 is tested, so its bound is j. -/
def ECT {d : ℕ} (T : ℝ) (I : Set ℝ) (F : Fin d → ℝ → ℝ) : Prop :=
  ET T I F ∧ (∃ i : Fin d, i.val = 0 ∧ ∀ t ∈ Icc 0 T, 0 < F i t) ∧
  ∀ j : Fin d, ET T I (fun i : Fin (j.val + 1) => F (Fin.castLE j.isLt i))

/-- The ordered four generators. -/
def four (f : ℝ → ℝ) : Fin 4 → ℝ → ℝ := ![fun _t => 1, id, fun t => t ^ 2, f]

/-- Smoothness through both endpoints, the closed-interval ECT condition and common span. -/
def FourSpace (T : ℝ) (f A B : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Icc 0 T) ∧ ContDiffOn ℝ ∞ A (Icc 0 T) ∧ ContDiffOn ℝ ∞ B (Icc 0 T) ∧
  ECT T (Icc 0 T) (four f) ∧
  (Icc 0 T).domRestrict A ∈ spanOn (Icc 0 T) (four f) ∧
  (Icc 0 T).domRestrict B ∈ spanOn (Icc 0 T) (four f)

/-- An affine time coefficient on the full interval. -/
def AffineOnTime (T : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ t ∈ Icc 0 T, g t = a * t + b

/-- An interior zero with a genuine, nonzero derivative. -/
def SimpleInterior (T : ℝ) (g : ℝ → ℝ) (t : ℝ) : Prop :=
  t ∈ Ioo 0 T ∧ g t = 0 ∧ ∃ v : ℝ, v ≠ 0 ∧ HasDerivAt g v t

/-- AB' − A'B. At either endpoint the derivatives are taken within the time interval. -/
def wronskian (T : ℝ) (A B : ℝ → ℝ) (t : ℝ) : ℝ :=
  A t * derivWithin B (Icc 0 T) t - derivWithin A (Icc 0 T) t * B t

/-- The common geometry in A (when N ≥ 1) and C, with no other W zero even at 0 or T. -/
def Geometry (T : ℝ) (A B : ℝ → ℝ) : Prop :=
  StrictMonoOn A (Icc 0 T) ∧ StrictMonoOn B (Icc 0 T) ∧
  (∃ a b, SimpleInterior T A a ∧ SimpleInterior T B b ∧ a ≠ b) ∧
  ∃ t, SimpleInterior T (wronskian T A B) t ∧
    ∀ u ∈ Icc 0 T, wronskian T A B u = 0 → u = t

/-- In the real span of the two coefficients every nonzero member changes sign,
and one member has three distinct simple interior zeros. -/
def SignChanges (T : ℝ) (A B : ℝ → ℝ) : Prop :=
  (∀ a b : ℝ, let g := fun t => a * A t + b * B t
    (∃ t ∈ Icc 0 T, g t ≠ 0) → (∃ t ∈ Icc 0 T, g t < 0) ∧ (∃ t ∈ Icc 0 T, 0 < g t)) ∧
  ∃ a b : ℝ, ∃ t : Fin 3 → ℝ, Function.Injective t ∧
    ∀ i, SimpleInterior T (fun u => a * A u + b * B u) (t i)

/-! ## Finite prescriptions -/

/-- Admissible input for A and Corollary 3.3. The list may be empty or in any order. -/
def Prescription {k : ℕ} (r : Fin k → ℝ) (m₀ : ℕ) (m : Fin k → ℕ) : Prop :=
  Function.Injective r ∧ (∀ i, r i ≠ 0) ∧ 2 ≤ m₀ ∧ ∀ i, 1 ≤ m i

/-- Exhaustion of the actual closed set and the orders there, counting zero separately. -/
def Realizes {k : ℕ} (T : ℝ) (A B : ℝ → ℝ) (r : Fin k → ℝ) (m₀ : ℕ) (m : Fin k → ℕ) : Prop :=
  ReturnFacts T A B ∧ closed T A B = insert 0 (range r) ∧
  AtOrder T A B 0 m₀ ∧ ∀ i, Cycle T A B (r i) (m i)

/-- Real polynomial evaluated as a time function. -/
def evalTime (f : Polynomial ℝ) (t : ℝ) : ℝ := f.eval t

/-- A d-dimensional polynomial space on [0,T] specified by a basis with first polynomial 1.
The dimension is computed on the submodule of restricted functions. -/
def PolynomialSpace (T : ℝ) (d : ℕ) (A B : ℝ → ℝ) : Prop :=
  ∃ P : Fin d → Polynomial ℝ, (∃ i, i.val = 0 ∧ P i = 1) ∧
    ECT T (Icc 0 T) (fun i => evalTime (P i)) ∧
    let V := spanOn (Icc 0 T) (fun i => evalTime (P i))
    Module.finrank ℝ V = d ∧ (Icc 0 T).domRestrict A ∈ V ∧ (Icc 0 T).domRestrict B ∈ V

/-- Both signs, used independently for sides and Taylor data. -/
abbrev Sign := {s : ℝ // s = -1 ∨ s = 1}

/-! ## Principal results -/

/-- Theorem A (p. 2). The degree bound always holds. All optional features are simultaneous. -/
theorem theoremA :
    ∀ (T : ℝ), 0 < T → ∀ (k : ℕ) (r : Fin k → ℝ) (m₀ : ℕ) (m : Fin k → ℕ),
    Prescription r m₀ m →
    let N := m₀ - 2 + ∑ i, m i
    ∃ (f : Polynomial ℝ) (A B : ℝ → ℝ),
      f.natDegree ≤ max 3 (2 * N - 2) ∧ FourSpace T (evalTime f) A B ∧
      Realizes T A B r m₀ m ∧
      (1 ≤ N → Geometry T A B ∧ AffineOnTime T B ∧ SignChanges T A B) := by
  sorry

/-- Theorem B (p. 3). One equation for both sides and every index. Other cycles may intervene. -/
theorem theoremB :
    ∀ (T : ℝ), 0 < T → ∀ (M : ℕ), 2 ≤ M →
    ∀ (k : Sign → ℕ → ℕ) (s : Sign → ℕ → Sign), (∀ θ n, 1 ≤ k θ n) →
    ∃ (f A B : ℝ → ℝ) (a b : ℝ),
      FourSpace T f A B ∧ ReturnFacts T A B ∧
      a < 0 ∧ 0 < b ∧ domain T A B = Ioo a b ∧ AtOrder T A B 0 M ∧
      ∀ θ : Sign, ∃ r : ℕ → ℝ,
        StrictMono (fun n => θ.val * r n) ∧
        Tendsto r atTop (𝓝 (if θ.val = 1 then b else a)) ∧
        ∀ n, 0 < θ.val * r n ∧ Cycle T A B (r n) (k θ n) ∧
          leadingSign T A B (r n) (k θ n) = (s θ n).val := by
  sorry

/-- Theorem C (p. 3). The analytic time interval excludes T. The closed list is exhaustive.
The exponent includes the order at the current index. -/
theorem theoremC :
    ∀ (T : ℝ), 0 < T → ∀ (k : ℕ → ℕ) (L : ℕ → ℝ), (∀ n, 1 ≤ k n) → (∀ n, 0 < L n) →
    ∃ (f A B : ℝ → ℝ) (r : ℕ → ℝ),
      FourSpace T f A B ∧
      AnalyticOn ℝ f (Ico 0 T) ∧ AnalyticOn ℝ A (Ico 0 T) ∧ AnalyticOn ℝ B (Ico 0 T) ∧
      Geometry T A B ∧ AffineOnTime T A ∧ ReturnFacts T A B ∧ domain T A B = univ ∧
      AtOrder T A B 0 2 ∧ closed T A B = insert 0 (range r) ∧
      StrictMono r ∧ Tendsto r atTop atTop ∧
      ∀ n, L n < r n ∧ Cycle T A B (r n) (k n) ∧
        leadingSign T A B (r n) (k n) = (-1 : ℝ) ^ (∑ j ∈ Finset.range (n + 1), k j) := by
  sorry

/-- Corollary 3.3 (pp. 7–8). Both full finite realization and the absence of a dimension-only
bound. The polynomial space may depend on the data or on the proposed bound K. -/
theorem corollary33 :
    ∀ (T : ℝ), 0 < T → ∀ (d : ℕ), 4 ≤ d →
    (∀ (k : ℕ) (r : Fin k → ℝ) (m₀ : ℕ) (m : Fin k → ℕ),
      Prescription r m₀ m → ∃ A B, PolynomialSpace T d A B ∧ Realizes T A B r m₀ m) ∧
    (∀ K : ℕ, ∃ (A B : ℝ → ℝ) (r : Fin (K + 1) → ℝ),
      PolynomialSpace T d A B ∧ ReturnFacts T A B ∧
      Function.Injective r ∧ ∀ i, Cycle T A B (r i) 1) := by
  sorry

end
end AbelChebyshev
end
