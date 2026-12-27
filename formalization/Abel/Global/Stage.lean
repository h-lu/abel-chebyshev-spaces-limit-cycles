module

public import Abel.Global.Plot

/-!
# The invariant at a finite stage

The old ordinary jets and the first m even Taylor coefficients at
positive infinity are independent local analytic coordinates. Agreement
of the two time ends is required on the whole parameter neighborhood.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Inward Intercept Smooth

def lower (b : Coeff) (t : ℝ) := -b.1 (t-1)
def upper (b : Coeff) (t : ℝ) := b.1 (1-t)

theorem lower_fits (b : Coeff) : Fits (lower b) (left (arc b)) := fun _ => rfl
theorem upper_fits (b : Coeff) : Fits (upper b) (right (arc b)) := fun _ => rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K U : Set ℂ} {p : E} {G : E → Coeff} {n : ℕ}

theorem Plot.lower_reg (h : Plot K G p) :
    ContDiffAt ℝ ω (Function.uncurry (lower ∘ G)) (p,0) :=
  ((h.time (0-1)).comp (f:=fun z : E × ℝ => (z.1,z.2-1)) (p,0) (by fun_prop)).neg

theorem Plot.upper_reg (h : Plot K G p) :
    ContDiffAt ℝ ω (Function.uncurry (upper ∘ G)) (p,0) :=
  (h.time (1-0)).comp (f:=fun z : E × ℝ => (z.1,1-z.2)) (p,0) (by fun_prop)

theorem Plot.ends (h : Plot K G p) (ht : Tiny (arc (G p))) :
    Ends (lower ∘ G) (upper ∘ G) (arc ∘ G) p :=
  ⟨h.lower_reg.analyticAt,h.upper_reg.analyticAt,h.reg.analyticAt,
    (h.reg.continuousAt.eventually ht).mono fun _ hv => ⟨hv,lower_fits _,upper_fits _⟩⟩

structure Matched (K : Set ℂ) (n : ℕ) (G : E → Coeff) (p : E) : Prop where
  plot : Plot K G p
  tiny : Tiny (arc (G p))
  same : ∀ᶠ q in 𝓝 p, Same n (lower (G q)) (upper (G q))

namespace Matched
variable (h : Matched K n G p)
include h

theorem near : ∀ᶠ q in 𝓝 p, Matched K n G q :=
  (h.plot.near.and ((h.plot.reg.continuousAt.eventually h.tiny.near).and
    h.same.eventually_nhds)).mono fun _ hv => ⟨hv.1,hv.2.1,hv.2.2⟩

theorem ends : Ends (lower ∘ G) (upper ∘ G) (arc ∘ G) p := h.plot.ends h.tiny

theorem prep : Prepared n (arc (G p)) :=
  ⟨h.tiny.small,_,_,lower_fits _,upper_fits _,h.same.self_of_nhds⟩

theorem comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {q : F}
    {g : F → E} (hg : ContDiffAt ℝ ω g q) (he : g q = p) :
    Matched K n (G ∘ g) q := by
  subst p
  exact ⟨h.plot.comp hg,h.tiny,hg.continuousAt.eventually h.same⟩

end Matched

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Sites} {O : Line → Y} {m : ℕ} {A : Args Y m → Coeff}

def readings (O : Line → Y) (m : ℕ) (β : Line) : Args Y m :=
  (O β, fun i => row i.val β)

theorem readings_reg [CompleteSpace E] (ho : Observe S O) (h : Matched K n G p) (m : ℕ) :
    ContDiffAt ℝ ω (readings O m ∘ arc ∘ G) p :=
  ((ho.reg _ h.tiny).comp (f:=arc ∘ G) p h.plot.reg).prodMk (h.ends.row_family _)

structure Chart (K : Set ℂ) (S : Sites) (n : ℕ)
    (O : Line → Y) (G : Args Y m → Coeff) : Prop where
  le : m+2 ≤ n
  obs : Observe S O
  family : Matched K n G 0
  free : ∀ᶠ q in 𝓝 0, readings O m (arc (G q)) = q
  window : Window S (arc (G 0)) 0
  leading : row m (arc (G 0)) ≠ 0

namespace Chart

variable (h : Chart K S n O A)
include h
theorem ordinary : ∀ᶠ q in 𝓝 0, O (arc (A q)) = q.1 :=
  h.free.mono fun _ he => congrArg Prod.fst he

theorem rows : ∀ᶠ q in 𝓝 0, ∀ i : Fin m, row i.val (arc (A q)) = q.2 i :=
  h.free.mono fun _ he => congrFun (congrArg Prod.snd he)

theorem zeros : ∀ i < m, row i (arc (A 0)) = 0 :=
  fun i hi => h.rows.self_of_nhds ⟨i,hi⟩

theorem same_ends : ∀ᶠ q in 𝓝 0, Prepared n (arc (A q)) :=
  h.family.near.mono fun _ hv => hv.prep

theorem free_end [CompleteSpace Y] : ∃ U, FreeEnd (arc ∘ A) U n := by
  obtain ⟨U,hu⟩ := h.family.ends.trace
  exact ⟨U,hu,by have := h.le; omega,h.same_ends,h.rows⟩

def expansion [CompleteSpace Y] (h : Chart K S n O A) : Expansion (arc ∘ A) :=
  h.free_end.choose_spec.expand

theorem enlarge : ∃ U, ComplexDomain K U ∧ ∀ V ⊆ U, Chart V S n O A := by
  obtain ⟨U,hu,hh⟩ := h.family.plot
  exact ⟨U,hu,fun V hv => {h with family :=
    {h.family with plot := ⟨U,⟨hu.1,hv,hu.2.2⟩,hh⟩}}⟩

end Chart

structure Stage (K : Set ℂ) (S : Sites) (m : ℕ) where
  Y : Type
  [add : NormedAddCommGroup Y]
  [mod : NormedSpace ℝ Y]
  [complete : CompleteSpace Y]
  O : Line → Y
  n : ℕ
  G : Args Y m → Coeff
  chart : Chart K S n O G

attribute [local instance] Stage.add Stage.mod Stage.complete

namespace Stage

variable (P : Stage K S m)

def base : Coeff := P.G 0

theorem nice : Nice K P.base := P.chart.family.plot.nice

theorem window : Window S (arc P.base) 0 := P.chart.window

theorem high (hm : 0 < m) : contrast (arc P.base) high = 0 :=
  P.chart.family.prep.high.mp (P.chart.zeros 0 hm)

theorem enlarge : ∃ U, ComplexDomain K U ∧
    ∀ V ⊆ U, ∃ Q : Stage V S m, Q.base = P.base := by
  obtain ⟨U,hu,he⟩ := P.chart.enlarge
  exact ⟨U,hu,fun V hv => ⟨⟨P.Y,P.O,P.n,P.G,he V hv⟩,rfl⟩⟩

end Stage
end AbelChebyshev.Global
end
