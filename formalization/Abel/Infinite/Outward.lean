module

public import Abel.Segment
public import Abel.Smooth.Scaling
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The oriented halves of the bounded-domain construction

In outward time s the equation is x' = −(a s + g(s))x³ − b x².
Positive and negative solutions use different powers at infinity.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc

def a : ℝ := Real.sqrt 2
def b : ℝ := a-1

theorem a_sq : a^2 = 2 := Real.sq_sqrt (by norm_num)
theorem a_gt : 1 < a := by nlinarith [a_sq,show 0 ≤ a from Real.sqrt_nonneg 2]
theorem a_pos : 0 < a := zero_lt_one.trans a_gt
theorem b_pos : 0 < b := sub_pos.mpr a_gt

/-- The boolean labels are true for the positive branch. -/
def sign (i : Bool) : ℝ := if i then 1 else -1
def α (i : Bool) : ℝ := if i then a else 1
def β (i : Bool) : ℝ := if i then 1 else a
def q (i : Bool) : ℝ := β i / α i
def exponent (i : Bool) : ℝ := 1 + q i
def weight (i : Bool) (n : ℕ) : ℝ := exponent i * ((n:ℝ)-1)

variable (i : Bool)

@[simp] theorem sign_sq : sign i ^ 2 = 1 := by cases i <;> norm_num [sign]
@[simp] theorem sign_mul : sign i * sign i = 1 := by rw [← sq,sign_sq]
theorem sign_ne : sign i ≠ 0 := by cases i <;> norm_num [sign]
theorem α_pos : 0 < α i := by cases i <;> simp [α,a_pos]
theorem β_pos : 0 < β i := by cases i <;> simp [β,a_pos]
theorem q_pos : 0 < q i := div_pos (β_pos _) (α_pos _)
theorem exponent_gt : 1 < exponent i := lt_add_of_pos_right _ (q_pos _)
theorem exponent_pos : 0 < exponent i := zero_lt_one.trans (exponent_gt _)
theorem q_mul : q i * α i = β i := div_mul_cancel₀ _ (α_pos _).ne'
theorem q_ne : q i ≠ 1 := by
  intro he
  have h := q_mul i
  rw [he,one_mul] at h
  cases i <;> simp [α,β] at h <;> linarith [a_gt]
theorem α_mul_β : α i * β i = a := by cases i <;> simp [α,β]
theorem α_sub_β : α i - β i = sign i * b := by
  cases i <;> simp [α,β,sign,b]

def A (g : C(ℝ,ℝ)) : C(ℝ,ℝ) := ⟨fun t => -(a*t + g t),by fun_prop⟩
def B : C(ℝ,ℝ) := ⟨fun _ => -b,continuous_const⟩

@[simp] theorem A_apply (g : C(ℝ,ℝ)) (s : ℝ) : A g s = -(a*s + g s) := rfl
@[simp] theorem B_apply (s : ℝ) : B s = -b := rfl

def Good (g : C(ℝ,ℝ)) := ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 ≤ t → d*t ≤ a*t + g t

theorem base_good : Good 0 := ⟨a,a_pos,fun _ _ => by simp⟩

def out (g : C(ℝ,ℝ)) (l r : ℝ) := endpoint (block l r (A g)) (block l r B)
def final (g : C(ℝ,ℝ)) := out g 0 1

variable {g : C(ℝ,ℝ)} {l r x y : ℝ}

theorem Good.existsOn (hg : Good g) (hl : 0 ≤ l) (hr : l < r) (x : ℝ) :
    ExistsOn one_pos (x,block l r (A g),block l r B) := by
  obtain ⟨d,hd,hg⟩ := hg
  have h := sub_pos.mpr hr
  apply damped _ _ (show 0 < d*(r-l)^2 by positivity)
  intro t
  rw [block_apply,A_apply]
  have ht := add_nonneg hl (mul_nonneg h.le t.property.1)
  have hh := mul_le_mul_of_nonneg_left (hg _ ht) h.le
  linarith [mul_nonneg h.le (mul_nonneg hd.le hl)]

theorem Good.connects (hg : Good g) (hl : 0 ≤ l) (hr : l < r) (x : ℝ) :
    Connects (A g) B l r x (out g l r x) :=
  (Connects.iff_block hr).mpr ⟨hg.existsOn hl hr x,rfl⟩

theorem Good.analytic (hg : Good g) (hl : 0 ≤ l) (hr : l < r) (x : ℝ) :
    AnalyticAt ℝ (out g l r) x :=
  ((endpoint_regular (hg.existsOn hl hr x)).comp
    (f:=fun y => (y,block l r (A g),block l r B)) x (by fun_prop)).analyticAt

theorem Good.deriv_pos (hg : Good g) (hl : 0 ≤ l) (hr : l < r) (x : ℝ) :
    0 < deriv (out g l r) x := endpoint_pos (hg.existsOn hl hr x)

theorem Good.mono (hg : Good g) (hl : 0 ≤ l) (hr : l < r) : StrictMono (out g l r) :=
  strictMono_of_deriv_pos (hg.deriv_pos hl hr)

theorem Good.zero (_hg : Good g) (_hl : 0 ≤ l) (_hr : l < r) : out g l r 0 = 0 := by
  have hz := ivp_zero one_pos (block l r (A g)) (block l r B)
  rw [out,endpoint,hz.flow_eq]; rfl

theorem Good.final_analytic (hg : Good g) (x : ℝ) : AnalyticAt ℝ (final g) x :=
  hg.analytic le_rfl zero_lt_one x

theorem Good.final_pos (hg : Good g) (x : ℝ) : 0 < deriv (final g) x :=
  hg.deriv_pos le_rfl zero_lt_one x

theorem Good.final_mono (hg : Good g) : StrictMono (final g) :=
  hg.mono le_rfl zero_lt_one

theorem Good.final_zero (hg : Good g) : final g 0 = 0 := hg.zero le_rfl zero_lt_one

theorem Good.split (hg : Good g) {d : ℝ} (hl : 0 ≤ l) (hd : l < d) (hr : d < r) (x : ℝ) :
    out g l r x = out g d r (out g l d x) :=
  (hg.connects hl (hd.trans hr) x).unique
    ((hg.connects hl hd x).trans (hg.connects (hl.trans hd.le) hr _) hd.le hr.le)
    (hd.trans hr)

theorem out_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E} {G : E → C(ℝ,ℝ)} {X : E → ℝ} {m : ℕ∞ω}
    (hg : Good (G p)) (hl : 0 ≤ l) (hr : l < r)
    (hc : ContDiffAt ℝ m (fun v => block l r (G v)) p)
    (hx : ContDiffAt ℝ m X p) : ContDiffAt ℝ m (fun v => out (G v) l r (X v)) p := by
  have eq (z : C(ℝ,ℝ)) : block l r (A z) = block l r (A 0) - block l r z := by
    ext t
    simp
    ring
  have ha : ContDiffAt ℝ m (fun v => block l r (A (G v))) p := by
    rw [show (fun v => block l r (A (G v))) = (fun v => block l r (A 0) - block l r (G v)) from funext fun v => eq _]
    exact contDiffAt_const.sub hc
  exact ((endpoint_regular (hg.existsOn hl hr (X p))).of_le (m:=m) le_top).comp
    (f:=fun v => (X v,block l r (A (G v)),block l r B)) p
    (hx.prodMk (ha.prodMk contDiffAt_const))

end AbelChebyshev.Infinite
end
