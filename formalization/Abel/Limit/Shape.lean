module

public import Abel.Limit.Convergence

/-!
# A single tolerance preserving the coefficient geometry

Uniformity at the determinant zeros uses the implication in Shape.
Near every other point the determinant itself stays nonzero.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Inward

def data (f : ℝ → ℝ) (x : ℝ) : Vec 4 := fun j => iteratedDeriv j.val f x

def det (x : ℝ) (v : Vec 4) := x*v 1-v 0

def good (x : ℝ) (v : Vec 4) :=
  0 < v 1 ∧ 0 < v 3 ∧ (det x v = 0 → 0 < x*v 2)

def sides (v w : Vec 4) :=
  v 0 < 0 ∧ 0 < w 0 ∧ det (-1) v < 0 ∧ 0 < det 1 w

variable {f g : ℝ → ℝ}

@[simp] theorem data_zero (f : ℝ → ℝ) (x : ℝ) : data f x 0 = f x := rfl

@[simp] theorem data_one (f : ℝ → ℝ) (x : ℝ) : data f x 1 = deriv f x := by
  exact congrFun (iteratedDeriv_one (f:=f)) x

@[simp] theorem det_data (f : ℝ → ℝ) (x : ℝ) : det x (data f x) = turn f x := by
  rw [det,data_zero,data_one,turn]

theorem shape_iff : Shape f ↔
    (∀ x ∈ Icc (-1:ℝ) 1, good x (data f x)) ∧ sides (data f (-1)) (data f 1) := by
  simp only [good,sides,data_one,det_data,data_zero]
  constructor
  · exact fun h => ⟨fun x hx => ⟨h.first x hx,h.third x hx,h.simple x hx⟩,
      h.left,h.right,h.neg,h.pos⟩
  exact fun h => ⟨fun x hx => (h.1 x hx).1,fun x hx => (h.1 x hx).2.1,h.2.1,h.2.2.1,
    h.2.2.2.1,h.2.2.2.2,fun x hx => (h.1 x hx).2.2⟩

theorem good_near {x : ℝ} {v : Vec 4} (h : good x v) :
    ∀ᶠ z : ℝ × Vec 4 in 𝓝 (x,v), good z.1 z.2 := by
  have h₁ : ContinuousAt (fun z : ℝ × Vec 4 => z.2 1) (x,v) := by fun_prop
  have h₃ : ContinuousAt (fun z : ℝ × Vec 4 => z.2 3) (x,v) := by fun_prop
  have hs : ∀ᶠ z : ℝ × Vec 4 in 𝓝 (x,v), det z.1 z.2 = 0 → 0 < z.1*z.2 2 := by
    by_cases e : det x v = 0
    · have hc : ContinuousAt (fun z : ℝ × Vec 4 => z.1*z.2 2) (x,v) := by fun_prop
      exact (hc.eventually (lt_mem_nhds (h.2.2 e))).mono fun _ h _ => h
    have hc : ContinuousAt (Function.uncurry det) (x,v) := by unfold Function.uncurry det; fun_prop
    exact (hc.eventually_ne e).mono fun _ h he => (h he).elim
  exact (h₁.eventually (lt_mem_nhds h.1)).and ((h₃.eventually (lt_mem_nhds h.2.1)).and hs)

theorem sides_near {v w : Vec 4} (h : sides v w) :
    ∀ᶠ z : Vec 4 × Vec 4 in 𝓝 (0,0), sides (v+z.1) (w+z.2) := by
  have h₁ : ContinuousAt (fun z : Vec 4 × Vec 4 => (v+z.1) 0) (0,0) := by fun_prop
  have h₂ : ContinuousAt (fun z : Vec 4 × Vec 4 => (w+z.2) 0) (0,0) := by fun_prop
  have h₃ : ContinuousAt (fun z : Vec 4 × Vec 4 => det (-1) (v+z.1)) (0,0) := by unfold det; fun_prop
  have h₄ : ContinuousAt (fun z : Vec 4 × Vec 4 => det 1 (w+z.2)) (0,0) := by unfold det; fun_prop
  have hs : sides (v+0) (w+0) := by simpa
  exact (h₁.eventually (gt_mem_nhds hs.1)).and ((h₂.eventually (lt_mem_nhds hs.2.1)).and
    ((h₃.eventually (gt_mem_nhds hs.2.2.1)).and (h₄.eventually (lt_mem_nhds hs.2.2.2))))

theorem shape_tolerance (hf : ContDiff ℝ ω f) (hs : Shape f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ → ℝ, (∀ j ≤ 3, ∀ x ∈ Icc (-1:ℝ) 1,
      dist (iteratedDeriv j g x) (iteratedDeriv j f x) ≤ δ) → Shape g := by
  obtain ⟨h,h₀⟩ := shape_iff.mp hs
  have hc : Continuous (data f) := continuous_pi fun i => hf.continuous_iteratedDeriv i.val (by simp)
  have hu : ∀ᶠ v : Vec 4 in 𝓝 0, ∀ x ∈ Icc (-1:ℝ) 1, good x (data f x+v) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x hx
    have ht : Tendsto (fun z : Vec 4 × ℝ => (z.2,data f z.2+z.1)) (𝓝 (0,x)) (𝓝 (x,data f x)) := by
      simpa using (show Continuous (fun z : Vec 4 × ℝ => (z.2,data f z.2+z.1)) by fun_prop).tendsto (0,x)
    exact ht.eventually (good_near (h x hx))
  obtain ⟨U,hU,V,hV,hv⟩ := mem_nhds_prod_iff.mp (sides_near h₀)
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp (hu.and (Eventually.and hU hV))
  refine ⟨ε/2,half_pos he,fun g hg => shape_iff.mpr ?_⟩
  have hp (x) (hx : x ∈ Icc (-1:ℝ) 1) : data g x - data f x ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right,← dist_eq_norm,dist_pi_lt_iff he]
    exact fun i => (hg i.val (by omega) x hx).trans_lt (half_lt_self he)
  constructor
  · intro x hx
    simpa only [add_sub_cancel] using (hε (hp x hx)).1 x hx
  have ha := hv (a:=(data g (-1)-data f (-1),data g 1-data f 1))
    ⟨(hε (hp (-1) (by norm_num))).2.1,(hε (hp 1 (by norm_num))).2.2⟩
  simpa only [Set.mem_ofPred_eq,add_sub_cancel] using! ha

end AbelChebyshev.Global
end
