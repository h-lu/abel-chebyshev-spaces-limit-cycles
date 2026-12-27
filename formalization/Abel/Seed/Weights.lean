module

public import Abel.Seed.Sign
public import Abel.Smooth.Mixed
public import Abel.Smooth.Profile

/-!
# Six polynomial variations of the odd coefficient
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Arc Inward Intercept Smooth

abbrev Weight := Fin 6 → ℝ
abbrev Ctrl := Fin 5 → ℝ
abbrev Point := ℝ × Weight

def unit (i : Fin 6) : Weight := Pi.single i 1
def last := unit (Fin.last 5)

def combine {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Fin n → E) : (Fin n → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i).smulRight (b i)

theorem combine_eq {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Fin n → E) (u : Fin n → ℝ) :
    combine b u = ∑ i, u i • b i := by simp [combine]

theorem combine_unit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Fin 6 → E) (i : Fin 6) : combine b (unit i) = b i := by
  rw [combine_eq,Finset.sum_eq_single i]
  · simp [unit]
  · intro j _ hj; simp [unit,Pi.single_eq_of_ne hj]
  · simp

def push : Ctrl →L[ℝ] Weight := combine fun i => unit i.castSucc

theorem push_eq (u : Ctrl) : push u = ∑ i : Fin 5, u i • unit i.castSucc := combine_eq _ _

def evenArc : Weight →L[ℝ] Arc 1 := combine (fun i => P i.val)
def evenTerm (v : Weight) (x : ℝ) := ∑ i, v i * p i.val x

@[fun_prop] theorem evenTerm_cont (v : Weight) : Continuous (evenTerm v) := by
  unfold evenTerm; fun_prop

theorem evenArc_apply (v : Weight) (t : Time) : evenArc v t = evenTerm v (1-t.val) := by
  simp [evenArc,combine_eq,ContinuousMap.sum_apply,evenTerm]

theorem evenArc_unit (i : Fin 6) : evenArc (unit i) = P i.val := combine_unit _ _

theorem evenTerm_unit (i : Fin 6) (x : ℝ) : evenTerm (unit i) x = p i.val x := by
  rw [evenTerm,Finset.sum_eq_single i]
  · simp [unit]
  · intro j _ hj; simp [unit,Pi.single_eq_of_ne hj]
  · simp

theorem reflection (v : Weight) (x : ℝ) : evenTerm v (-x) = evenTerm v x := by simp [evenTerm]

def profile (w : Point) : Profile :=
  ⟨fun u => w.1 * odd u + evenTerm w.2 u,by unfold odd; fun_prop⟩

def line (w : Point) := restrict (profile w)
def lhs (w : Point) (t : ℝ) := w.1 * odd (1-t) - evenTerm w.2 (1-t)
def rhs (w : Point) (t : ℝ) := w.1 * odd (1-t) + evenTerm w.2 (1-t)

theorem left_eq (w : Point) : left (line w) = w.1 • G - evenArc w.2 := by
  ext t
  simp only [line,left_apply,restrict_val,profile,ContinuousMap.coe_mk,L,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,smul_eq_mul,G_apply,evenArc_apply]
  rw [show t.val-1 = -(1-t.val) by ring,reflection,odd,odd]
  ring

theorem right_eq (w : Point) : right (line w) = w.1 • G + evenArc w.2 := by
  ext t
  simp only [line,right_apply,restrict_val,profile,ContinuousMap.coe_mk,R,ContinuousMap.add_apply,
    ContinuousMap.smul_apply,smul_eq_mul,G_apply,evenArc_apply]

theorem lhs_fits (w : Point) : Fits (lhs w) (left (line w)) := by
  intro t
  simp only [left_eq,ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,
    G_apply,evenArc_apply,lhs]

theorem rhs_fits (w : Point) : Fits (rhs w) (right (line w)) := by
  intro t
  simp only [right_eq,ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,
    G_apply,evenArc_apply,rhs]

@[simp] theorem line_zero : line 0 = 0 := by
  ext x; simp [line,profile,evenTerm]

def oddLine : Line := ⟨fun t => odd t.val,by unfold odd; fun_prop⟩
def evenLine (j : ℕ) : Line := ⟨fun t => p j t.val,by fun_prop⟩

theorem line_eq (w : Point) : line w = w.1 • oddLine + combine (fun i => evenLine i.val) w.2 := by
  ext x
  simp [line,profile,evenTerm,oddLine,evenLine,combine_eq,ContinuousMap.sum_apply]

@[fun_prop] theorem line_reg : ContDiff ℝ ω line := by
  rw [funext line_eq]
  fun_prop

theorem poly_smooth (k j : ℕ) : ContDiff ℝ ω (poly k j) :=
  contDiff_iff_contDiffAt.mpr fun t => (poly_reg k j t).contDiffAt

@[fun_prop] theorem p_smooth (j : ℕ) : ContDiff ℝ ω (p j) :=
  contDiff_iff_contDiffAt.mpr fun t => (p_reg j t).contDiffAt

theorem even_reg : ContDiff ℝ ω (Function.uncurry evenTerm) := by
  unfold Function.uncurry evenTerm
  fun_prop

theorem profile_reg : ContDiff ℝ ω (fun z : Point × ℝ => profile z.1 z.2) := by
  simp only [profile,ContinuousMap.coe_mk,evenTerm,odd]
  fun_prop

theorem lhs_reg : ContDiff ℝ ω (Function.uncurry lhs) := by
  unfold Function.uncurry lhs odd evenTerm; fun_prop
theorem rhs_reg : ContDiff ℝ ω (Function.uncurry rhs) := by
  unfold Function.uncurry rhs odd evenTerm; fun_prop

theorem same (w : Point) : Same 8 (lhs w) (rhs w) := by
  have h := regular_slice (lhs_reg.contDiffAt (x:=(w,0)))
  have k := regular_slice (rhs_reg.contDiffAt (x:=(w,0)))
  rw [Same.iff_order h k,natCast_le_analyticOrderAt (h.sub k)]
  let u := fun t => (-2:ℝ)*(2-t)^8 * ∑ i, w.2 i * poly 0 i.val (s t)
  have hu : ContDiff ℝ ω u := by
    unfold u s
    have ha := poly_smooth
    fun_prop
  refine ⟨u,hu.contDiffAt.analyticAt,Eventually.of_forall fun t => ?_⟩
  have he : evenTerm w.2 (1-t) = s t^8 * ∑ i, w.2 i * poly 0 i.val (s t) := by
    rw [Finset.mul_sum,evenTerm]
    apply Finset.sum_congr rfl
    intro i _
    unfold p s; ring
  simp only [Pi.sub_apply,lhs,rhs,u,smul_eq_mul,sub_zero,he,show s t = t*(2-t) by unfold s; ring]
  ring

theorem small : ∀ᶠ w in 𝓝 (0:Point), Small (line w) :=
  (show Tendsto line (𝓝 0) (𝓝 0) by simpa using line_reg.continuous.tendsto 0).eventually small_near

theorem prepared : ∀ᶠ w in 𝓝 (0:Point), Prepared 8 (line w) :=
  small.mono fun w h => ⟨h,_,_,lhs_fits w,rhs_fits w,same w⟩

theorem ends : Ends lhs rhs line 0 :=
  ⟨lhs_reg.contDiffAt.analyticAt,rhs_reg.contDiffAt.analyticAt,line_reg.contDiffAt.analyticAt,
    small.mono fun w h => ⟨h,lhs_fits w,rhs_fits w⟩⟩

def difference := ends.trace.choose
theorem chart : Trace (fun w => Inward.D (line w)) difference 0 := ends.trace.choose_spec

end AbelChebyshev.Seed
end
