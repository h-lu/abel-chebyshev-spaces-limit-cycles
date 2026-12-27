module

public import Abel.Pulse.Ramp

/-!
# The two local perturbations

The true index denotes the positive test pulse on (1/4,3/4).
The false index denotes the correction of the degree n time jet.
The latter cutoff equals one at the initial endpoint.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Pulse
open Global

def rate (i : Bool) : ℝ := if i then 4 else 2
def shift (i : Bool) : ℝ := if i then 2 else 0
def power (n : ℕ) (i : Bool) := if i then n+1 else n

def arg (i : Bool) (w : ℝ) := 1-(rate i*w-shift i)^2
def argC (i : Bool) (w : ℂ) := 1-((rate i:ℂ)*w-(shift i:ℂ))^2

def mask (n : ℕ) (i : Bool) (η w : ℝ) := ramp n η (arg i w) / ramp n η 1
def maskC (n : ℕ) (i : Bool) (η : ℝ) (w : ℂ) :=
  rampC n η (argC i w) / ↑(ramp n η 1)

def template (n : ℕ) (i : Bool) (η w : ℝ) := mask n i η w * w^(power n i)
def templateC (n : ℕ) (i : Bool) (η : ℝ) (w : ℂ) := maskC n i η w * w^(power n i)

variable {w η : ℝ} {z : ℂ}

theorem ramp_one_reg (n : ℕ) : ContDiff ℝ ω (fun η => ramp n η 1) :=
  contDiff_iff_contDiffAt.mpr fun η =>
    (ramp_reg n (x:=1) (η:=η) (by positivity)).comp (f:=fun t => (t,1)) η (by fun_prop)

theorem mask_smooth (n : ℕ) (i : Bool) : ContDiff ℝ n (Function.uncurry (mask n i)) := by
  have hd := (ramp_one_reg n).comp (f:=Prod.fst (β:=ℝ)) contDiff_fst
  exact ((ramp_smooth n).comp (f:=fun v : ℝ × ℝ => (v.1,arg i v.2)) (by unfold arg; fun_prop)).div
    (hd.of_le (by simp)) fun _ => (ramp_one _ _).ne'

theorem mask_reg (n : ℕ) (i : Bool) (h : arg i w ≠ 0 ∨ η ≠ 0) :
    ContDiffAt ℝ ω (Function.uncurry (mask n i)) (η,w) := by
  have hp : 0 < arg i w ^2 + η^2 := by rcases h with h|h <;> positivity
  have hd := (ramp_one_reg n).comp (f:=Prod.fst (β:=ℝ)) contDiff_fst
  exact ((ramp_reg n hp).comp (f:=fun v : ℝ × ℝ => (v.1,arg i v.2)) (η,w)
    (by unfold arg; fun_prop)).div hd.contDiffAt (ramp_one _ _).ne'

theorem template_smooth (n : ℕ) (i : Bool) :
    ContDiff ℝ n (Function.uncurry (template n i)) :=
  (mask_smooth n i).mul (contDiff_snd.pow _)

theorem template_reg (n : ℕ) (i : Bool) (h : arg i w ≠ 0 ∨ η ≠ 0) :
    ContDiffAt ℝ ω (Function.uncurry (template n i)) (η,w) :=
  (mask_reg n i h).mul (contDiffAt_snd.pow _)

theorem template_cont (n : ℕ) (i : Bool) (η : ℝ) : Continuous (template n i η) :=
  (template_smooth n i).continuous.comp (f:=fun w => (η,w)) (by fun_prop)

theorem outside (i : Bool) (h : w ≤ -1 ∨ 1 ≤ w) : arg i w < 0 := by
  cases i <;> rcases h with h|h <;> simp only [arg,rate,shift,Bool.false_eq_true,ite_true,ite_false] <;>
    nlinarith [sq_nonneg (w-1),sq_nonneg (w+1)]

theorem arg_zero (i : Bool) : arg i 0 ≠ 0 := by cases i <;> norm_num [arg,rate,shift]

theorem template_off (n : ℕ) (i : Bool) (h : w ≤ -1 ∨ 1 ≤ w) :
    template n i 0 w = 0 := by
  rw [template,mask,ramp_zero n (outside i h).le,zero_div,zero_mul]

@[simp] theorem mask_start (n : ℕ) (η : ℝ) : mask n false η 0 = 1 := by
  simp [mask,arg,shift,div_self (ramp_one n η).ne']

theorem pulse_off (n : ℕ) (h : w ≤ 1/4 ∨ 3/4 ≤ w) :
    template n true 0 w = 0 := by
  have he : arg true w ≤ 0 := by
    simp only [arg,rate,shift,ite_true]
    rcases h with h|h <;> nlinarith
  rw [template,mask,ramp_zero n he,zero_div,zero_mul]

theorem pulse_pos (n : ℕ) (h : w ∈ Ioo (1/4:ℝ) (3/4)) :
    0 < template n true 0 w := by
  have he : 0 < arg true w := by
    simp only [arg,rate,shift,ite_true]
    nlinarith [mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
  exact mul_pos (div_pos (ramp_pos _ he) (ramp_one _ _))
    (pow_pos ((show (0:ℝ)<1/4 by norm_num).trans h.1) _)

@[simp] theorem arg_real (i : Bool) (w : ℝ) : argC i w = ↑(arg i w) := by
  simp [argC,arg]

@[simp] theorem template_real (n : ℕ) (i : Bool) (η w : ℝ) :
    templateC n i η w = ↑(template n i η w) := by
  simp [templateC,template,maskC,mask,ramp_real]

theorem templateC_off (n : ℕ) (i : Bool) (hz : (argC i z).re < 0) :
    templateC n i 0 z = 0 := by
  rw [templateC,maskC,rampC_zero n hz,zero_div,zero_mul]

theorem templateC_cont (n : ℕ) (i : Bool) (hz : (argC i z).re < 0) :
    ContinuousAt (Function.uncurry (templateC n i)) (0,z) := by
  have hc := rampC_cont n (to_slit hz.ne 0)
  have hd : ContinuousAt (fun v : ℝ × ℂ => (ramp n v.1 1:ℂ)) (0,z) :=
    (Complex.continuous_ofReal.comp ((ramp_one_reg n).continuous.comp continuous_fst)).continuousAt
  exact ((hc.comp_of_eq (f:=fun v : ℝ × ℂ => (v.1,argC i v.2)) (by unfold argC; fun_prop)
    rfl).div hd (Complex.ofReal_ne_zero.mpr (ramp_one n 0).ne')).mul (continuousAt_snd.pow _)

theorem templateC_diff (n : ℕ) (i : Bool)
    (h : argC i z ^ 2 + (η:ℂ)^2 ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (templateC n i η) z := by
  have ha : DifferentiableAt ℂ (argC i) z := by unfold argC; fun_prop
  exact (((rampC_diff n h).comp z ha).div_const _).mul (differentiableAt_id.pow _)

end AbelChebyshev.Pulse
end
