module

public import Abel.Intercept.Implicit

/-!
# The inverse trajectory near zero reciprocal amplitude

At a point (t,y) the time on the trajectory at reciprocal amplitude
s y is t minus y² times the tail integral of s H(s). We solve for the
inverse denominator H near the constant path one. This works for
both signs of y, including y = 0.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Arc Inward

def arg : Arc 1 := ⟨Subtype.val,continuous_subtype_val⟩

def tail (H : Arc 1) := scalar 1 (total one_pos (arg*H)) - prim one_pos (arg*H)
def curve (t y : ℝ) (H : Arc 1) := scalar 1 t - scalar 1 (y^2) * tail H

@[simp] theorem arg_val (s : Time) : arg s = s.val := rfl
@[simp] theorem tail_start (H : Arc 1) :
    tail H (start one_pos) = total one_pos (arg*H) := by simp [tail]
@[simp] theorem tail_end (H : Arc 1) : tail H (stop one_pos) = 0 := by
  simp [tail,total]
@[simp] theorem curve_val (t y : ℝ) (H : Arc 1) (s : Time) :
    curve t y H s = t - y^2 * tail H s := by simp [curve]
@[simp] theorem curve_end (t y : ℝ) (H : Arc 1) :
    curve t y H (stop one_pos) = t := by simp
@[simp] theorem curve_zero (H : Arc 1) : curve 0 0 H = 0 := by simp [curve]

theorem moment : total one_pos arg = 1/2 := by
  let X : Arc 1 := ⟨fun t => t.val^2/2,by fun_prop⟩
  have hd : Arc.D one_pos X arg := by
    intro t ht
    rw [extend_at _ _ ht,arg_val]
    have h : HasDerivAt (fun t => t^2/2) t t := by
      convert! (((hasDerivAt_id' t).pow 2).div_const 2) using 1
      ring
    apply h.hasDerivWithinAt.congr
    · intro s hs; rw [extend_at _ _ hs]; rfl
    · rw [extend_at _ _ ht]; rfl
  change prim one_pos arg (stop one_pos) = _
  rw [hd.integral]
  simp [X,stop,start]

theorem curve_deriv (t y : ℝ) (H : Arc 1) :
    Arc.D one_pos (curve t y H) (scalar 1 (y^2) * (arg*H)) := by
  have hd := (D_scalar one_pos (total one_pos (arg*H))).sub (D_prim one_pos (arg*H))
  exact ((D_scalar one_pos t).sub ((D_scalar one_pos (y^2)).mul hd)).congr (by ring)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Pack (P : Type) := P × ℝ × ℝ
def base (p : E) : Pack E := (p,0,0)

def den (a : ℝ) (g : ℝ → ℝ) (t y : ℝ) := 1 - a*t + g t * y

def Equation (a : ℝ) (g : ℝ → ℝ) (t y : ℝ) (H : Arc 1) :=
  ∀ s : Time, H s * den a g (curve t y H s) (y*s.val) = 1

def residual (a : E → ℝ) (g : E → ℝ → ℝ) (w : Pack E × Arc 1) :=
  let X := curve w.1.2.1 w.1.2.2 w.2
  w.2 * (1 - scalar 1 (a w.1.1) * X + substPath g (w.1.1,X) * (scalar 1 w.1.2.2 * arg))

@[simp] theorem residual_base (a : E → ℝ) (g : E → ℝ → ℝ) (p : E) (H : Arc 1) :
    residual a g (base p,H) = H := by simp [residual,base]

structure Germ (a : E → ℝ) (g : E → ℝ → ℝ) (p : E) : Prop where
  coeff : AnalyticAt ℝ a p
  time : AnalyticAt ℝ (Function.uncurry g) (p,0)

variable {a : E → ℝ} {g : E → ℝ → ℝ} {p : E}

theorem window_reg (p : E) :
    ContDiffAt ℝ ω (fun w : Pack E × Arc 1 => (w.1.1,curve w.1.2.1 w.1.2.2 w.2)) (base p,1) := by
  unfold curve tail
  fun_prop

theorem Germ.residual_reg (h : Germ a g p) :
    ContDiffAt ℝ ω (residual a g) (base p,1) := by
  have hg : ContDiffAt ℝ ω (substPath g) (p,curve 0 0 1) := by
    rw [curve_zero]
    exact (substPath_reg h.time).contDiffAt
  have hf := hg.comp (f:=fun w : Pack E × Arc 1 => (w.1.1,curve w.1.2.1 w.1.2.2 w.2))
    (base p,1) (window_reg p)
  have ha := (h.coeff.contDiffAt (n:=ω)).comp (f:=fun w : Pack E × Arc 1 => w.1.1)
    (base p,1) (by fun_prop)
  refine contDiffAt_snd.mul (ContDiffAt.add (contDiffAt_const.sub ?_) (hf.mul ?_))
  · exact (((scalar 1).contDiff.contDiffAt).comp _ ha).mul (window_reg p).snd
  · fun_prop

theorem Germ.equation (h : Germ a g p) :
    ∀ᶠ w : Pack E × Arc 1 in 𝓝 (base p,1),
      residual a g w = 1 ↔ Equation (a w.1.1) (g w.1.1) w.1.2.1 w.1.2.2 w.2 := by
  have ht := (window_reg p).continuousAt.tendsto
  simp only [base,curve_zero] at ht
  filter_upwards [ht.eventually (substPath_near h.time)] with w hw
  rw [ContinuousMap.ext_iff]
  simp only [residual,Equation,den,ContinuousMap.mul_apply,ContinuousMap.add_apply,
    ContinuousMap.sub_apply,ContinuousMap.one_apply,scalar_apply,arg_val,hw]

structure Frame (a : E → ℝ) (g : E → ℝ → ℝ) (p : E) where
  H : Pack E → Arc 1
  reg : AnalyticAt ℝ H (base p)
  center : H (base p) = 1
  eqn : ∀ᶠ v in 𝓝 (base p), Equation (a v.1) (g v.1) v.2.1 v.2.2 (H v)
  unique : ∀ᶠ w : Pack E × Arc 1 in 𝓝 (base p,1),
    Equation (a w.1.1) (g w.1.1) w.1.2.1 w.1.2.2 w.2 → H w.1 = w.2

def Germ.frame [CompleteSpace E] (h : Germ a g p) : Frame a g p := by
  have hb : Function.Bijective (fderiv ℝ (fun H => residual a g (base p,H)) 1) := by
    rw [funext (residual_base a g p)]
    rw [fderiv_fun_id]; exact Function.bijective_id
  let S := solve_unique h.residual_reg hb
  let H := S.choose
  have ha : AnalyticAt ℝ H (base p) := S.choose_spec.1
  have he : H (base p) = 1 := S.choose_spec.2.1
  refine ⟨H,ha,he,?_,?_⟩
  · have ht : Tendsto (fun v => (v,H v)) (𝓝 (base p)) (𝓝 (base p,1)) :=
      he ▸ (tendsto_id.prodMk_nhds ha.continuousAt.tendsto)
    filter_upwards [ht.eventually h.equation,S.choose_spec.2.2.1] with v hv heq
    exact hv.mp (heq.trans (residual_base _ _ _ _))
  · filter_upwards [h.equation,S.choose_spec.2.2.2] with v hv hu
    exact fun e => hu ((hv.mpr e).trans (residual_base _ _ _ _).symm)

end AbelChebyshev.Intercept
end
