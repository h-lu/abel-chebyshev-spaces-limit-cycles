module

public import Abel.Intercept.Compare

/-!
# Agreement of the two inverse trajectories

Order J of agreement in time transfers to at least order 2J in
reciprocal amplitude. Substitution in the path equation is made
before comparison of the two implicit solutions.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Intercept
open Inward Arc

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : E → ℝ} {g f : E → ℝ → ℝ} {p : E} {n : ℕ}

def test (a : E → ℝ) (g : E → ℝ → ℝ) (p : E) (u : ℝ × Arc 1) :=
  residual a g ((p,0,u.1),u.2)

theorem Germ.test_reg (h : Germ a g p) : ContDiffAt ℝ ω (test a g p) (0,1) :=
  h.residual_reg.comp (f:=fun u : ℝ × Arc 1 => ((p,(0:ℝ),u.1),u.2)) (0,1) (by fun_prop)

theorem Germ.test_eq (h : Germ a g p) {H : ℝ → Arc 1} (hH : AnalyticAt ℝ H 0) :
    ∀ᶠ y in 𝓝 (0:ℝ), ∀ s : Time,
      test a g p (y,H y) s = H y s * den (a p) (g p) (curve 0 y (H y) s) (y*s.val) := by
  have hc : ContinuousAt (fun y => (p,curve 0 y (H y))) 0 := by
    have := hH.continuousAt
    unfold curve tail; fun_prop
  have ht := hc.tendsto
  rw [curve_zero] at ht
  filter_upwards [ht.eventually (substPath_near h.time)] with y hy
  intro s
  simp only [test,residual,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.sub_apply,
    ContinuousMap.one_apply,hy,scalar_apply,arg_val,den]

theorem test_agreement (hf : Germ a f p) (hg : Germ a g p) (h : Same n (f p) (g p))
    {H : ℝ → Arc 1} (hH : AnalyticAt ℝ H 0) (h₀ : H 0 = 1) :
    Same (2*n) (fun y => test a f p (y,H y)) (fun y => test a g p (y,H y)) := by
  have ht : AnalyticAt ℝ (fun y => (y,H y)) 0 := analyticAt_id.prod hH
  have hs {u} (hu : Germ a u p) : AnalyticAt ℝ (fun y => test a u p (y,H y)) 0 :=
    (show AnalyticAt ℝ (test a u p) (0,H 0) by rw [h₀]; exact hu.test_reg.analyticAt).comp
      (f:=fun y => (y,H y)) ht
  apply Same.eval (hs hf) (hs hg)
  intro s
  let T := fun y => curve 0 y (H y) s
  have hz : T 0 = 0 := by simp [T]
  have hT := curve_order hH s
  have hfg : Same (2*n) (f p ∘ T) (g p ∘ T) := h.ramify hT.1 hz hT.2
  let L := fun u : (ℝ × ℝ × ℝ) × ℝ => u.1.2.1 *
    (1 - a p*u.1.2.2 + u.2 * (u.1.1*s.val))
  have hr : ContDiff ℝ ω L := by unfold L; fun_prop
  have hp : AnalyticAt ℝ (fun y => (y,H y s,T y)) 0 :=
    analyticAt_id.prod ((((ContinuousMap.evalCLM (M:=ℝ) ℝ s).analyticAt _).comp hH).prod hT.1)
  have he := ((Same.refl hp _).pair hfg).compose_aux (L:=L)
    hr.contDiffAt.analyticAt hr.contDiffAt.analyticAt
  exact he.congr ((hf.test_eq hH).mono fun _ h => h s) ((hg.test_eq hH).mono fun _ h => h s)

namespace Frame

def atZero (C : Frame a g p) (y : ℝ) := C.H (p,0,y)
def intercept (C : Frame a g p) (y : ℝ) := C.Z p (0,y)

variable (C : Frame a f p) (D : Frame a g p)

theorem atZero_reg : AnalyticAt ℝ C.atZero 0 :=
  C.reg.comp (f:=fun y => (p,(0:ℝ),y)) (by exact (show ContDiff ℝ ω
    (fun y : ℝ => (p,(0:ℝ),y)) by fun_prop).contDiffAt.analyticAt)

@[simp] theorem atZero_zero : C.atZero 0 = 1 := C.center

theorem test_id (hf : Germ a f p) :
    (fun y => test a f p (y,C.atZero y)) =ᶠ[𝓝 0] (fun _ => 1) := by
  have ht : Tendsto (fun y : ℝ => (p,(0:ℝ),y)) (𝓝 0) (𝓝 (base p)) :=
    (show Continuous (fun y : ℝ => (p,(0:ℝ),y)) by fun_prop).tendsto _
  filter_upwards [ht.eventually C.eqn,hf.test_eq C.atZero_reg] with y hy he
  exact ContinuousMap.ext fun s => (he s).trans (hy s)

theorem atZero_same (hf : Germ a f p) (hg : Germ a g p) (h : Same n (f p) (g p)) :
    Same (2*n) C.atZero D.atZero := by
  refine Same.implicit hg.test_reg (residual_base a g p)
    C.atZero_reg D.atZero_reg C.atZero_zero D.atZero_zero ?_
  have hs := test_agreement hg hf (Same.mk h.r h.l (fun j hj => (h.eq j hj).symm))
    C.atZero_reg C.atZero_zero
  exact hs.congr EventuallyEq.rfl ((D.test_id hg).trans (C.test_id hf).symm)

theorem intercept_reg : AnalyticAt ℝ C.intercept 0 :=
  C.Z_reg.comp (f:=fun y => (p,(0:ℝ),y)) (by exact (show ContDiff ℝ ω
    (fun y : ℝ => (p,(0:ℝ),y)) by fun_prop).contDiffAt.analyticAt)

@[simp] theorem intercept_zero : C.intercept 0 = 0 := by simp [intercept]

theorem intercept_order : analyticOrderAt C.intercept 0 = 2 := by
  have ht : AnalyticAt ℝ (fun y => C.Q (p,0,y)) 0 :=
    C.Q_reg.comp (f:=fun y => (p,(0:ℝ),y)) (by exact (show ContDiff ℝ ω
      (fun y : ℝ => (p,(0:ℝ),y)) by fun_prop).contDiffAt.analyticAt)
  have hn : C.Q (p,0,0) ≠ 0 := C.Q_zero.trans_ne (by norm_num)
  have he : C.intercept = (id:ℝ → ℝ)^2 * (fun y => C.Q (p,0,y)) := by
    ext y; simp [intercept,Z]
  rw [he,analyticOrderAt_mul (analyticAt_id.pow _) ht,ht.analyticOrderAt_eq_zero.mpr hn,
    analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]; simp

theorem intercept_same (hf : Germ a f p) (hg : Germ a g p) (h : Same n (f p) (g p)) :
    Same (2*n) C.intercept D.intercept := by
  have hs := (Same.refl (analyticAt_id (𝕜:=ℝ) (z:=0)) _).pair (C.atZero_same D hf hg h)
  let L := fun w : ℝ × Arc 1 => -(0:ℝ) + w.1^2 * total one_pos (arg*w.2)
  have hr : ContDiff ℝ ω L := by unfold L; fun_prop
  exact hs.compose_aux (L:=L) hr.contDiffAt.analyticAt hr.contDiffAt.analyticAt

end Frame
end AbelChebyshev.Intercept
end
