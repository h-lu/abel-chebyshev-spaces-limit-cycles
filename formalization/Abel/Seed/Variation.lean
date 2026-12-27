module

public import Abel.Seed.Mass

/-!
# First and mixed variations on the whole compact rectangle
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Inward
open Arc

variable {g : Arc 1}

def velocity (u : Arc 1) := rMap * J (along u)
def tangent (g u : Arc 1) := fderiv ℝ V g u
def response (g u : Arc 1) := fderiv ℝ K g u
def mixed (g u : Arc 1) :=
  atEnd (J (along u * velocity g + along g * velocity u))

theorem Valid.response (h : Valid g) (u : Arc 1) :
    Inward.response g u = atEnd (J (along u * V g + along g * tangent g u)) := by
  have hd := atEnd.hasFDerivAt.comp g (J.hasFDerivAt.comp g
    (along.hasFDerivAt.mul h.reg.differentiableAt.hasFDerivAt))
  change fderiv ℝ (atEnd ∘ J ∘ (⇑along * V)) g u = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,smul_eq_mul,tangent]
  congr 2
  ring

theorem tangent_zero (u : Arc 1) : tangent 0 u = velocity u := by
  have he : V * V =ᶠ[𝓝 0] fun g => (1:Rect) + (2*rMap)*J (along g * V g) := by
    filter_upwards [valid_near] with g hg
    ext p
    simp only [Pi.mul_apply,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.one_apply,
      rMap_apply,show (2:Rect) = 1+1 by norm_num]
    rw [← sq,hg.eq]; ring
  have hv := V_analytic.differentiableAt.hasFDerivAt
  have hd := hv.mul hv
  have hh := ((J.hasFDerivAt.comp (0:Arc 1) (along.hasFDerivAt.mul hv)).const_mul
    (2*rMap)).const_add (1:Rect)
  have h := DFunLike.congr_fun (hd.unique (hh.congr_of_eventuallyEq he)) u
  simp [V_zero] at h
  ext p
  have h' := DFunLike.congr_fun h p
  simp [velocity,tangent,show (2:Rect) = 1+1 by norm_num] at h' ⊢
  linarith

theorem response_zero (u : Arc 1) (r : Coord) :
    response 0 u r = total one_pos (u * atCoord r w) := by
  rw [valid_zero.response,V_zero,map_zero,mul_one,zero_mul,add_zero,atEnd_apply,J_stop]
  congr 1
  ext t
  simp [mul_comm]

theorem response_reg (h : Valid g) (u : Arc 1) :
    AnalyticAt ℝ (fun b => response b u) g :=
  ((K_reg h).fderiv.contDiffAt (n:=ω) |>.clm_apply contDiffAt_const).analyticAt

theorem mixed_deriv (g u : Arc 1) :
    HasDerivAt (fun x : ℝ => response (x • g) u) (mixed g u) 0 := by
  have ht : HasDerivAt (fun x : ℝ => x • g) g 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const g
  have hv : HasDerivAt (fun x : ℝ => V (x • g)) (tangent 0 g) 0 := by
    simpa [tangent,Function.comp_def] using!
      (show AnalyticAt ℝ V ((0:ℝ) • g) by simpa using V_analytic).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 ht
  have ha : HasDerivAt (fun x : ℝ => along (x • g)) (along g) 0 :=
    along.hasFDerivAt.comp_hasDerivAt _ ht
  have hb : AnalyticAt ℝ (fun x : ℝ => tangent (x • g) u) 0 := by
    have hh : AnalyticAt ℝ (fun b => tangent b u) ((0:ℝ) • g) := by
      rw [zero_smul]
      exact (V_analytic.fderiv.contDiffAt (n:=ω) |>.clm_apply contDiffAt_const).analyticAt
    exact hh.comp (f:=fun x : ℝ => x • g) (show ContDiffAt ℝ ω (fun x : ℝ => x • g) 0 from by fun_prop).analyticAt
  have hd := atEnd.hasFDerivAt.comp_hasDerivAt (0:ℝ) (J.hasFDerivAt.comp_hasDerivAt 0
    ((hv.const_mul (along u)).add (ha.mul hb.differentiableAt.hasDerivAt)))
  simp only [zero_smul,map_zero,zero_mul,add_zero,tangent_zero] at hd
  apply hd.congr_of_eventuallyEq
  have hn : Tendsto (fun x : ℝ => x • g) (𝓝 0) (𝓝 0) := by simpa using ht.continuousAt.tendsto
  filter_upwards [hn.eventually valid_near] with x hx
  exact hx.response u

end AbelChebyshev.Inward
end
