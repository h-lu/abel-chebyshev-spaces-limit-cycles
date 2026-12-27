module

public import Abel.Reduced
public import Abel.Segment

/-!
# Varying the cubic term about a purely quadratic segment

The quadratic coefficient C is arbitrary. The response kernel is a
Cauchy kernel in the negative primitive of C. All identities include
the zero solution.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Initial.Quadratic
open Arc

def domainQ (C : Arc 1) := {x : ℝ | ExistsOn one_pos (x,0,C)}
def σ (C : Arc 1) := -prim one_pos C
def base (C : Arc 1) (x : ℝ) := flow one_pos (x,0,C)
def kernel (C : Arc 1) (x : ℝ) := 1 - σ C * base C x

variable {C : Arc 1} {x y : ℝ}

theorem domain_open (C : Arc 1) : IsOpen (domainQ C) :=
  isOpen_iff_mem_nhds.mpr fun _ h => ExistsOn.fixed h |>.2

theorem kernel_analytic (hx : x ∈ domainQ C) : AnalyticAt ℝ (kernel C) x :=
  analyticAt_const.sub (analyticAt_const.mul (ExistsOn.fixed hx).1)

theorem base_eq (hx : x ∈ domainQ C) : base C x = x • kernel C x := by
  ext t
  have h := (ExistsOn.flow_ivp hx).identity t
  simp only [zero_mul,add_zero] at h
  simp only [base,kernel,σ,ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply,
    ContinuousMap.one_apply,ContinuousMap.mul_apply,ContinuousMap.neg_apply]
  linarith

theorem kernel_pos (hx : x ∈ domainQ C) (t : Icc (0:ℝ) 1) : 0 < kernel C x t := by
  by_cases h : x = 0
  · subst x
    simp [kernel,base,(ivp_zero one_pos 0 C).flow_eq]
  have hd := (ExistsOn.flow_ivp hx).diff (ivp_zero one_pos 0 C) t
  have he := DFunLike.congr_fun (base_eq hx) t
  simp only [ContinuousMap.zero_apply,sub_zero] at hd
  simp only [base,ContinuousMap.smul_apply,smul_eq_mul] at he
  rw [mul_left_cancel₀ h (he.symm.trans hd)]
  exact Real.exp_pos _

theorem kernel_mul (hx : x ∈ domainQ C) :
    kernel C x + x • (σ C * kernel C x) = 1 := by
  have h : kernel C x = 1 - σ C * base C x := rfl
  rw [base_eq hx,mul_smul_comm] at h
  exact eq_sub_iff_add_eq.mp h

theorem kernel_diff (hx : x ∈ domainQ C) (hy : y ∈ domainQ C) :
    kernel C x - kernel C y = (x-y) • (-(σ C * (kernel C y * kernel C x))) := by
  ext t
  have hx' := DFunLike.congr_fun (kernel_mul hx) t
  have hy' := DFunLike.congr_fun (kernel_mul hy) t
  simp only [ContinuousMap.smul_apply,smul_eq_mul,ContinuousMap.sub_apply,
    ContinuousMap.one_apply,ContinuousMap.mul_apply,ContinuousMap.neg_apply,
    ContinuousMap.add_apply] at *
  linear_combination kernel C y t * hx' - kernel C x t * hy'

theorem diff_endpoint (hx : x ∈ domainQ C) {U : Arc 1}
    (hu : ExistsOn one_pos (x,U,C)) :
    endpoint U C x - endpoint 0 C x =
      endpoint U C x * endpoint 0 C x * total one_pos (U * flow one_pos (x,U,C)) := by
  have e := hu.reduced_identity
  have f := (ExistsOn.reduced_identity hx)
  simp only [reduced,map_add,zero_mul,add_zero] at e f
  unfold endpoint
  linear_combination (1 + flow one_pos (x,0,C) (stop one_pos) * total one_pos C) * e -
    (1 + flow one_pos (x,U,C) (stop one_pos) *
      (total one_pos C + total one_pos (U * flow one_pos (x,U,C)))) * f

def response (C P : Arc 1) (x : ℝ) := total one_pos (P * kernel C x)

theorem variation (hx : x ∈ domainQ C) (P : Arc 1) :
    HasDerivAt (fun t : ℝ => endpoint (t • P) C x)
      (endpoint 0 C x ^ 2 * (x * response C P x)) 0 := by
  let u := fun t : ℝ => (x,t • P,C)
  have hc : ContDiffAt ℝ ω u 0 := by unfold u; fun_prop
  have hu : ExistsOn one_pos (u 0) := by simpa [u] using! (show ExistsOn one_pos (x,0,C) from hx)
  let f := fun t => endpoint (t • P) C x * endpoint 0 C x *
    total one_pos (P * flow one_pos (u t))
  have hf : DifferentiableAt ℝ f 0 := by
    have ht : DifferentiableAt ℝ (fun t : ℝ => endpoint (t • P) C x) 0 :=
      ((endpoint_regular hu).comp (f:=u) 0 hc).differentiableAt (by simp)
    have hd : DifferentiableAt ℝ (fun t => flow one_pos (u t)) 0 :=
      hu.analytic.differentiableAt.comp (f:=u) 0 (hc.differentiableAt (by simp))
    unfold f
    fun_prop
  have he := (((hasDerivAt_id' (0:ℝ)).mul hf.hasDerivAt).add_const (endpoint 0 C x))
  rw [one_mul,zero_mul,add_zero] at he
  have h₀ : f 0 = endpoint 0 C x ^ 2 * (x * response C P x) := by
    unfold f u response
    rw [zero_smul,sq,← base,base_eq hx,mul_smul_comm,map_smul,smul_eq_mul]
  rw [h₀] at he
  apply he.congr_of_eventuallyEq
  filter_upwards [hc.continuousAt.eventually hu.local_solution.2] with t ht
  have hh := diff_endpoint hx (U:=t • P) ht
  rw [smul_mul_assoc,map_smul,smul_eq_mul] at hh
  dsimp [u,f]
  linarith

theorem σ_const (c : ℝ) (t : Icc (0:ℝ) 1) : σ (scalar 1 (-c)) t = c*t.val := by
  have e : extend one_pos (scalar 1 (-c)) = fun _ => -c := funext fun _ => scalar_apply _ _
  rw [σ,ContinuousMap.neg_apply,prim_apply,e,intervalIntegral.integral_const]
  simp [mul_comm]

end AbelChebyshev.Initial.Quadratic
end
