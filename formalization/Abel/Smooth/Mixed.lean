module

public import Abel.Smooth.Division

/-!
# First variations of scalar jets

Dividing by the parameter difference produces a smooth secant. Its
spatial jets are continuous up to zero parameter. This gives the
mixed derivative in the required order without a permutation of
multilinear differentials.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Smooth

theorem jet_variation {F : ℝ → ℝ → ℝ}
    (h : ContDiffAt ℝ ω (Function.uncurry F) (0,0)) (n : ℕ) :
    deriv (fun t => iteratedDeriv n (F t) 0) 0 =
      iteratedDeriv n (fun z => deriv (fun t => F t z) 0) 0 := by
  let W := fun z t => F t z
  let K := fun t z => step (W z) t
  have hw : ContDiffAt ℝ ∞ (Function.uncurry W) (0,0) :=
    (h.comp (f:=fun v : ℝ × ℝ => (v.2,v.1)) (0,0) (by fun_prop)).of_le (by simp)
  have hk : ContDiffAt ℝ ∞ (Function.uncurry K) (0,0) :=
    (joint_step hw).comp (f:=fun v : ℝ × ℝ => (v.2,v.1)) (0,0) (by fun_prop)
  have h₁ : ∀ᶠ t in 𝓝 0, F t - F 0 =ᶠ[𝓝 0] (fun z => t * K t z) := by
    have ht : Tendsto Prod.swap (𝓝 (0:ℝ) ×ˢ 𝓝 (0:ℝ)) (𝓝 (0,0)) := by
      rw [← nhds_prod_eq]
      exact continuous_swap.tendsto (0,0)
    exact (ht.eventually (joint_factor hw)).curry
  have h₂ : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ω (Function.uncurry F) (t,0) :=
    (show ContinuousAt (fun t : ℝ => (t,(0:ℝ))) 0 by fun_prop).eventually
      (h.eventually (by simp))
  have he := (((hasDerivAt_id' (0:ℝ)).mul
    ((partial_d hk n).differentiableAt (by simp)).hasDerivAt).add_const (iteratedDeriv n (F 0) 0))
  simp only [one_mul,zero_mul,add_zero] at he
  have hu : K 0 = fun z => deriv (fun t => F t z) 0 := by ext; simp [K,W]
  rw [← hu]
  refine (he.congr_of_eventuallyEq ?_).deriv
  filter_upwards [h₁,h₂] with t h₁ h₂
  have he := h₁.iteratedDeriv_eq n
  rw [iteratedDeriv_sub (regular_slice h₂).contDiffAt (regular_slice h).contDiffAt,
    iteratedDeriv_const_mul_field] at he
  exact sub_eq_iff_eq_add.mp he

end AbelChebyshev.Smooth
end
