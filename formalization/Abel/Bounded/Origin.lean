module

public import Abel.Bounded.Target

/-!
# The exact order of the matched endpoints at the origin
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Bounded
open Arc Smooth AbelChebyshev.Infinite AbelChebyshev.Initial

variable {S d δ ε : ℝ} {f g : Profile} {n : ℕ}

theorem final_one (g : Profile) : deriv (final g) 0 = 1 := by
  let U := block 0 1 (A g)
  let V := block 0 1 B
  have h : ExistsOn one_pos (0,U,V) := ⟨_,ivp_zero _ _ _⟩
  change deriv (fun x => flow one_pos (x,U,V) (stop one_pos)) 0 = 1
  rw [(h.eval_deriv _).deriv]
  simp [(ivp_zero one_pos U V).flow_eq,Arc.slope]

theorem final_two (g : Profile) : iteratedDeriv 2 (final g) 0 = -2*b := by
  let U := block 0 1 (A g)
  let V := block 0 1 B
  let K := reduced one_pos U V
  have h : ExistsOn one_pos (0,U,V) := ⟨_,ivp_zero _ _ _⟩
  have hk : AnalyticAt ℝ K 0 := h.reduced_analytic
  have hg : AnalyticAt ℝ (final g) 0 := (Trip.analytic (g:=g) (l:=0) (r:=1) h)
  have he : final g - id =ᶠ[𝓝 0] (fun x => x * (final g x * K x)) := by
    filter_upwards [h.fixed.2] with x hx
    exact hx.reduced_identity.trans (mul_assoc _ _ _)
  have hv : V = scalar 1 (-b) := by ext; simp [V]
  have h₀ : K 0 = -b := by rw [show K = reduced one_pos U V from rfl,reduced_zero,hv,total_scalar,one_mul]
  have hh := he.iteratedDeriv_eq 2
  rw [iteratedDeriv_sub hg.contDiffAt contDiffAt_id,mul_x_deriv (n:=1) (f:=fun x => final g x * K x)
    (hg.mul hk).contDiffAt,iteratedDeriv_one,deriv_fun_mul hg.differentiableAt hk.differentiableAt,
    final_one,h₀] at hh
  have hz : final g 0 = 0 := by unfold final out endpoint; rw [(ivp_zero _ _ _).flow_eq]; rfl
  have hi : iteratedDeriv 2 (id : ℝ → ℝ) 0 = 0 := by simp [iteratedDeriv_id]
  norm_num [hz,hi] at hh
  linarith

theorem target_jet (S : ℝ) (f : Profile) (k : ℕ) :
    iteratedDeriv k (target S f) 0 =
      S * (S⁻¹^k * iteratedDeriv k (final f) 0) := by
  have he : target S f = fun t => S * final f (S⁻¹*t) := by ext; rw [target,div_eq_inv_mul]
  rw [he,iteratedDeriv_const_mul_field,scale_deriv,mul_zero]

theorem low_zero (hf : Good f) (hg : Good g) (hs : 0 < S) {j : ℕ} (hj : j < 2) :
    iteratedDeriv j (final g - target S f) 0 = 0 := by
  rw [iteratedDeriv_sub (hg.final_analytic _).contDiffAt (target_reg hf S _).contDiffAt,
    target_jet]
  interval_cases j
  · simp [hf.final_zero,hg.final_zero]
  · simp [final_one,hs.ne']

theorem origin_order (hf : Good f) (hg : Good g) (hδ : 0 < δ)
    (he : origin n (slice g) = origin n (slice f) + (offset n d f δ).1) :
    analyticOrderAt (final g - target (ratio n δ) f) 0 = ↑(n+2) := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    ((hg.final_analytic _).sub (target_reg hf _ _))]
  by_cases h : n = 0
  · subst n
    refine ⟨fun j hj => low_zero hf hg (ratio_pos _ hδ) hj,?_⟩
    rw [iteratedDeriv_sub (hg.final_analytic _).contDiffAt (target_reg hf _ _).contDiffAt,
      target_jet,ratio,ite_eq_left rfl,Nat.zero_add,final_two,final_two]
    have hp := b_pos
    field_simp
    exact div_ne_zero (mul_ne_zero (by positivity) (by linarith)) (by positivity)
  have hr : ratio n δ = 1 := ite_eq_right h
  have hv (j : ℕ) (hj : j < n) :
      iteratedDeriv (j+3) (final g - target (ratio n δ) f) 0 = if j+1 = n then δ else 0 := by
    have hq := congrFun he ⟨j,hj⟩
    simp only [Pi.add_apply,origin,offset,observed_eq
      (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)] at hq
    rw [iteratedDeriv_sub (hg.final_analytic _).contDiffAt (target_reg hf _ _).contDiffAt,
      target_jet,hr,inv_one,one_pow,one_mul,one_mul]
    exact sub_eq_iff_eq_add'.mpr hq
  constructor
  · intro j hj
    by_cases h₁ : j < 2
    · exact low_zero hf hg (ratio_pos _ hδ) h₁
    by_cases h₂ : j = 2
    · subst j
      rw [iteratedDeriv_sub (hg.final_analytic _).contDiffAt (target_reg hf _ _).contDiffAt,
        target_jet,hr,final_two,final_two]
      simp
    rw [show j = j-3+3 by omega,hv _ (by omega),ite_eq_right (by omega)]
  · rw [show n+2 = n-1+3 by omega,hv _ (by omega),ite_eq_left (by omega)]
    exact hδ.ne'

end AbelChebyshev.Bounded
end
