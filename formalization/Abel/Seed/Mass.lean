module

public import Abel.Seed.Kernel
public import Abel.Finite.Base

/-!
# Positive coefficient in the square-root test at every scale
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Arc Inward

def relative (p : Patch) := s p.2.val / w p ^ 2

theorem relative_mem (p : Patch) : relative p ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (s_mem p.2.property).1 (sq_nonneg _),?_⟩
  by_cases h : w p = 0
  · simp [relative,h]
  rw [relative,div_le_one (sq_pos_of_ne_zero h)]
  exact (z_ge p.1 (s_mem p.2.property)).trans_eq (z_w _ _)

def integrand (j : ℕ) (p : Patch) :=
  s p.2.val^(8-j) * (1-p.2.val)^(2*j) * relative p^j * w p

theorem estimate (j : ℕ) (p : Patch) : ‖integrand j p‖ ≤ w p := by
  have h := s_mem p.2.property
  have hu := sub_nonneg.mpr p.2.property.2
  have ht := sub_le_self (1:ℝ) p.2.property.1
  have hq := relative_mem p
  rw [Real.norm_eq_abs,integrand,abs_of_nonneg (by
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h.1 _) (pow_nonneg hu _))
      (pow_nonneg hq.1 _)) (w_nonneg _))]
  apply mul_le_of_le_one_left (w_nonneg _)
  exact mul_le_of_le_one_left (pow_nonneg hq.1 _)
    (mul_le_of_le_one_left (pow_nonneg hu _) (pow_le_one₀ h.1 h.2) |>.trans
      (pow_le_one₀ hu ht)) |>.trans (pow_le_one₀ hq.1 hq.2)

theorem integrand_cont (j : ℕ) : Continuous (integrand j) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases h : w p = 0
  · have ht := w.continuous.tendsto p
    rw [h] at ht
    change Tendsto (integrand j) (𝓝 p) (𝓝 (integrand j p))
    rw [show integrand j p = 0 by simp [integrand,h]]
    exact squeeze_zero_norm (estimate j) ht
  unfold integrand relative
  fun_prop (disch:=exact pow_ne_zero _ h)

def mass (j : ℕ) (r : Coord) := total one_pos ((show Rect from
  ⟨integrand j,integrand_cont j⟩).curry r)

@[fun_prop] theorem mass_cont (j : ℕ) : Continuous (mass j) :=
  (total one_pos).continuous.comp ((show Rect from ⟨integrand j,integrand_cont j⟩).curry.continuous)

theorem mass_pos (j : ℕ) (r : Coord) : 0 < mass j r := by
  apply total_pos
  · intro t
    change 0 ≤ integrand j (r,t)
    have hs := (s_mem t.property).1
    have hu := sub_nonneg.mpr t.property.2
    have hv := (relative_mem (r,t)).1
    have hw := w_nonneg (r,t)
    simp only [integrand]
    positivity
  · let t : Time := ⟨1/2,by norm_num⟩
    have ht : 0 < t.val := by norm_num [t]
    have hw : 0 < w (r,t) := lt_of_le_of_ne (w_nonneg _) (by
      intro h; have := w_time r t; rw [← h] at this; linarith)
    have hs := s_pos (show t.val ∈ Ioc 0 1 from ⟨ht,t.property.2⟩)
    have hu : 0 < 1-t.val := by norm_num [t]
    refine ⟨t,?_⟩
    change 0 < integrand j (r,t)
    simp only [integrand,relative]
    positivity

variable {j : ℕ} {r : Coord} {h : ℝ}

theorem mass_formula (hj : j ≤ 8) (hr : Inside r) :
    mass j r = moment j (fun _ => 1) (kernel r j) := by
  rw [mass,total_apply,moment]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  let u : Time := ⟨t,ht⟩
  rw [extend_at _ _ ht]
  change integrand j (r,u) = density j _ _ u.val
  have hw := w_pos hr u
  simp only [density,kernel_eq r j u hw,mul_one,integrand,relative,div_pow]
  rw [show s u.val^8 = s u.val^(8-j)*s u.val^j by rw [← pow_add,Nat.sub_add_cancel hj]]
  ring

theorem integral_eq (hj : j ≤ 8) (hr : Inside r) :
    integral j r = (1-r.val^2)^j * mass j r := by
  rw [integral_formula hr,mass_formula hj hr]

theorem integral_pos (hj : j ≤ 8) (hr : Inside r) : 0 < integral j r := by
  rw [integral_eq hj hr]
  exact mul_pos (pow_pos (sub_pos.mpr (inside_iff.mp hr)) _) (mass_pos _ _)

theorem integral_rim (hj : j ≤ 8) (hh : 0 < h) :
    integral j (rim h) = h^(2*j) * (mass j (rim h) / (1+h^2)^j) := by
  rw [integral_eq hj (by rw [rim_eq hh]; exact inside_coord _)]
  have he : 1 - (rim h).val^2 = h^2/(1+h^2) := by
    simp only [rim,div_pow,Real.sq_sqrt (by positivity : 0 ≤ 1+h^2)]
    field_simp; ring
  rw [he,div_pow,pow_mul]
  ring

theorem integral_cont (j : ℕ) : Continuous (integral j) := by
  have hc : Continuous (fun r => atCoord r w) := w.curry.continuous
  exact (total one_pos).continuous.comp (continuous_const.mul hc)

theorem integral_high (hj : j ≤ 8) : integral j high = (0:ℝ)^(2*j)*mass j high := by
  let f := fun h => h^(2*j) * (mass j (rim h)/(1+h^2)^j)
  have hc : Continuous f := by unfold f; fun_prop (disch:=intros; positivity)
  have he : (integral j ∘ rim) =ᶠ[𝓝[>] 0] f :=
    eventually_mem_nhdsWithin.mono fun _ h => integral_rim hj h
  simpa [Function.comp_def,f] using tendsto_nhds_unique
    ((((integral_cont j).comp rim_cont).continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto.congr' he)
    (hc.continuousWithinAt (s:=Ioi 0) (x:=0)).tendsto

theorem integral_low (j : ℕ) : integral j low = integral j high := by
  have ht : atCoord low w = atCoord high w := by ext t; simp
  rw [integral,integral,ht]

end AbelChebyshev.Seed
end
