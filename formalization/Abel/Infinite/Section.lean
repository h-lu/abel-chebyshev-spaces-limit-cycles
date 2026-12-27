module

public import Abel.Infinite.Invariant

/-!
# A regular transverse section near escape

The inverse is taken at positive outward time, never at an infinite
initial value. The power defining z may differ on the two sides.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev

theorem real_deriv_bijective {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) (hd : d ≠ 0) :
    Function.Bijective (fderiv ℝ f x) := by
  rw [h.hasFDerivAt.fderiv]
  exact ⟨fun _ _ e => mul_right_cancel₀ hd e,fun y => ⟨y/d,div_mul_cancel₀ _ hd⟩⟩

namespace Infinite
variable (i : Bool) {s t z : ℝ}

theorem root_exists :
    ∃ V : ℝ → ℝ, AnalyticAt ℝ V 0 ∧ V 0 = α i ∧ ∀ᶠ z in 𝓝 0, χ i 1 (V z) = z := by
  have hp : 0 < α i + β i * 1 := by simpa using add_pos (α_pos i) (β_pos i)
  have hc : ContDiffAt ℝ ω (χ i 1) (α i) :=
    (χ_smooth i hp).comp (f:=fun v => ((1:ℝ),v)) (α i) (by fun_prop)
  let f := fun w : ℝ × ℝ => χ i 1 w.2 - w.1
  have hf : ContDiffAt ℝ ω f (0,α i) :=
    (hc.comp (f:=Prod.snd) ((0:ℝ),α i) (by fun_prop)).sub contDiffAt_fst
  have hne : α i * kernel i 1 (α i) ≠ 0 := (mul_pos (α_pos i)
    (mul_pos (exponent_pos i) (Real.rpow_pos_of_pos hp _))).ne'
  obtain ⟨V,hV,h₀,he⟩ := implicitAnalytic hf
    (real_deriv_bijective ((χ_deriv i hp).sub_const 0) hne)
  refine ⟨V,hV,h₀,?_⟩
  filter_upwards [he] with z h
  simpa [f,χ,sub_eq_zero] using h

def root : ℝ → ℝ := (root_exists i).choose

theorem root_analytic : AnalyticAt ℝ (root i) 0 := (root_exists i).choose_spec.1
@[simp] theorem root_zero : root i 0 = α i := (root_exists i).choose_spec.2.1
theorem root_coord : ∀ᶠ z in 𝓝 0, χ i 1 (root i z) = z :=
  (root_exists i).choose_spec.2.2

def radius (t z : ℝ) := t * root i (z/t^exponent i)
def sectionX (t z : ℝ) := sign i / radius i t z

@[simp] theorem radius_zero (t : ℝ) : radius i t 0 = α i * t := by simp [radius,mul_comm]
@[simp] theorem radius_one (z : ℝ) : radius i 1 z = root i z := by simp [radius]

theorem radius_scale (hs : 0 < s) (ht : 0 < t) (z : ℝ) :
    radius i (s*t) (s^exponent i * z) = s * radius i t z := by
  unfold radius
  rw [Real.mul_rpow hs.le ht.le,mul_div_mul_left _ _ (Real.rpow_pos_of_pos hs _).ne',mul_assoc]

theorem section_scale (hs : 0 < s) (ht : 0 < t) (z : ℝ) :
    sectionX i (s*t) (s^exponent i * z) = sectionX i t z / s := by
  simp only [sectionX,radius_scale i hs ht,div_eq_mul_inv,mul_inv_rev,mul_assoc]

theorem radius_pos (ht : 0 < t) : 0 < radius i t 0 := by
  rw [radius_zero]; exact mul_pos (α_pos i) ht

theorem radius_regular (ht : 0 < t) : ContDiffAt ℝ ω (Function.uncurry (radius i)) (t,0) := by
  have hp : ContDiffAt ℝ ω (fun v : ℝ × ℝ => v.2 / v.1^exponent i) (t,0) :=
    contDiffAt_snd.div (contDiffAt_fst.rpow contDiffAt_const ht.ne')
      (Real.rpow_pos_of_pos ht _).ne'
  have hr : ContDiffAt ℝ ω (root i) ((0:ℝ)/t^exponent i) := by
    simpa using (root_analytic i).contDiffAt (n:=ω)
  exact contDiffAt_fst.mul (hr.comp (f:=fun v : ℝ × ℝ => v.2 / v.1^exponent i) (t,0) hp)

theorem radius_analytic (ht : 0 < t) : AnalyticAt ℝ (radius i t) 0 :=
  regular_slice (radius_regular i ht)

theorem section_analytic (ht : 0 < t) : AnalyticAt ℝ (sectionX i t) 0 :=
  analyticAt_const.div (radius_analytic i ht) (radius_pos i ht).ne'

@[simp] theorem recip_section (t z : ℝ) : sign i / sectionX i t z = radius i t z := by
  rw [sectionX,div_div_cancel₀ (sign_ne i)]

theorem radius_coord (ht : 0 < t) : ∀ᶠ z in 𝓝 0, χ i t (radius i t z) = z := by
  have hp : ∀ᶠ u in 𝓝 0, 0 < root i u :=
    (root_analytic i).continuousAt.eventually (lt_mem_nhds (by simpa using α_pos i))
  have hq : Tendsto (fun z => z/t^exponent i) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (show Continuous (fun z => z/t^exponent i) by fun_prop).tendsto 0
  filter_upwards [hq.eventually (root_coord i),hq.eventually hp] with z he hv
  have hr := χ_scale i ht (t:=(1:ℝ)) zero_le_one hv
  rw [mul_one,he,mul_div_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne'] at hr
  exact hr

theorem section_coord (ht : 0 < t) : ∀ᶠ z in 𝓝 0, coord i t (sectionX i t z) = z := by
  simpa only [coord,recip_section] using radius_coord i ht

theorem section_sign (ht : 0 < t) : ∀ᶠ z in 𝓝 0, 0 < sign i/sectionX i t z := by
  simp only [recip_section]
  exact (radius_analytic i ht).continuousAt.eventually (lt_mem_nhds (radius_pos i ht))

theorem radius_deriv (ht : 0 < t) :
    ∀ᶠ z in 𝓝 0, 0 < radius i t z ∧
      HasDerivAt (radius i t) ((radius i t z * kernel i t (radius i t z))⁻¹) z := by
  have hf := radius_analytic i ht
  have he : (χ i t ∘ radius i t) =ᶠ[𝓝 0] id := radius_coord i ht
  filter_upwards [he.eventuallyEq_nhds,hf.eventually_analyticAt,
    hf.continuousAt.eventually (lt_mem_nhds (radius_pos i ht))]
    with z he hf hp
  have hw := add_pos hp (mul_pos (β_pos i) ht)
  have hpos : 0 < radius i t z * kernel i t (radius i t z) :=
    mul_pos hp (mul_pos (exponent_pos i) (Real.rpow_pos_of_pos hw _))
  have hc := ((χ_deriv i hw).comp z hf.differentiableAt.hasDerivAt).deriv
  rw [he.deriv_eq,deriv_id] at hc
  have hh : deriv (radius i t) z = (radius i t z * kernel i t (radius i t z))⁻¹ :=
    by rw [← one_div,eq_div_iff hpos.ne',mul_comm,← hc]
  rw [← hh]
  exact ⟨hp,hf.differentiableAt.hasDerivAt⟩

theorem section_deriv_ne (ht : 0 < t) : deriv (sectionX i t) 0 ≠ 0 := by
  obtain ⟨hp,hv⟩ := (radius_deriv i ht).self_of_nhds
  have hK : 0 < radius i t 0 * kernel i t (radius i t 0) :=
    mul_pos hp (mul_pos (exponent_pos i)
      (Real.rpow_pos_of_pos (add_pos hp (mul_pos (β_pos i) ht)) _))
  rw [show sectionX i t = (fun _ => sign i) / radius i t from rfl,
    ((hasDerivAt_const 0 (sign i)).div hv hp.ne').deriv,zero_mul,zero_sub]
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (sign_ne i)
    (inv_ne_zero hK.ne'))) (pow_ne_zero _ hp.ne')

theorem section_out (hs : 0 < s) (ht : s < t) :
    ∀ᶠ z in 𝓝 0, out 0 s t (sectionX i s z) = sectionX i t z := by
  have ht' := hs.trans ht
  filter_upwards [section_sign i hs,section_coord i hs,section_sign i ht',section_coord i ht']
    with z h₁ h₂ h₃ h₄
  exact coord_injective i ht'.le (out_sign i base_good hs.le ht h₁) h₃
    ((base_conserves i hs.le ht h₁).trans (h₂.trans h₄.symm))

/-- The central amplitude having invariant z on branch i. -/
def central (z : ℝ) := sign i / z^(exponent i)⁻¹

@[simp] theorem recip_central (z : ℝ) : sign i / central i z = z^(exponent i)⁻¹ :=
  div_div_cancel₀ (sign_ne i)

theorem central_sign (hz : 0 < z) : 0 < sign i/central i z := by
  rw [recip_central]; exact Real.rpow_pos_of_pos hz _

theorem central_analytic (hz : 0 < z) : AnalyticAt ℝ (central i) z :=
  analyticAt_const.div ((contDiffAt_id.rpow contDiffAt_const hz.ne'
    (n:=ω) (g:=fun _ => (exponent i)⁻¹)).analyticAt) (Real.rpow_pos_of_pos hz _).ne'

theorem central_coord (hz : 0 < z) : coord i 0 (central i z) = z := by
  rw [coord,χ_zero i (central_sign i hz),recip_central,
    Real.rpow_inv_rpow hz.le (exponent_pos i).ne']

theorem central_out (ht : 0 < t) :
    ∀ᶠ z in 𝓝[>] 0, out 0 0 t (central i z) = sectionX i t z := by
  filter_upwards [eventually_mem_nhdsWithin,
    (section_sign i ht).filter_mono nhdsWithin_le_nhds,
    (section_coord i ht).filter_mono nhdsWithin_le_nhds] with z hz h₁ h₂
  exact coord_injective i ht.le (out_sign i base_good le_rfl ht (central_sign i hz)) h₁
    ((base_conserves i le_rfl ht (central_sign i hz)).trans
      ((central_coord i hz).trans h₂.symm))

end Infinite
end AbelChebyshev
end
