module

public import Abel.Infinite.Transition

/-!
# The differential of the transition at the unperturbed profile

The first-integral formula is integrated along actual paths. For a fixed
incoming coordinate, continuity of these paths suffices to take the
first variation.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc

variable (i : Bool) {z u : ℝ}

theorem transK_cont (hu : |u| < a/2) (hz : 0 < sign i/sectionX i 1 z) :
    ContinuousOn (transK i u z) (Icc 1 2) := by
  intro t ht
  have hp := trans_sign i hu hz ht
  have hn : transX i u z t ≠ 0 := by intro he; simp [he] at hp
  have hv := (trans_segment i hu z).cont t ht
  have h := add_pos hp (mul_pos (β_pos i) (zero_lt_one.trans_le ht.1))
  exact test.continuous.continuousWithinAt.mul
    (continuousWithinAt_const.mul
      (((continuousWithinAt_const.div hv hn).add (continuousWithinAt_const.mul
        continuousWithinAt_id)).rpow continuousWithinAt_const (.inl h.ne')))

theorem trans_formula (hu : |u| < a/2) (hz : 0 < sign i/sectionX i 1 z)
    (he : coord i 1 (sectionX i 1 z) = z) :
    transition i u z - z = u * ∫ t in (1:ℝ)..2, transK i u z t := by
  have hd (t : ℝ) (ht : t ∈ Icc (1:ℝ) 2) :
      HasDerivWithinAt (fun s => coord i s (transX i u z s))
        (u * transK i u z t) (Icc 1 2) t := by
    have h := coord_source i (trans_segment i hu z) ht (zero_le_one.trans ht.1)
      (trans_sign i hu hz ht)
    simpa only [transK,ContinuousMap.smul_apply,smul_eq_mul,mul_assoc] using h
  have hv := Smooth.integral_diff (g:=fun t => u * transK i u z t)
    hd one_le_two (continuousOn_const.mul (transK_cont i hu hz))
  rw [intervalIntegral.integral_const_mul,trans_input i hu,he] at hv
  exact hv.symm

theorem trans_integral_cont (ha : AnalyticAt ℝ (sectionX i 1) z)
    (hz : 0 < sign i/sectionX i 1 z) :
    ContinuousAt (fun u => ∫ t in (1:ℝ)..2, transK i u z t) 0 := by
  apply Smooth.integral_cont (G:=fun u t => transK i u z t)
  · intro t ht
    rw [uIcc_of_le one_le_two] at ht
    have hu : |(0:ℝ)| < a/2 := by simpa using half_pos a_pos
    have hp := trans_sign i hu hz ht
    have hn : transX i 0 z t ≠ 0 := by intro he; simp [he] at hp
    have h := add_pos hp (mul_pos (β_pos i) (zero_lt_one.trans_le ht.1))
    have hc : ContinuousAt (fun v : ℝ × ℝ => transPath i v.1 z) (0,t) :=
      ((transPath_reg i z ha).comp (f:=fun v : ℝ × ℝ => (v.1,z)) (0,t)
        (by fun_prop)).continuousAt
    have ht' : ContinuousAt (fun v : ℝ × ℝ => transX i v.1 z v.2) (0,t) := by
      change ContinuousAt (fun v : ℝ × ℝ =>
        transPath i v.1 z (Set.projIcc (0:ℝ) 1 zero_le_one (v.2-1))) (0,t)
      exact continuous_eval.continuousAt.comp
        (f:=fun v : ℝ × ℝ => (transPath i v.1 z,Set.projIcc (0:ℝ) 1 zero_le_one (v.2-1)))
        (hc.prodMk_nhds (continuous_projIcc.continuousAt.comp
          (f:=fun v : ℝ × ℝ => v.2-1) (by fun_prop)))
    exact (test.continuous.continuousAt.comp continuousAt_snd).mul
      (continuousAt_const.mul (((continuousAt_const.div ht' hn).add
        (continuousAt_const.mul continuousAt_snd)).rpow continuousAt_const (.inl h.ne')))
  · rw [uIcc_of_le one_le_two]
    filter_upwards [continuous_abs.continuousAt.eventually
      (gt_mem_nhds (a:=a/2) (by simpa using half_pos a_pos))] with u hu
    exact transK_cont i hu hz

theorem trans_derived (ha : AnalyticAt ℝ (sectionX i 1) z)
    (hz : 0 < sign i/sectionX i 1 z) (he : coord i 1 (sectionX i 1 z) = z) :
    deriv (fun u => transition i u z) 0 = ∫ t in (1:ℝ)..2, transK i 0 z t := by
  suffices HasDerivAt (fun u => transition i u z)
      (∫ t in (1:ℝ)..2, transK i 0 z t) 0 from this.deriv
  rw [hasDerivAt_iff_tendsto_slope]
  apply (trans_integral_cont i ha hz).tendsto.mono_left nhdsWithin_le_nhds |>.congr'
  filter_upwards [eventually_mem_nhdsWithin,
    (continuous_abs.continuousAt.eventually
      (gt_mem_nhds (a:=a/2) (by simpa using half_pos a_pos))).filter_mono
        nhdsWithin_le_nhds] with u hu hu'
  change u ≠ 0 at hu
  rw [slope_def_field,trans_zero i hz he,trans_formula i hu' hz he,sub_zero,
    mul_div_cancel_left₀ _ hu]

theorem radius_interval : ∀ᶠ z in 𝓝 0, ∀ t ∈ Icc (1:ℝ) 2,
    0 < radius i t z ∧ χ i t (radius i t z) = z := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have ht' := zero_lt_one.trans_le ht.1
  have hc : ContinuousAt (fun w : ℝ × ℝ => w.1/w.2^exponent i) (0,t) :=
    continuousAt_fst.div (continuousAt_snd.rpow continuousAt_const (.inl ht'.ne'))
      (Real.rpow_pos_of_pos ht' _).ne'
  have hm : Tendsto (fun w : ℝ × ℝ => w.1/w.2^exponent i) (𝓝 (0,t)) (𝓝 0) := by
    simpa using hc.tendsto
  have hp : ∀ᶠ z in 𝓝 0, 0 < root i z :=
    (root_analytic i).continuousAt.eventually (lt_mem_nhds (by simpa using α_pos i))
  filter_upwards [hm.eventually hp,hm.eventually (root_coord i),
    (continuous_snd.tendsto ((0:ℝ),t)).eventually (lt_mem_nhds ht')] with w hv he hs
  have hh := χ_scale i hs (t:=1) zero_le_one hv
  rw [mul_one,he,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hs _).ne'] at hh
  exact ⟨mul_pos hs hv,hh⟩

theorem transition_response :
    (fun z => deriv (fun u => transition i u z) 0) =ᶠ[𝓝 0] response i := by
  filter_upwards [(section_analytic i zero_lt_one).eventually_analyticAt,
    section_sign i zero_lt_one,section_coord i zero_lt_one,radius_interval i]
    with z ha hz he h
  rw [trans_derived i ha hz he,response]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le one_le_two]
  intro t ht
  have hp := trans_sign i (u:=0) (by simpa using half_pos a_pos) hz ht
  have heq : coord i t (transX i 0 z t) = z := by
    rcases ht.1.eq_or_lt with h₁ | h₁
    · rw [← h₁,trans_input i (by simpa using half_pos a_pos),he]
    · have hx := trans_segment i (u:=0) (by simpa using half_pos a_pos) z
      rw [zero_smul] at hx
      have hj : Connects (A 0) B 1 t (sectionX i 1 z) (transX i 0 z t) :=
        ⟨_,hx.restrict (Icc_subset_Icc_right ht.2),
          trans_input i (by simpa using half_pos a_pos) z,rfl⟩
      rw [hj.unique (base_good.connects zero_le_one h₁ _) h₁,
        base_conserves i zero_le_one h₁ hz,he]
  have hh : sign i / transX i 0 z t = radius i t z :=
    (χ_strict i (zero_le_one.trans ht.1)).injOn hp (h t ht).1
      (heq.trans (h t ht).2.symm)
  unfold transK row
  rw [hh]

theorem transition_nonzero (n : ℕ) :
    iteratedDeriv (n+1) (fun z => deriv (fun e => transition i e z) 0) 0 ≠ 0 := by
  rw [(transition_response i).iteratedDeriv_eq]
  exact response_ne i n

end AbelChebyshev.Infinite
end
