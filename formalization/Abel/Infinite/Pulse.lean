module

public import Abel.Infinite.Escape

/-!
# Inserting one scaled perturbation before an old support

For a pulse on [ρ,2ρ] the incoming and outgoing sections in the fixed
coordinate are multiplied by ρ^λ. The spatial shape of the pulse is
independent of ρ.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite

def pulse (ρ u : ℝ) : C(ℝ,ℝ) := ⟨fun t => ρ*u*test (t/ρ), by fun_prop⟩
@[simp] theorem pulse_apply (ρ u t : ℝ) : pulse ρ u t = ρ*u*test (t/ρ) := rfl

theorem pulse_smooth (ρ u : ℝ) : ContDiff ℝ ∞ (pulse ρ u) :=
  contDiff_const.mul (test_smooth.comp (f:=fun t => t/ρ) (by fun_prop))

variable {ρ u z d : ℝ} {g : C(ℝ,ℝ)}

theorem pulse_early (hρ : 0 < ρ) (u : ℝ) {t : ℝ} (ht : t ≤ ρ) : pulse ρ u t = 0 := by
  rw [pulse_apply,test_zero (.inl ((div_le_one hρ).mpr ht)),mul_zero]

theorem pulse_late (hρ : 0 < ρ) (u : ℝ) {t : ℝ} (ht : 2*ρ ≤ t) : pulse ρ u t = 0 := by
  rw [pulse_apply,test_zero (.inr ((le_div_iff₀ hρ).mpr ht)),mul_zero]

theorem Entry.add_pulse (h : Entry d g) (hρ : 0 < ρ) (hd : 2*ρ < d) (hu : |u| < a/2) :
    Entry ρ (g+pulse ρ u) := by
  have hrd : ρ < d := by linarith
  refine ⟨hρ,hrd.trans h.lt,?_,?_⟩
  · obtain ⟨e,he,hg⟩ := h.good
    obtain ⟨e',he',ht⟩ := good_test hu
    refine ⟨min e e',lt_min he he',fun t ht₀ => ?_⟩
    rw [ContinuousMap.add_apply]
    rcases le_total (2*ρ) t with hl|hl
    · rw [pulse_late hρ u hl,add_zero]
      exact (mul_le_mul_of_nonneg_right (min_le_left ..) ht₀).trans (hg _ ht₀)
    · rw [h.van t ⟨ht₀,hl.trans hd.le⟩,zero_add,pulse_apply]
      refine le_trans (mul_le_mul_of_nonneg_right (min_le_right ..) ht₀) ?_
      have hh := mul_le_mul_of_nonneg_left (ht _ (div_nonneg ht₀ hρ.le)) hρ.le
      rw [ContinuousMap.smul_apply,smul_eq_mul,mul_add,← mul_assoc,← mul_assoc,
        mul_right_comm ρ e',mul_right_comm ρ a,mul_div_cancel₀ _ hρ.ne'] at hh
      linarith
  · intro t ht
    rw [ContinuousMap.add_apply,pulse_early hρ u ht.2,add_zero,
      h.van t ⟨ht.1,ht.2.trans hrd.le⟩]

variable (i : Bool)

theorem scaled_pass (h : Entry d g) (hρ : 0 < ρ) (hd : 2*ρ < d) (hu : |u| < a/2) (z : ℝ) :
    Connects (A (g + pulse ρ u)) B ρ (2*ρ)
      (sectionX i ρ (ρ^exponent i * z)) (transX i u z 2 / ρ) := by
  have hm : MapsTo (fun t => t/ρ) (Icc ρ (2*ρ)) (Icc 1 2) :=
    fun _ ht => ⟨(one_le_div hρ).mpr ht.1,(div_le_iff₀ hρ).mpr ht.2⟩
  refine ⟨_,(trans_segment i hu z).reparam (1/ρ) (fun t => t/ρ) (fun _ => 1/ρ) hm
    (fun t _ => ((hasDerivAt_id' t).div_const ρ).hasDerivWithinAt) ?_ ?_,?_,?_⟩
  · intro t ht
    rw [A_apply,A_apply,ContinuousMap.add_apply,h.van t ⟨hρ.le.trans ht.1,ht.2.trans hd.le⟩,
      pulse_apply,ContinuousMap.smul_apply,smul_eq_mul]
    field_simp
    ring
  · intro t _
    rw [B_apply,B_apply,mul_comm]
  · have hs := section_scale i hρ zero_lt_one z
    rw [mul_one] at hs
    rw [div_self hρ.ne',trans_input i hu,hs]
    ring
  · rw [mul_div_cancel_right₀ _ hρ.ne']
    ring

theorem late_pass (h : Entry d g) (hρ : 0 < ρ) (hd : 2*ρ < d) (hu : |u| < a/2) (x : ℝ) :
    out (g + pulse ρ u) (2*ρ) 1 x = out g d 1 (out 0 (2*ρ) d x) := by
  have hp := (h.add_pulse hρ hd hu).good
  have ht := (mul_pos two_pos hρ).le
  rw [hp.out_eq h.good ht (hd.trans h.lt),h.good.split ht hd h.lt,h.out_eq ht hd le_rfl]
  intro t ht
  rw [ContinuousMap.add_apply,pulse_late hρ _ ht.1,add_zero]

theorem coord_scale (hρ : 0 < ρ) {x : ℝ} (hx : 0 < sign i/x) :
    coord i (2*ρ) (x/ρ) = ρ^exponent i * coord i 2 x := by
  rw [coord,coord,mul_comm 2,show sign i / (x/ρ) = ρ*(sign i/x) by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]; ring]
  exact χ_scale i hρ two_pos.le hx

theorem pulse_match (h : Entry d g) (hρ : 0 < ρ) (hd : 2*ρ < d) (hu : |u| < a/2)
    (hz : 0 < sign i/sectionX i 1 z)
    (hp : 0 < sign i / sectionX i d (ρ^exponent i * transition i u z))
    (he : coord i d (sectionX i d (ρ^exponent i * transition i u z)) =
      ρ^exponent i * transition i u z) :
    escape i ρ (g + pulse ρ u) (ρ^exponent i * z) =
      escape i d g (ρ^exponent i * transition i u z) := by
  have ht := (h.add_pulse hρ hd hu).good
  have hl : ρ < 2*ρ := by linarith
  have h₀ := mul_pos two_pos hρ
  have hx := trans_sign i hu hz (right_mem_Icc.mpr one_le_two)
  have hx' : 0 < sign i / (transX i u z 2 / ρ) := by
    rw [div_div_eq_mul_div,mul_div_right_comm]
    exact mul_pos hx hρ
  have hh := (ht.connects hρ.le hl _).unique (scaled_pass i h hρ hd hu z) hl
  have hv := (base_conserves i h₀.le hd hx').trans ((coord_scale i hρ hx).trans he.symm)
  have heq := coord_injective i h.pos.le (out_sign i base_good h₀.le hd hx') hp hv
  rw [escape,ht.split hρ.le hl (hd.trans h.lt),hh,late_pass h hρ hd hu,heq,escape]

/-- Uniformity in the old profile is important. It varies when the earlier
constraints are restored by the implicit function theorem. -/
theorem insertion (hd : 0 < d) : ∀ᶠ v : ℝ × ℝ in 𝓝 (0,0), 0 < v.1 →
    ∀ g, Entry d g →
    escape i v.1 (g + pulse v.1 v.2) =ᶠ[𝓝 0]
      Smooth.incoming (escape i d) (transition i) g (v.1^exponent i) v.2 := by
  let Z := fun w : (ℝ × ℝ) × ℝ => w.1.1^exponent i * transition i w.1.2 w.2
  have ht : ContinuousAt (fun w : (ℝ × ℝ) × ℝ => transition i w.1.2 w.2) ((0,0),0) :=
    ((transition_regular i).comp (f:=fun w : (ℝ × ℝ) × ℝ => (w.1.2,w.2))
      ((0,0),0) (by fun_prop)).continuousAt
  have hc : ContinuousAt Z ((0,0),0) :=
    ((continuousAt_fst.fst).rpow_const (.inr (exponent_pos i).le)).mul ht
  have hz : Tendsto Z (𝓝 ((0,0),0)) (𝓝 0) := by
    simpa only [Z,Real.zero_rpow (exponent_pos i).ne',zero_mul] using hc.tendsto
  have he := hz.eventually ((section_sign i hd).and (section_coord i hd))
  rw [nhds_prod_eq] at he
  have hh : ContinuousAt (fun v : ℝ × ℝ => 2*v.1) (0,0) := by fun_prop
  have ha : ContinuousAt (fun v : ℝ × ℝ => |v.2|) (0,0) := by fun_prop
  filter_upwards [he.curry, hh.eventually (gt_mem_nhds (a:=d) (by simpa)),
    ha.eventually (gt_mem_nhds (a:=a/2) (by simpa using half_pos a_pos))]
    with ⟨ρ,u⟩ he hh ha hρ g hg
  have hr := Real.rpow_pos_of_pos (show 0 < ρ from hρ) (exponent i)
  have hdiv : Tendsto (fun z => z/ρ^exponent i) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa using (show Continuous (fun z => z/ρ^exponent i) by fun_prop).tendsto 0
  filter_upwards [hdiv.eventually he,hdiv.eventually (section_sign i zero_lt_one)] with z hv hx
  have eq := pulse_match i hg hρ hh ha hx hv.1 hv.2
  simp only [mul_div_cancel₀ _ hr.ne'] at eq
  exact eq

end AbelChebyshev.Infinite
end
