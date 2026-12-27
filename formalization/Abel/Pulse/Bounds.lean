module

public import Abel.Pulse.Regularization

/-!
# Control through order m−2

Each physical time derivative costs exactly two powers of the scale.
The pulse begins at power 2m−3 and the matching correction begins
at power 2n, where n ≥ m+2.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Pulse
open Global Inward Smooth

variable {m n l j : ℕ} {ρ ε : ℝ} {K : Set ℂ}

theorem degree_gt (i : Bool) (hn : m ≤ n) (hj : j+2 ≤ m) : 2*j < degree m n i := by
  cases i <;> simp only [degree,Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem piece_d (i : Bool) (hp : 0 < ρ) (hn : m ≤ n) (hj : j+2 ≤ m) (x : ℝ) :
    iteratedDeriv j (piece m n i ρ 0).1 x = (-1)^j * ρ^(degree m n i-2*j) *
      iteratedDeriv j (layer n i ρ 0) ((1-x)/ρ^2) := by
  let a := (ρ^2)⁻¹
  have he : ((piece m n i ρ 0).1 : ℝ → ℝ) =
      fun x => ρ^degree m n i * layer n i ρ 0 (a*(1-x)) := by
    ext t; rw [piece_val,div_eq_inv_mul]
  rw [he,iteratedDeriv_const_mul_field,iteratedDeriv_comp_const_sub j
    (fun t => layer n i ρ 0 (a*t))]
  simp only [smul_eq_mul,scale_deriv]
  have h₁ : ρ^degree m n i * a^j = ρ^(degree m n i-2*j) := by
    have hh := (degree_gt i hn hj).le
    rw [show a^j = (ρ^(2*j))⁻¹ by rw [pow_mul,← inv_pow],
      show ρ^degree m n i = ρ^(degree m n i-2*j)*ρ^(2*j) by rw [← pow_add,Nat.sub_add_cancel hh],
      mul_inv_cancel_right₀ (by positivity)]
  rw [← h₁,div_eq_inv_mul]; unfold a; ring

theorem piece_small_d (i : Bool) (hn : m ≤ n) (hj : j+2 ≤ m) (he : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ x : ℝ, ‖iteratedDeriv j (piece m n i ρ 0).1 x‖ < ε := by
  have hc : Continuous (fun z : ℝ × ℝ => iteratedDeriv j (layer n i z.1 0) z.2) :=
    (finite_cont (F:=fun y : ℝ × ℝ => layer n i y.1 y.2) (layer_smooth n i) (j:=j) (by omega)).comp
      (f:=fun z : ℝ × ℝ => ((z.1,0),z.2)) (by fun_prop)
  have hu : ∀ᶠ ρ in 𝓝 (0:ℝ), ∀ w ∈ Icc (-1:ℝ) 1,
      ‖(-1)^j * ρ^(degree m n i-2*j) * iteratedDeriv j (layer n i ρ 0) w‖ < ε := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro w _
    have hf : Continuous (fun z : ℝ × ℝ => ‖(-1)^j * z.1^(degree m n i-2*j) *
        iteratedDeriv j (layer n i z.1 0) z.2‖) :=
      ((continuous_const.mul (continuous_fst.pow _)).mul hc).norm
    exact (hf.tendsto (0,w)).eventually (gt_mem_nhds (by
      simpa [zero_pow (Nat.sub_pos_of_lt (degree_gt i hn hj)).ne'] using he))
  filter_upwards [self_mem_nhdsWithin,hu.filter_mono nhdsWithin_le_nhds] with ρ hp hu x
  rw [piece_d i hp hn hj]
  by_cases hw : (1-x)/ρ^2 ∈ Icc (-1:ℝ) 1
  · exact hu _ hw
  have hh : layer n i ρ 0 =ᶠ[𝓝 ((1-x)/ρ^2)] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.eventually_mem hw] with w hw
    exact layer_off n i ρ (by by_contra! hh; exact hw ⟨hh.1.le,hh.2.le⟩)
  rw [hh.iteratedDeriv_eq,iteratedDeriv_const_zero,mul_zero,norm_zero]
  exact he

theorem piece_small (i : Bool) (hn : m ≤ n) (hl : l+2 ≤ m) (he : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), NearTime l ε (piece m n i ρ 0).1 0 := by
  have hu : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ j ∈ Finset.range (l+1), ∀ x,
      ‖iteratedDeriv j (piece m n i ρ 0).1 x‖ < ε := by
    apply (Finset.range (l+1)).finite_toSet.eventually_all.mpr
    intro j hj
    have := Finset.mem_range.mp hj
    exact piece_small_d i hn (by omega) he
  filter_upwards [hu] with ρ hh j hj x _
  rw [iteratedDeriv_const_zero,dist_zero_right]
  exact hh j (Finset.mem_range.mpr (by omega)) x

theorem arc_small (i : Bool) (hm : 5 ≤ m) (hn : m ≤ n) :
    Tendsto (fun ρ => arc (piece m n i ρ 0)) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [piece_small i hn (l:=0) (by omega) he] with ρ h
  simpa only [arc,map_zero] using (NearTime.arc_dist (g:=(0:Profile)) h)

theorem piece_close (hK : Region K) (i : Bool) (hn : m ≤ n) (hl : l+2 ≤ m) (he : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝 (0:ℝ), Close K l ε (piece m n i ρ η) 0 := by
  filter_upwards [localized_near hK,piece_small i hn hl (half_pos he)] with ρ hρ hr
  filter_upwards [piece_limit m n i ρ (half_pos he),complex_small hK hρ m n i he] with η ht hc
  refine ⟨?_,fun z hz => by simpa using hc z hz⟩
  simpa only [add_halves] using! (ht.restrict (l:=l) (by omega) le_rfl).triangle hr

end AbelChebyshev.Pulse
end
