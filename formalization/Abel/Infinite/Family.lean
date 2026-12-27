module

public import Abel.Infinite.Pulse
public import Abel.Smooth.Profile

/-!
# Scale and smooth dependence of the time profiles
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc Smooth

variable {ρ d L : ℝ} {k : ℕ}

theorem test_bound (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ‖iteratedDeriv n test t‖ ≤ M := by
  have hc := test_smooth.continuous_iteratedDeriv (m:=n) (by simp)
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (1:ℝ) ≤ 2 from one_le_two)) hc.norm.continuousOn
  refine ⟨‖iteratedDeriv n test t‖,norm_nonneg _,fun s => ?_⟩
  by_cases h : s ∈ Icc (1:ℝ) 2
  · exact ht h
  have he : (test : ℝ → ℝ) =ᶠ[𝓝 s] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.eventually_mem h] with v hv
    exact test_zero (by by_contra! hv'; exact hv ⟨hv'.1.le,hv'.2.le⟩)
  rw [he.iteratedDeriv_eq,iteratedDeriv_const_zero,norm_zero]
  exact norm_nonneg _

def scaled (L ρ : ℝ) := pulse ρ (ρ^L)

theorem scaled_compact (hρ : 0 < ρ) (h₁ : 2*ρ < 1) (L : ℝ) : Compact (scaled L ρ) :=
  ⟨pulse_smooth _ _,fun _ h =>
    h.elim (fun h => pulse_early hρ _ (h.trans hρ.le))
      (fun h => pulse_late hρ _ (h₁.le.trans h))⟩

theorem mul_scaled (L ρ v : ℝ) : v • scaled L ρ = pulse ρ (ρ^L*v) := by
  ext t; simp [scaled]; ring

theorem scaled_deriv (hρ : 0 < ρ) (L t : ℝ) (k : ℕ) :
    iteratedDeriv k (scaled L ρ) t =
      ρ^(L + 1 - k) * iteratedDeriv k test (t/ρ) := by
  have hf : (scaled L ρ : ℝ → ℝ) = fun t => ρ*ρ^L * test (ρ⁻¹*t) := by
    ext t
    rw [scaled,pulse_apply,div_eq_inv_mul]
  rw [hf,iteratedDeriv_const_mul_field,scale_deriv,← div_eq_inv_mul,inv_pow,
    Real.rpow_sub hρ,Real.rpow_natCast,Real.rpow_add_one hρ.ne']
  ring

theorem power_zero (h : 0 < L) :
    Tendsto (fun ρ : ℝ => ρ^L) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun ρ : ℝ => ρ^L) 0 := continuousAt_id.rpow_const (.inr h.le)
  simpa only [Real.zero_rpow h.ne'] using hc.continuousWithinAt (s:=Ioi 0) |>.tendsto

theorem scaled_tends (hk : (k : ℝ) < L+1) :
    Tendsto (fun ρ => timeJet k (scaled L ρ)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M,hM,hbound⟩ := test_bound k
  have ht := (power_zero (sub_pos.mpr hk)).mul_const M
  rw [zero_mul] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_mem_nhdsWithin] with ρ hρ
  change 0 < ρ at hρ
  have he := Real.rpow_pos_of_pos hρ (L+1-k)
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le hM)).mpr
  intro t
  rw [timeJet_apply (show ContDiff ℝ ∞ (scaled L ρ) from pulse_smooth _ _),
    scaled_deriv hρ,norm_mul,Real.norm_eq_abs,abs_of_pos he]
  exact mul_le_mul_of_nonneg_left (hbound _) he.le

theorem scaled_slice (hL : 0 < L) :
    Tendsto (fun ρ => slice (scaled L ρ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using scaled_tends (L:=L) (k:=0) (by simp; linarith)

theorem scaled_near {v : ℝ → ℝ} {v₀ : ℝ} (hv : Tendsto v (𝓝[>] 0) (𝓝 v₀))
    (hk : (k : ℝ) < L+1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, Near k ε (v ρ • scaled L ρ) 0 := by
  have hh : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.range (k+1),
      dist (timeJet j (v ρ • scaled L ρ)) (timeJet j 0) < ε := by
    apply (eventually_all_finset _).mpr
    intro j hj
    have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have ht := hv.smul (scaled_tends ((Nat.cast_le.mpr hj').trans_lt hk))
    rw [smul_zero] at ht
    filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with ρ hρ
    rw [timeJet_smul (show ContDiff ℝ ∞ (scaled L ρ) from pulse_smooth _ _),timeJet_nil]
    exact hρ
  exact hh.mono fun _ h j hj => h j (Finset.mem_range.mpr (by omega))

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {G : E → Profile} {p : E}

def Family (d : ℝ) (G : E → Profile) (p : E) : Prop :=
  ∀ᶠ v in 𝓝 p, Varies G v ∧ Entry d (G v)

theorem Family.at (h : Family d G p) : Varies G p ∧ Entry d (G p) :=
  h.self_of_nhds

theorem Family.comp {φ : P → E} {x : P} (h : Family d G p)
    (hc : ContDiffAt ℝ 1 φ x) (he : φ x = p) : Family d (fun t => G (φ t)) x := by
  subst p
  filter_upwards [hc.continuousAt.eventually h,hc.eventually (by simp)] with q hq hc
  exact ⟨hq.1.comp hc,hq.2⟩

theorem Family.insert (h : Family d G p) {v : E → ℝ} (hv : ContDiffAt ℝ 1 v p)
    (hρ : 0 < ρ) (hd : 2*ρ < d) (hu : |ρ^L*v p| < a/2) :
    Family ρ (fun q => G q + v q • scaled L ρ) p := by
  have h₁ := scaled_compact hρ (hd.trans h.at.2.lt) L
  have hg := varies_add (h.mono fun _ h => h.1)
    (G:=G) (H:=fun q => v q • scaled L ρ)
    ((hv.eventually (by simp)).mono fun _ h => Varies.scalar h₁ h)
  have hc : ContinuousAt (fun q => |ρ^L*v q|) p :=
    (continuousAt_const.mul hv.continuousAt).abs
  filter_upwards [h,hg,hc.eventually (gt_mem_nhds hu)] with q hq hq' hu'
  refine ⟨hq',?_⟩
  rw [mul_scaled]
  exact hq.2.add_pulse hρ hd hu'

end AbelChebyshev.Infinite
end
