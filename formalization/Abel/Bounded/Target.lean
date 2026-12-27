module

public import Abel.Initial.Free

/-!
# Matching the left half and choosing the order at zero

The relative length parameter S is one for orders above two. At order
two it can be arbitrarily close to one on the right, independently of
the ordinary observations. The escape targets transform by real powers.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Bounded
open Arc Smooth AbelChebyshev.Infinite AbelChebyshev.Initial

def target (S : ℝ) (f : Profile) (x : ℝ) := S * final f (x/S)
def ends (S d : ℝ) (f : Profile) : Branches :=
  fun i z => S * escape i d f (S^exponent i * z)

variable {S d δ ε : ℝ} {f g : Profile} {n : ℕ}

theorem target_reg (hf : Good f) (S x : ℝ) : AnalyticAt ℝ (target S f) x :=
  analyticAt_const.mul ((hf.final_analytic _).comp (f:=fun u => u/S)
    (by rw [show (fun u : ℝ => u/S) = (fun u => u*S⁻¹) by ext; rw [div_eq_mul_inv]]
        exact analyticAt_id.mul analyticAt_const))

theorem aim (h : Entry d f) (hs : 0 < S) : Aim (target S f) (ends S d f) := by
  refine ⟨target_reg h.good S,fun i => ?_,fun i => ?_⟩
  · have hh : AnalyticAt ℝ (escape i d f) (S^exponent i * 0) := by
      rw [mul_zero]; exact h.analytic _
    exact analyticAt_const.mul (hh.comp (f:=fun z => S^exponent i * z)
      (analyticAt_const.mul analyticAt_id))
  · have hp := Real.rpow_pos_of_pos hs (exponent i)
    have ht : Tendsto (fun z => S^exponent i * z) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨by simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi 0)
        (continuous_id.tendsto (0:ℝ))).const_mul (S^exponent i),
        eventually_mem_nhdsWithin.mono fun z hz => mul_pos hp hz⟩
    filter_upwards [ht.eventually (h.equals i),eventually_mem_nhdsWithin] with z he hz
    have hq : central i z / S = central i (S^exponent i * z) := by
      rw [central,central,Real.mul_rpow hp.le (show 0 < z from hz).le,
        Real.rpow_rpow_inv hs.le (exponent_pos i).ne']
      ring
    rw [target,hq,he,ends]

def ratio (n : ℕ) (δ : ℝ) : ℝ := if n = 0 then 1+δ else 1

@[simp] theorem ratio_zero (n : ℕ) : ratio n 0 = 1 := by simp [ratio]

theorem ratio_pos (n : ℕ) (hδ : 0 < δ) : 0 < ratio n δ := by
  unfold ratio; split <;> positivity

def offset (n : ℕ) (d : ℝ) (f : Profile) (δ : ℝ) : Targets (Params n) (cut 3) :=
  (fun j => if j.val+1 = n then δ else 0, fun j =>
    (ratio n δ * (ratio n δ ^ exponent j.val.1)^j.val.2 - 1) * reading d j.val (slice f))

theorem offset_tends (n : ℕ) (d : ℝ) (f : Profile) :
    Tendsto (offset n d f) (𝓝[>] 0) (𝓝 0) := by
  have hr : ContinuousAt (ratio n) 0 := by unfold ratio; split <;> fun_prop
  have hc : ContinuousAt (offset n d f) 0 := by
    apply Tendsto.prodMk_nhds
    · apply continuousAt_pi.mpr
      intro j
      split <;> fun_prop
    · apply continuousAt_pi.mpr
      intro j
      exact ((hr.mul ((hr.rpow_const (.inl (by simp))).pow _)).sub continuousAt_const).mul
        continuousAt_const
  have he : offset n d f 0 = 0 := by ext <;> simp [offset]
  rw [← he]
  exact hc.continuousWithinAt

theorem offset_matches (h : Entry d f)
    (he : bundle (origin n) (cut 3) d (slice g) =
      bundle (origin n) (cut 3) d (slice f) + offset n d f δ) :
    Matches (cut 3) d g (ends (ratio n δ) d f) := by
  intro j hj
  have hu := congrFun (congrArg Prod.snd he) ⟨j,hj⟩
  simp only [Prod.snd_add,Pi.add_apply,bundle,readings,offset] at hu
  rw [hu,reading_eq h,requested]
  unfold ends
  rw [iteratedDeriv_const_mul_field,scale_deriv,mul_zero]
  ring

theorem shiftedFree {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Arc 1 → Y} {R : Finset Row} (hf : Free O R d f) (he : 0 < ε) :
    ∀ᶠ v : Targets Y R in 𝓝 0, ∃ g, Free O R d g ∧ Near 3 ε g f ∧
      bundle O R d (slice g) = bundle O R d (slice f) + v := by
  obtain ⟨H,rfl,hH,hu⟩ := hf
  filter_upwards [hH.eventually_nhds,hu.eventually_nhds,hH.at.1.close 3 he]
    with v h₁ h₂ hn
  have hv : ContDiffAt ℝ 1 (fun q => v+q) 0 := by fun_prop
  refine ⟨H v,⟨fun q => H (v+q),congrArg H (add_zero v),Family.comp h₁ hv (add_zero v),?_⟩,hn,h₂.self_of_nhds⟩
  have ht : Tendsto (fun q => v+q) (𝓝 0) (𝓝 v) := by simpa using hv.continuousAt.tendsto
  filter_upwards [ht.eventually h₂] with q hq
  rw [hq,h₂.self_of_nhds,add_assoc]

end AbelChebyshev.Bounded
end
