module

public import Abel.Infinite.Prescribe

/-!
# A local deformation to a short interval with vanishing cubic term

Place the interval near unit time. Both incoming sections are bounded
there. Existence for the deformed system follows by openness around
the constant solutions on a rescaled interval.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Initial
open Arc Smooth AbelChebyshev.Infinite

structure Patch where
  d : ℝ
  l : ℝ
  r : ℝ
  g : Profile
  hd : 0 < d
  dl : d < l
  lr : l < r
  hr : r < 1
  compact : Compact g
  early : ∀ t, t ≤ d → g t = 0
  bound : ∀ t, 0 ≤ t → 0 ≤ a*t + g t ∧ g t ≤ 0
  flat : ∀ t ∈ Icc l r, A g t = 0
  valid : ∀ i, ExistsOn one_pos (sectionX i d 0,block d 1 (A g),block d 1 B)

theorem short (i : Bool) :
    ∀ᶠ d in 𝓝[<] (1:ℝ), ∀ g : Profile, (∀ t, 0 ≤ t → 0 ≤ a*t + g t ∧ g t ≤ 0) →
      ExistsOn one_pos (sectionX i d 0,block d 1 (A g),block d 1 B) := by
  have hx : ExistsOn one_pos (sectionX i 1 0,0,0) := by
    refine ⟨scalar _ (sectionX i 1 0),scalar_apply _ _,?_⟩
    simpa using D_scalar (T:=1) one_pos (sectionX i 1 0)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hx.local_solution.2
  have hc : ContinuousAt (fun d => sectionX i d 0) 1 := by
    simp only [sectionX,radius_zero]
    have := α_pos i
    fun_prop (disch:=positivity)
  have h₁ : ∀ᶠ d : ℝ in 𝓝 1, (1-d)*a < δ ∧ (1-d)*b < δ :=
    ((show ContinuousAt (fun d => (1-d)*a) 1 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hδ))).and
    ((show ContinuousAt (fun d => (1-d)*b) 1 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hδ)))
  filter_upwards [((hc.eventually (Metric.ball_mem_nhds _ hδ)).and
    (h₁.and (lt_mem_nhds zero_lt_one))).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin] with d hd hd' g hg
  obtain ⟨hx,⟨ha,hb'⟩,hd⟩ := hd
  have hp := sub_pos.mpr (show d < 1 from hd')
  apply hb
  rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,dist_zero_right,dist_zero_right]
  refine ⟨hx,lt_of_le_of_lt ?_ ha,lt_of_le_of_lt ?_ hb'⟩
  · apply ((block d 1 (A g)).norm_le (mul_nonneg hp.le a_pos.le)).mpr
    intro t
    have ht := mul_le_mul_of_nonneg_left t.property.2 hp.le
    have hs := add_nonneg hd.le (mul_nonneg hp.le t.property.1)
    have hu := hg _ hs
    rw [block_apply,A_apply,norm_mul,Real.norm_eq_abs,abs_of_pos hp,norm_neg,Real.norm_eq_abs,
      abs_of_nonneg hu.1]
    apply mul_le_mul_of_nonneg_left _ hp.le
    nlinarith [a_pos]
  · apply ((block d 1 B).norm_le (mul_nonneg hp.le b_pos.le)).mpr
    intro t
    rw [block_apply,B_apply,norm_mul,norm_neg,Real.norm_eq_abs,abs_of_pos hp,
      Real.norm_eq_abs,abs_of_pos b_pos]

theorem patch_exists : Nonempty Patch := by
  obtain ⟨d,⟨h₀,h₁⟩,hd,h⟩ := (((short false).and (short true)).and
    (((lt_mem_nhds zero_lt_one : Ioi (0:ℝ) ∈ 𝓝 1) |>.filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin)).exists
  change 0 < d at hd
  change d < 1 at h
  let ψ : ContDiffBump ((1+d)/2) := ⟨(1-d)/4,(1-d)/2,by linarith,by linarith⟩
  let g : Profile := ⟨fun t => -(a*t)*ψ t,((continuous_const.mul continuous_id).neg.mul ψ.continuous)⟩
  have he : ∀ t, t ≤ d ∨ 1 ≤ t → g t = 0 := by
    intro t ht
    have hz : ψ t = 0 := by
      apply ψ.zero_of_le_dist
      rw [Real.dist_eq]
      change (1-d)/2 ≤ _
      rcases ht with ht|ht
      · exact (show (1-d)/2 ≤ -(t-(1+d)/2) by linarith).trans (neg_le_abs _)
      · exact (show (1-d)/2 ≤ t-(1+d)/2 by linarith).trans (le_abs_self _)
    simp [g,hz]
  have hb : ∀ t, 0 ≤ t → 0 ≤ a*t + g t ∧ g t ≤ 0 := by
    intro t ht
    have hu := mul_nonneg a_pos.le ht
    dsimp [g]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (ψ.le_one (x:=t)) hu]
    · exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) ψ.nonneg
  refine ⟨d,(1+d)/2-(1-d)/4,(1+d)/2+(1-d)/4,g,hd,by linarith,by linarith,by linarith,
    ⟨?_,fun t ht => he t (ht.imp_left (fun h => h.trans hd.le))⟩,
    fun t ht => he t (.inl ht),hb,?_,?_⟩
  · exact (contDiff_const.mul contDiff_id).neg.mul ψ.contDiff
  · intro t ht
    have ho : ψ t = 1 := by
      apply ψ.one_of_mem_closedBall
      rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
      change _ ≤ _ ∧ _ ≤ (1-d)/4
      dsimp [ψ]
      constructor <;> linarith [ht.1,ht.2]
    simp [g,ho]
  · rintro (_|_)
    · exact h₀ _ hb
    · exact h₁ _ hb

namespace Patch
variable (D : Patch)
theorem lt : D.d < 1 := D.dl.trans (D.lr.trans D.hr)
theorem hl : 0 < D.l := D.hd.trans D.dl

theorem entry {θ : ℝ} (h : θ < 1) : Entry D.d (θ • D.g) := by
  refine ⟨D.hd,D.lt,?_,fun t ht => by simp [D.early _ ht.2]⟩
  refine ⟨(1-max θ 0)*a,mul_pos (sub_pos.mpr (max_lt h one_pos)) a_pos,fun t ht => ?_⟩
  have hb := D.bound t ht
  rw [ContinuousMap.smul_apply,smul_eq_mul]
  rcases le_total θ 0 with hn|hn
  · rw [max_eq_right hn]; nlinarith
  · rw [max_eq_left hn]; nlinarith [mul_nonneg hn hb.1]

end Patch
end AbelChebyshev.Initial
end
