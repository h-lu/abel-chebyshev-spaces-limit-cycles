module

public import Abel.Inward.Signs
public import Abel.Four
public import Abel.Geometry

/-!
# Common coefficient geometry in the original time interval

The normalized geometric tests are imposed on the real interval
from −1 to 1. The physical fourth generator is B itself.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Inward
open Smooth

def turn (b : ℝ → ℝ) (x : ℝ) := x * deriv b x - b x

structure Shape (b : ℝ → ℝ) : Prop where
  first : ∀ x ∈ Icc (-1:ℝ) 1, 0 < deriv b x
  third : ∀ x ∈ Icc (-1:ℝ) 1, 0 < iteratedDeriv 3 b x
  left : b (-1) < 0
  right : 0 < b 1
  neg : turn b (-1) < 0
  pos : 0 < turn b 1
  simple : ∀ x ∈ Icc (-1:ℝ) 1, turn b x = 0 → 0 < x * iteratedDeriv 2 b x

def Regular (b : ℝ → ℝ) := ∀ x ∈ Icc (-1:ℝ) 1, ContDiffAt ℝ ∞ b x

variable {T t : ℝ} {b : C(ℝ,ℝ)}

theorem mono_u (ht : 0 < T) : StrictMono (u T) :=
  fun _ _ h => sub_lt_sub_right (mul_lt_mul_of_pos_left h (speed_pos ht)) _

@[simp] theorem u_first (T : ℝ) : u T 0 = -1 := by simp [u]
theorem u_last (ht : 0 < T) : u T T = 1 := by rw [u,speed_end ht]; norm_num
theorem u_mem (ht : 0 < T) (h : t ∈ Icc 0 T) : u T t ∈ Icc (-1:ℝ) 1 :=
  ⟨(u_first T).symm.trans_le ((mono_u ht).monotone h.1),
    ((mono_u ht).monotone h.2).trans_eq (u_last ht)⟩

theorem u_d (T t : ℝ) : HasDerivAt (u T) (speed T) t := by
  simpa only [mul_one,u] using! (((hasDerivAt_id' t).const_mul (speed T)).sub_const 1)

theorem A_affine (T : ℝ) : AffineOnTime T (A T) := by
  refine ⟨speed T^2,-speed T,fun t _ => ?_⟩
  unfold A u; ring

theorem B_iter (n : ℕ) (T t : ℝ) (b : C(ℝ,ℝ)) :
    iteratedDeriv n (B T b) t = speed T * (speed T^n * iteratedDeriv n b (u T t)) := by
  unfold B u
  rw [iteratedDeriv_const_mul_field,scale_deriv (fun x => b (x-1)),
    iteratedDeriv_comp_sub_const n (b : ℝ → ℝ)]

theorem Regular.smooth (hb : Regular b) (ht : 0 < T) (h : t ∈ Icc 0 T) :
    ContDiffAt ℝ ∞ (B T b) t :=
  contDiffAt_const.mul ((hb _ (u_mem ht h)).comp (f:=u T) _ (by unfold u; fun_prop))

theorem Regular.space (hb : Regular b) (ht : 0 < T) (hg : Shape b) :
    FourSpace T (B T b) (A T) (B T b) := by
  have hf : ContDiffOn ℝ ∞ (B T b) (Icc 0 T) :=
    fun _ h => (hb.smooth ht h).contDiffWithinAt
  refine ⟨hf,by unfold A u; fun_prop,hf,ect_four ht hf ?_,span_four.mpr ?_,span_four.mpr ?_⟩
  · intro s hs
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht)
      ((hb.smooth ht hs).of_le (by simp)) hs,B_iter]
    exact (mul_pos (speed_pos ht) (mul_pos (pow_pos (speed_pos ht) _)
      (hg.third _ (u_mem ht hs)))).ne'
  · obtain ⟨a,d,he⟩ := A_affine T
    exact ⟨d,a,0,0,fun t h => by rw [he t h]; ring⟩
  · exact ⟨0,0,0,1,fun t _ => by ring⟩

theorem turn_d {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f t) :
    HasDerivAt (turn f) (t * iteratedDeriv 2 f t) t := by
  have hh : DifferentiableAt ℝ (deriv f) t := by
    have h₁ : ContDiffAt ℝ 1 (deriv f) t :=
      (hf.fderiv_right (m:=1) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))
    exact h₁.differentiableAt (by simp)
  have h₁ := ((hasDerivAt_id' t).mul hh.hasDerivAt).sub (hf.differentiableAt (by simp)).hasDerivAt
  simp only [one_mul,add_sub_cancel_left] at h₁
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using! h₁

theorem Regular.wronskian_eq (hb : Regular b) (ht : 0 < T) :
    EqOn (wronskian T (A T) (B T b)) (fun t => speed T^3 * turn b (u T t)) (Icc 0 T) := by
  intro s hs
  have ha := (u_d T s).const_mul (speed T)
  have hc := ((((hb _ (u_mem ht hs)).differentiableAt (by simp)).hasDerivAt).comp s
    (u_d T s)).const_mul (speed T)
  have hu := uniqueDiffOn_Icc ht s hs
  unfold wronskian A B turn
  erw [hc.hasDerivWithinAt.derivWithin hu,ha.hasDerivWithinAt.derivWithin hu]
  ring

theorem Regular.geometry (hb : Regular b) (ht : 0 < T) (hg : Shape b) :
    Geometry T (A T) (B T b) := by
  have hp := speed_pos ht
  have hm := strictMonoOn_of_deriv_pos (convex_Icc _ _) b.continuous.continuousOn
    (fun x h => hg.first x (interior_subset h))
  refine ⟨fun _ _ _ _ h => mul_lt_mul_of_pos_left (mono_u ht h) hp,
    fun _ hx _ hy h => mul_lt_mul_of_pos_left (hm (u_mem ht hx) (u_mem ht hy)
      (mono_u ht h)) hp,?_,?_⟩
  · have hc : Continuous (fun t => b (u T t)) := by unfold u; fun_prop
    obtain ⟨s,hs,he⟩ := intermediate_value_Ioo ht.le hc.continuousOn
      (show 0 ∈ Ioo (b (u T 0)) (b (u T T)) by
        rw [u_first,u_last ht]; exact ⟨hg.left,hg.right⟩)
    change b (u T s) = 0 at he
    have hz : u T (T/2) = 0 := sub_eq_zero.mpr (speed_mid ht)
    have h₁ := u_mem ht (Ioo_subset_Icc_self hs)
    refine ⟨T/2,s,⟨⟨half_pos ht,half_lt_self ht⟩,by rw [A,hz,mul_zero],
      _,(mul_pos hp hp).ne',(u_d T _).const_mul _⟩,
      ⟨hs,by rw [B,he,mul_zero],_,(mul_pos hp (mul_pos (hg.first _ h₁) hp)).ne',
        (((hb _ h₁).differentiableAt (by simp)).hasDerivAt.comp s (u_d _ _)).const_mul _⟩,?_⟩
    rintro rfl
    have hk := hg.simple _ h₁ (by rw [turn,hz,zero_mul]; rw [hz] at he; rw [he,sub_zero])
    simp [hz] at hk
  · let W := fun s => turn b (u T s)
    have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivAt W (u T s * iteratedDeriv 2 b (u T s) * speed T) s :=
      (turn_d (hb _ (u_mem ht hs))).comp s (u_d T _)
    have hc : ContinuousOn W (Icc 0 T) := fun s h => (hd s h).continuousAt.continuousWithinAt
    obtain ⟨s,hs,he⟩ := intermediate_value_Ioo ht.le hc
      (show 0 ∈ Ioo (W 0) (W T) by unfold W; rw [u_first,u_last ht]; exact ⟨hg.neg,hg.pos⟩)
    have hi := Ioo_subset_Icc_self hs
    have hw := hb.wronskian_eq ht
    have h₀ := pow_pos hp 3
    refine ⟨s,⟨hs,(hw hi).trans (mul_eq_zero_of_right _ he),_,
      (mul_pos h₀ (mul_pos (hg.simple _ (u_mem ht hi) he) hp)).ne',?_⟩,?_⟩
    · exact ((hd s hi).const_mul _).congr_of_eventuallyEq
        (hw.eventuallyEq_of_mem (Icc_mem_nhds hs.1 hs.2))
    · intro t ht' e
      rw [hw ht'] at e
      exact crossing_unique hc (fun t h he => ⟨_,mul_pos (hg.simple _ (u_mem ht h) he) hp,
        (hd t h).hasDerivWithinAt⟩) ht' hi ((mul_eq_zero.mp e).resolve_left h₀.ne') he

end AbelChebyshev.Inward
end
