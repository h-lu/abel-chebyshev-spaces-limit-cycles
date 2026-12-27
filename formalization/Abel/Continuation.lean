module

public import Abel.Comparison

/-!
# Forward existence under cubic damping

The damping coefficient is permitted to vanish at time zero. A short
bound using only the quadratic term and a later bound using the cubic
supply a uniform tube. The closed tube argument then gives existence.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
set_option autoImplicit false
namespace AbelChebyshev

theorem damped_upper {T a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : ℝ → ℝ), x 0 ≤ r →
      (∀ t ∈ Icc 0 T, ∃ v, HasDerivWithinAt x v (Icc 0 T) t ∧
        (0 ≤ x t → v ≤ (b - a*t*x t)*x t^2)) →
      ∀ t ∈ Icc 0 T, x t ≤ K := by
  let k := b*(2*r)^2+1
  let d := r/k
  have hk : 0 < k := by unfold k; positivity
  have hd : 0 < d := div_pos hr hk
  have he : k*d = r := mul_div_cancel₀ _ hk.ne'
  let K := 2*r + b/(a*d)
  have hK : 2*r < K := lt_add_of_pos_right _ (by positivity)
  have hK' : b < a*d*K := by
    unfold K
    rw [mul_add,mul_div_cancel₀ _ (mul_pos ha hd).ne']
    exact lt_add_of_pos_left _ (by positivity)
  have hpos : 0 < K := (by positivity : 0 < 2*r).trans hK
  refine ⟨K,hpos,fun x hx h => ?_⟩
  have hc : ContinuousOn x (Icc 0 T) := fun t ht => (h t ht).choose_spec.1.continuousWithinAt
  have haux (t) (ht : t ∈ Icc 0 T) (htd : t ≤ d) : x t ≤ 2*r := by
    let y := fun s => r+k*s
    have h₁ (s : ℝ) : HasDerivAt y k s := by
      simpa only [mul_one] using! (((hasDerivAt_id' s).const_mul k).const_add r)
    have h₂ : ∀ s ∈ Icc 0 t, y s ≤ 2*r := by
      intro s hs
      unfold y
      linarith [mul_le_mul_of_nonneg_left (hs.2.trans htd) hk.le]
    have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    refine le_trans ?_ (h₂ _ (right_mem_Icc.mpr ht.1))
    rw [← sub_nonneg]
    apply barrier ht.1 ((show ContinuousOn y (Icc 0 t) by unfold y; fun_prop).sub (hc.mono hs))
    · simpa [y] using hx
    intro s hi hz
    have his := Ico_subset_Icc_self hi
    obtain ⟨v,hv,hle⟩ := h s (hs his)
    refine ⟨_,sub_pos.mpr ?_,(h₁ s).hasDerivWithinAt.sub (hv.mono hs)⟩
    have eq : y s = x s := sub_eq_zero.mp hz
    have hx' : 0 ≤ x s := by
      rw [← eq]
      exact add_nonneg hr.le (mul_nonneg hk.le hi.1)
    have hu := pow_le_pow_left₀ hx' (eq ▸ h₂ s his : x s ≤ 2*r) 2
    have hn := mul_nonneg (mul_nonneg (mul_nonneg ha.le hi.1) hx') (sq_nonneg (x s))
    unfold k
    linarith [hle hx',mul_le_mul_of_nonneg_left hu hb.le]
  intro t ht
  rcases le_total t d with htd|hdt
  · exact (haux t ht htd).trans hK.le
  have hs : Icc d t ⊆ Icc 0 T := Icc_subset_Icc hd.le ht.2
  rw [← sub_nonneg]
  apply barrier hdt ((continuousOn_const (c:=K)).sub (hc.mono hs))
  · exact sub_nonneg.mpr ((haux d ⟨hd.le,hdt.trans ht.2⟩ le_rfl).trans hK.le)
  intro s hi hz
  obtain ⟨v,hv,hle⟩ := h s (hs (Ico_subset_Icc_self hi))
  refine ⟨_,sub_pos.mpr ?_,(hasDerivWithinAt_const s _ K).sub (hv.mono hs)⟩
  have eq : K = x s := sub_eq_zero.mp hz
  rw [← eq] at hle
  apply lt_of_le_of_lt (hle hpos.le)
  exact mul_neg_of_neg_of_pos
    (sub_neg.mpr (hK'.trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi.1 ha.le) hpos.le))) (sq_pos_of_pos hpos)

namespace Arc
variable {T : ℝ} {A B : Arc T} {h : 0 < T}

theorem exists_of_tubes (hu : ∀ R : ℝ, 0 < R → ∃ K : ℝ, ∀ r : ℝ, |r| ≤ R →
    ∀ x, IVP h A B r x → ‖x‖ ≤ K) (r : ℝ) :
    ExistsOn h (r,A,B) := by
  let R := |r|+1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨K,hK⟩ := hu R hR
  let U := {s | ExistsOn h (s,A,B)}
  let C := {s | ∃ x, IVP h A B s x ∧ ‖x‖ ≤ K}
  let I := Icc (-R) R
  have hr : r ∈ I := abs_le.mp (by unfold R; linarith)
  have h₀ : (0:ℝ) ∈ I := abs_le.mp (by rw [abs_zero]; exact hR.le)
  have hc : I ⊆ U ∪ Cᶜ := by
    intro s _
    by_cases hs : s ∈ C
    · obtain ⟨x,hx,_⟩ := hs
      exact .inl ⟨_,hx⟩
    exact .inr hs
  by_contra hh
  have hr' : r ∈ Cᶜ := by
    rintro ⟨x,hx,_⟩
    exact hh ⟨_,hx⟩
  obtain ⟨s,hs,⟨x,hx⟩,hne⟩ := isPreconnected_Icc U Cᶜ (open_domain h A B)
    (closed_tube h A B K).isOpen_compl hc ⟨0,h₀,_,ivp_zero _ _ _⟩ ⟨r,hr,hr'⟩
  exact hne ⟨x,hx,hK s (abs_le.mpr hs) x hx⟩

theorem IVP.derivative {r : ℝ} {x : Arc T} (hx : IVP h A B r x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (extend h x)
      (A ⟨t,ht⟩ * extend h x t ^ 3 + B ⟨t,ht⟩ * extend h x t ^ 2) (Icc 0 T) t := by
  have hd := hx.2 t ht
  rw [extend_at _ _ ht] at hd
  rw [extend_at _ _ ht]
  exact hd

theorem damped (h : 0 < T) (B : Arc T) {a : ℝ} (ha : 0 < a)
    (hA : ∀ t : Icc (0:ℝ) T, A t ≤ -a * t) (r : ℝ) : ExistsOn h (r,A,B) := by
  apply exists_of_tubes
  intro R hR
  let b := ‖B‖ + 1
  have hb : 0 < b := by unfold b; positivity
  have hB (t : Icc (0:ℝ) T) : -b ≤ B t ∧ B t ≤ b := by
    apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (B.norm_coe_le_norm t).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨K,hK,hbound⟩ := damped_upper (T:=T) ha hb hR
  refine ⟨K,fun s hs x hx => ?_⟩
  have hu : ∀ t ∈ Icc 0 T, extend h x t ≤ K := by
    apply hbound
    · rw [extend_start,hx.1]; exact (abs_le.mp hs).2
    intro t ht
    refine ⟨_,hx.derivative ht,fun hp => ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right (hA ⟨t,ht⟩) (pow_nonneg hp 3)
    have h₂ := mul_le_mul_of_nonneg_right (hB ⟨t,ht⟩).2 (sq_nonneg (extend h x t))
    dsimp only at h₁ h₂
    linarith
  have hl : ∀ t ∈ Icc 0 T, -extend h x t ≤ K := by
    apply hbound (fun t => -extend h x t)
    · rw [extend_start,hx.1]; exact neg_le.mp (abs_le.mp hs).1
    intro t ht
    refine ⟨_,(hx.derivative ht).neg,fun hp => ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right (hA ⟨t,ht⟩) (pow_nonneg hp 3)
    have h₂ := mul_le_mul_of_nonneg_right (hB ⟨t,ht⟩).1 (sq_nonneg (extend h x t))
    dsimp only at h₁ h₂
    linarith
  apply (ContinuousMap.norm_le _ hK.le).mpr
  intro t
  rw [Real.norm_eq_abs,abs_le]
  have hl' := hl _ t.property
  have hu' := hu _ t.property
  rw [extend_at h x t.property] at hl' hu'
  exact ⟨neg_le.mp hl',hu'⟩

end Arc
end AbelChebyshev
end
