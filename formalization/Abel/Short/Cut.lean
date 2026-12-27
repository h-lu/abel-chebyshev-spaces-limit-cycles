module

public import Abel.Short.Layers

/-!
# Cutting the actual trajectory at time (sa)²

Use w = t/(sa)² and multiply the old amplitude by s. The outgoing
reciprocal amplitude in the original equation is then s times the
outgoing value of the short system. The tail sees the old coefficient.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Short
open Arc Inward Intercept Global Pulse

def cubicPart (s a : ℝ) : Arc 1 := scalar 1 (a^2) * coeff ((s*a)^2)

@[simp] theorem cubicPart_val (s a : ℝ) (w : Time) :
    cubicPart s a w = a^2 * ((s*a)^2*w.val-1) := by simp [cubicPart]

@[simp] theorem cubicPart_zero (a : ℝ) : cubicPart 0 a = plain a := by
  ext t; simp [plain]

@[simp] theorem cubicPart_one (s : ℝ) : cubicPart s 1 = coeff (s^2) := by
  ext t; simp

variable {s a x y r : ℝ} {B b g : Arc 1} {c : Coeff}

theorem narrow (h : (s*a)^2 ≤ 1) : MapsTo (fun t => (s*a)^2*t) (Icc 0 1) (Icc 0 1) := by
  intro t ht
  exact ⟨mul_nonneg (sq_nonneg _) ht.1,(mul_le_of_le_one_right (sq_nonneg _) ht.2).trans h⟩

theorem journey_eq (hβ : Journey 1 b r x y) (hr : 0 ≤ r)
    (he : ∀ t : Time, r ≤ t.val → b t = g t) : Journey 1 g r x y := by
  obtain ⟨X,hX,h₀,h₁,hp⟩ := hβ
  refine ⟨X,hX.congr (eqOn_refl _ _) ?_ (eqOn_refl _ _),h₀,h₁,hp⟩
  intro t ht
  have hm : t ∈ Icc (0:ℝ) 1 := ⟨hr.trans ht.1,ht.2⟩
  rw [ext_eq _ hm,ext_eq _ hm,ContinuousMap.neg_apply,ContinuousMap.neg_apply,he _ ht.1]

theorem cut (hs : 0 < s) (hx : 0 < x) (ht : (s*a)^2 ≤ 1)
    (hv : Valid (right (arc c))) (he : ∀ w : Time, B w = s*a^2*upper c ((s*a)^2*w.val)) :
    ExistsOn one_pos (1/x,cubicPart s a,-B) ∧ 0 < outgoing (cubicPart s a) B x ∧
      Journey 1 (right (arc c)) ((s*a)^2) (s * outgoing (cubicPart s a) B x)
        (Inward.terminal (right (arc c)) (1/(s*x))) := by
  have hh := journey (α:=1) (β:=right (arc c)) (mul_pos hs hx)
    (by rw [coeff_one]; exact hv.existsOn _)
  rw [run,coeff_one] at hh
  obtain ⟨X,hX,h₀,h₁,hp⟩ := hh
  have hX' : Segment (extArc (cubicPart s a)) (extArc (-B)) (Icc 0 1)
      (fun t => s * X ((s*a)^2*t)) := by
    apply hX.reparam s _ (fun _ => (s*a)^2) (narrow ht)
    · intro t _
      simpa using! (((hasDerivAt_id' t).const_mul ((s*a)^2)).hasDerivWithinAt (s:=Icc 0 1))
    · intro t h
      rw [ext_eq _ h,ext_eq _ (narrow ht h),cubicPart_val,coeff_apply,one_mul]
      change a^2 * ((s*a)^2*t-1) * s^2 = (s*a)^2 * ((s*a)^2*t-1)
      ring
    intro t h
    rw [ext_eq _ h,ext_eq _ (narrow ht h),ContinuousMap.neg_apply,ContinuousMap.neg_apply,he]
    change -(s*a^2*upper c ((s*a)^2*t)) * s = (s*a)^2 * -(upper c ((s*a)^2*t))
    ring
  obtain ⟨hh,hout⟩ := endpoint_of_segment hX' (r:=1/x) (by rw [mul_zero,h₀]; field_simp)
  have hpos := endpoint_positive hx hh
  refine ⟨hh,one_div_pos.mpr hpos,X,hX.restrict (Icc_subset_Icc_left (sq_nonneg _)),?_,h₁,
    fun _ h => hp _ ⟨(sq_nonneg _).trans h.1,h.2⟩⟩
  rw [outgoing,hout,mul_one]
  have hpp := hp _ ⟨sq_nonneg _,ht⟩
  field_simp

end AbelChebyshev.Short
end
