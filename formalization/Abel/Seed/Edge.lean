module

public import Abel.Seed.Variation

/-!
# Mixed response at the two infinite ends
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Arc Inward

def U := atCoord high w
def H (b : Arc 1) := atCoord high (Inward.J (along b))
def odd (x : ℝ) := x/5 + x^3
def G : Arc 1 := ⟨fun t => odd (1-t.val),by unfold odd; fun_prop⟩

@[simp] theorem U_apply (t : Time) : U t = Real.sqrt (s t.val) := w_high t
@[simp] theorem U_sq (t : Time) : U t ^ 2 = s t.val := by rw [U_apply,Real.sq_sqrt (s_mem t.property).1]
@[simp] theorem G_apply (t : Time) : G t = odd (1-t.val) := rfl

theorem G_val (t : Time) : G t = (1-t.val)*(6/5 - s t.val) := by
  rw [G_apply,odd,s]; ring

theorem H_eq (b : Arc 1) (t : Time) :
    U t ^ 2 * H b t = prim one_pos (U*b) t := by
  have h := J_eq (along b) (high,t)
  have he : (w*along b).curry high = U*b := by ext t; rfl
  rw [Inward.integral,he] at h
  exact h

theorem velocity_high (b : Arc 1) (t : Time) :
    velocity b (high,t) = H b t := by
  rw [velocity,ContinuousMap.mul_apply,rMap_apply,show high.val = 1 from rfl,one_mul]; rfl

theorem velocity_low (b : Arc 1) (t : Time) : velocity b (low,t) = -H b t := by
  have he : (w*along b).curry low = (w*along b).curry high := by ext; simp
  rw [velocity,ContinuousMap.mul_apply,rMap_apply,show low.val = -1 from rfl,neg_one_mul]
  change -(Inward.integral (along b) (low,t)/w (low,t)^2) =
    -(Inward.integral (along b) (high,t)/w (high,t)^2)
  simp only [Inward.integral,he,w_low,w_high]

def Y (b : Arc 1) := U*(b * H G + G * H b)

theorem mixed_high (b : Arc 1) : Inward.mixed G b high = total one_pos (Y b) := by
  rw [Inward.mixed,atEnd_apply,J_stop]
  congr 1
  ext t
  simp only [ContinuousMap.curry_apply,ContinuousMap.mul_apply,ContinuousMap.add_apply,along_apply,
    velocity_high,Y]
  rfl

theorem mixed_low (b : Arc 1) : Inward.mixed G b low = -(Inward.mixed G b high) := by
  rw [mixed_high,← map_neg,Inward.mixed,atEnd_apply,J_stop]
  congr 1
  ext t
  simp [velocity_low,Y]
  ring

theorem primitive {f : ℝ → ℝ} {b : Arc 1} (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ t ∈ Ioo 0 1, HasDerivAt f (extend one_pos b t) t) (t : Time) :
    prim one_pos b t = f t.val - f 0 := by
  rw [prim_apply]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.property.1
    (hc.mono (Icc_subset_Icc_right t.property.2)) (fun x hx =>
      hd x ⟨hx.1,hx.2.trans_le t.property.2⟩)
    ((continuous_extend one_pos b).intervalIntegrable _ _)

theorem sqrt_d {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => Real.sqrt (s x)) ((1-t)/Real.sqrt (s t)) t := by
  convert! (s_deriv t).sqrt (s_pos (Ioo_subset_Ioc_self ht)).ne' using 1
  ring

def anti (t : ℝ) := (2/5:ℝ)*(Real.sqrt (s t))^3 - (Real.sqrt (s t))^5/5

theorem anti_d (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    HasDerivAt anti (extend one_pos (U*G) t) t := by
  have hd := sqrt_d ht
  convert! (((hd.pow 3).const_mul (2/5)).sub ((hd.pow 5).div_const 5)) using 1
  have hp := s_pos (Ioo_subset_Ioc_self ht)
  have hh := Real.sqrt_pos.mpr hp
  rw [extend_at _ _ (Ioo_subset_Icc_self ht),ContinuousMap.mul_apply,U_apply,G_val]
  norm_num
  field_simp
  linear_combination (1-t)*5 * (Real.sq_sqrt hp.le)

theorem velocity_odd (t : Time) :
    U t * H G t = 2/5 * s t.val - s t.val^2 / 5 := by
  have he := primitive (f:=anti) (by unfold anti; fun_prop) anti_d t
  rw [← H_eq,show anti 0 = 0 by norm_num [anti,s],sub_zero] at he
  by_cases h : U t = 0
  · rw [← U_sq,h]; norm_num
  apply mul_left_cancel₀ h
  rw [← U_sq,← mul_assoc,← sq,he,anti,← U_apply]; ring

end AbelChebyshev.Seed
end
