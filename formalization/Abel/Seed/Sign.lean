module

public import Abel.Seed.Edge

/-!
# Separation of the opposite end to first order in the odd coefficient
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Arc Inward

def weight (t : ℝ) := 6/5 * Real.sqrt (s t) - Real.sqrt (s t)^3 / 3

theorem weight_d (t : Time) (ht : t.val ∈ Ioo (0:ℝ) 1) :
    HasDerivAt weight (G t / U t) t.val := by
  have hp := s_pos (Ioo_subset_Ioc_self ht)
  have hd := sqrt_d ht
  convert! ((hd.const_mul (6/5)).sub ((hd.pow 3).div_const 3)) using 1
  rw [G_val,U_apply]
  norm_num [Real.sq_sqrt hp.le]
  ring

def corr (b : Arc 1) : Arc 1 :=
  (2/15:ℝ) • ((6:ℝ) • (b * atom id continuousOn_id) -
    b * atom (fun x => x^2) (by fun_prop))

theorem by_parts (b : Arc 1) (t : ℝ) (ht : t ∈ Ioo 0 1) :
    HasDerivAt (fun x => weight x * extend one_pos (prim one_pos (U*b)) x)
      (extend one_pos (Y b + corr b) t) t := by
  let u : Time := ⟨t,Ioo_subset_Icc_self ht⟩
  have hd := (D_prim one_pos (U*b) t u.property).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  convert! (weight_d u ht).mul hd using 1
  rw [extend_at _ _ u.property,extend_at _ _ u.property,extend_at _ _ u.property]
  change (Y b + corr b) u = G u / U u * prim one_pos (U*b) u + weight u * (U*b) u
  have hp : 0 < U u := (U_apply u).symm ▸ Real.sqrt_pos.mpr (s_pos (Ioo_subset_Ioc_self ht))
  have he : G u / U u * prim one_pos (U*b) u = U u * G u * H b u := by
    rw [← H_eq]
    field_simp
  rw [he]
  simp only [Y,corr,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
    ContinuousMap.sub_apply,smul_eq_mul,atom_apply,id,weight,← U_apply]
  linear_combination b u * velocity_odd u +
    b u * (1/3*(U u^2 + s u.val)-6/5) * U_sq u

theorem mix_formula (b : Arc 1) :
    Inward.mixed G b high + total one_pos (corr b) =
      13/15 * total one_pos (U*b) := by
  have he := primitive (by unfold weight; fun_prop) (by_parts b) (stop one_pos)
  rw [show (stop one_pos).val = 1 from rfl,extend_stop,extend_start,prim_start,mul_zero,sub_zero,
    show weight 1 = 13/15 by norm_num [weight,s]] at he
  rw [mixed_high,← map_add]
  exact he

theorem mixed_sign : Inward.mixed G (P 5) high < 0 := by
  have hz : total one_pos (U*P 5) = 0 := by
    rw [mul_comm]
    simpa [integral,U] using (integral_high (j:=5) (by decide))
  have he := mix_formula (P 5)
  rw [hz,mul_zero,corr,map_smul,map_sub,map_smul,smul_eq_mul,smul_eq_mul] at he
  linarith [mixed]

theorem separated :
    0 < Inward.mixed G (P 5) low - Inward.mixed G (P 5) high := by
  rw [mixed_low]
  linarith [mixed_sign]

end AbelChebyshev.Seed
end
