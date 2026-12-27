module

public import Abel.Bounded.Domain
public import Abel.Smooth.Leading

/-!
# Orders and signs in the original initial coordinate
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Bounded.Pair
open Smooth AbelChebyshev.Infinite

variable (P : Pair) {T z : ℝ} {k m : ℕ} {i : Bool}

theorem at_zero (ht : 0 < T) (hk : 0 < k)
    (ho : analyticOrderAt (final P.g - target P.S P.f) 0 = k) :
    AtOrder T (P.cubic T) (P.affine T) 0 k := by
  have hh := (P.right.final_analytic 0).sub (target_reg P.left.good P.S 0)
  have he : P.delta T ∘ P.initial =ᶠ[𝓝 0] (final P.g - target P.S P.f) * (fun _ => P.S⁻¹) :=
    Eventually.of_forall fun x => ((P.transfer ht x).2).trans (div_eq_mul_inv _ _)
  have ha : AnalyticAt ℝ (P.delta T) (P.initial 0) := (P.facts ht).analytical _ (P.transfer ht _).1
  have hv := (transport ha (P.initial_reg 0) (P.initial_positive 0).ne' hh analyticAt_const
    (inv_ne_zero P.pos.ne') he ho).1
  rw [P.initial_zero] at hv
  exact (P.facts ht).exactOrder.mpr ⟨(P.facts ht).2.1,hk,hv⟩

theorem divided (i : Bool) (m : ℕ) (hz : 0 < z) (ht : 0 < T) :
    P.delta T ∘ P.node i =ᶠ[𝓝 z]
      quotient (target P.S P.f) i m (slice P.g) * (fun t => t^m/P.S) := by
  filter_upwards [lt_mem_nhds hz] with w hw
  have hh : 0 < w := hw
  rw [Function.comp_apply,node,(P.transfer ht _).2,Pi.mul_apply,quotient,
    observed_eq (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩),Pi.sub_apply]
  change (final P.g _ - _) / _ = (final P.g _ - _) / _ * _
  rw [← mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hh.ne')]

theorem orientation (i : Bool) (k : ℕ) (s : Sign) : s.val * (-sign i)^k ≠ 0 :=
  mul_ne_zero (by rcases s.property with h|h <;> rw [h] <;> norm_num)
    (pow_ne_zero _ (neg_ne_zero.mpr (sign_ne _)))

theorem hit_derivative {F : ℝ → ℝ} {s : Sign} {u : Arc 1}
    (hh : measure F i m k z u = lastJet k (z*(s.val * (-sign i)^k))) :
    factor m k * iteratedDeriv k (quotient F i m u) z = z*(s.val * (-sign i)^k) := by
  simpa [Infinite.measure,lastJet] using congrFun hh (Fin.last k)

theorem hit_order {F : ℝ → ℝ} {s : Sign} {u : Arc 1} (hz : 0 < z)
    (ha : AnalyticAt ℝ (quotient F i m u) z)
    (hh : measure F i m k z u = lastJet k (z*(s.val * (-sign i)^k))) :
    analyticOrderAt (quotient F i m u) z = k := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero ha]
  refine ⟨fun j hj => ?_,right_ne_zero_of_mul ((hit_derivative hh).trans_ne
    (mul_ne_zero hz.ne' (orientation i k s)))⟩
  have he := congrFun hh ⟨j,by omega⟩
  simp only [Infinite.measure,lastJet,ite_eq_right hj.ne] at he
  exact (mul_eq_zero.mp he).resolve_left (factor_pos _ _).ne'

theorem orient_sign {F : ℝ → ℝ} {s : Sign} {u : Arc 1} {c D : ℝ}
    (hz : 0 < z) (hc : 0 < c)
    (hh : measure F i m k z u = lastJet k (z*(s.val * (-sign i)^k)))
    (hd : D * (-sign i*c)^k = iteratedDeriv k (quotient F i m u) z * (z^m/P.S)) :
    Real.sign (D / k.factorial) = s.val := by
  have he := hit_derivative hh
  have hp := P.pos
  have hf := factor_pos m k
  have hr : D * ((factor m k * c^k) * P.S) = z^(m+1) * s.val := by
    apply mul_right_cancel₀ (pow_ne_zero k (neg_ne_zero.mpr (sign_ne i)))
    rw [mul_pow] at hd
    calc
      _ = D * ((-sign i)^k*c^k) * factor m k * P.S := by ring
      _ = factor m k * iteratedDeriv k (quotient F i m u) z * z^m := by
        rw [hd]
        field_simp
      _ = _ := by rw [he]; ring
  have he' := (eq_div_iff (show factor m k * c^k * P.S ≠ 0 by positivity)).mpr hr
  rw [he']
  rcases s.property with hs|hs
  · rw [hs,Real.sign_of_neg]
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (pow_pos hz _) (by norm_num)) (by positivity)) (by positivity)
  · rw [hs,Real.sign_of_pos (by positivity)]

theorem cycle (ht : 0 < T) (hz : 0 < z) (hk : 1 ≤ k) {s : Sign}
    (hh : Hit (target P.S P.f) i k (s.val * (-sign i)^k) z (slice P.g)) :
    Cycle T (P.cubic T) (P.affine T) (P.node i z) k ∧
      leadingSign T (P.cubic T) (P.affine T) (P.node i z) k = s.val := by
  obtain ⟨m,hm⟩ := hh
  obtain ⟨c,hc,hd⟩ := P.node_deriv i hz
  have hn := hd.trans_ne (mul_ne_zero (neg_ne_zero.mpr (sign_ne i)) hc.ne')
  have hv : P.node i z ∈ domain T (P.cubic T) (P.affine T) := (P.transfer ht _).1
  have hu : AnalyticAt ℝ (fun t => t^m/P.S) z :=
    (analyticAt_id.pow _).div analyticAt_const P.pos.ne'
  have hq := regular_slice ((aim P.left P.pos).quotient_reg P.right hz i m)
  obtain ⟨ho,he⟩ := transport ((P.facts ht).analytical _ hv) (P.node_reg i hz) hn hq hu
    (div_pos (pow_pos hz m) P.pos).ne' (P.divided i m hz ht) (hit_order hz hq hm)
  rw [hd] at he
  exact ⟨⟨right_ne_zero_of_mul (P.node_sign i hz).ne',
    (P.facts ht).exactOrder.mpr ⟨hv,hk,ho⟩⟩,P.orient_sign hz hc hm he⟩

end AbelChebyshev.Bounded.Pair
end
