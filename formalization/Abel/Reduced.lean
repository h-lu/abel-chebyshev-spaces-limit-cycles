module

public import Abel.Orders

/-!
# Reduced displacement (2.1) and multiplicities

For a solution x put g = B + A x and z = x - r - r x ∫g. Then
z' = (xg)z with zero initial value. This proof avoids singular reciprocals
and gives a single identity that also holds at the origin.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AbelChebyshev
namespace Arc
variable {T : ℝ} (h : 0 < T)

def total : Arc T →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ (stop h)).comp (prim h)

theorem total_apply (g : Arc T) : total h g = ∫ t in (0 : ℝ)..T, extend h g t := rfl

theorem total_scalar (r : ℝ) : total h (scalar T r) = T * r := by
  have e : extend h (scalar T r) = fun _ => r := funext fun _ => scalar_apply _ _
  rw [total_apply, e, intervalIntegral.integral_const]
  simp

def reduced (a b : Arc T) (r : ℝ) : ℝ :=
  total h (b + a * flow h (r,a,b))

variable {h} {r : ℝ} {a b x : Arc T}

theorem IVP.identity (hx : IVP h a b r x) (t : Icc (0 : ℝ) T) :
    x t - r = r * x t * prim h (b+a*x) t := by
  let g := b + a*x
  let z := x - scalar T r - scalar T r*x*prim h g
  have hd : D h z (x*g*z) :=
    ((hx.2.sub (D_scalar h r)).sub (((D_scalar h r).mul hx.2).mul (D_prim h g))).congr
      (by unfold z g; ring)
  have hs : z (start h) = 0 := by simp [z,hx.1]
  have hz := hd.homogeneous t
  rw [hs, zero_mul] at hz
  apply sub_eq_zero.mp
  simpa [z,g] using hz

theorem ExistsOn.reduced_identity (hp : ExistsOn h (r,a,b)) :
    flow h (r,a,b) (stop h) - r = r * flow h (r,a,b) (stop h) * reduced h a b r :=
  hp.flow_ivp.identity _

theorem ExistsOn.reduced_analytic (hp : ExistsOn h (r,a,b)) :
    AnalyticAt ℝ (reduced h a b) r :=
  ((total h).analyticAt _).comp
    (analyticAt_const.add (analyticAt_const.mul hp.fixed.1))

theorem reduced_zero (h : 0 < T) (a b : Arc T) :
    reduced h a b 0 = total h b := by
  simp [reduced, (ivp_zero h a b).flow_eq]

end Arc

open Arc
variable {T : ℝ} (h : 0 < T) {A B : ℝ → ℝ}
  (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))

theorem displacement_eq_reduced {r : ℝ} (hr : r ∈ domain T A B) :
    displacement T A B r = r * terminal T A B r * reduced h (ofOn hA) (ofOn hB) r := by
  rw [displacement, terminal_eq h hA hB]
  exact ((domain_iff h hA hB).mp hr).reduced_identity

theorem closed_iff_reduced {r : ℝ} (hr : r ≠ 0) :
    r ∈ closed T A B ↔ r ∈ domain T A B ∧ reduced h (ofOn hA) (ofOn hB) r = 0 := by
  have hf := returnFacts h hA hB
  constructor
  · intro hc
    have hd := ReturnFacts.closedInDomain hc
    have hd' := hf.noExtraFixed.mpr hc
    have he := sub_eq_zero.mp hd'
    rw [displacement_eq_reduced h hA hB hd, he] at hd'
    exact ⟨hd,(mul_eq_zero.mp hd').resolve_left (mul_ne_zero hr hr)⟩
  · rintro ⟨hd,he⟩
    apply hf.noExtraFixed.mp
    rw [displacement_eq_reduced h hA hB hd, he, mul_zero]

theorem order_displacement {r : ℝ} (hr : r ∈ domain T A B) :
    analyticOrderAt (displacement T A B) r =
      (if r = 0 then 2 else 0) + analyticOrderAt (reduced h (ofOn hA) (ofOn hB)) r := by
  have hf := returnFacts h hA hB
  have ht := hf.2.2.2.2.1 r hr
  have hg := ((domain_iff h hA hB).mp hr).reduced_analytic
  have he : displacement T A B =ᶠ[𝓝 r] id * terminal T A B * reduced h (ofOn hA) (ofOn hB) :=
    (hf.2.2.1.eventually_mem hr).mono fun _ hs => displacement_eq_reduced h hA hB hs
  rw [analyticOrderAt_congr he, analyticOrderAt_mul (analyticAt_id.mul ht) hg,
    analyticOrderAt_mul analyticAt_id ht]
  by_cases h0 : r = 0
  · subst r
    rw [ht.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hf.zero_terminal
      (hf.2.2.2.2.2.1 _ hr).ne', analyticOrderAt_id, ite_eq_left rfl, one_add_one_eq_two]
  · have hn : terminal T A B r ≠ 0 := by
      rw [← hf.zero_terminal]
      exact hf.returnOrder.2.1.injOn.ne hr hf.2.1 h0
    rw [ht.analyticOrderAt_eq_zero.mpr hn, analyticAt_id.analyticOrderAt_eq_zero.mpr h0,
      ite_eq_right h0, add_zero]

theorem atOrder_origin {n : ℕ}
    (ho : analyticOrderAt (reduced h (ofOn hA) (ofOn hB)) 0 = n) :
    AtOrder T A B 0 (n+2) := by
  have hf := returnFacts h hA hB
  refine hf.exactOrder.mpr ⟨hf.2.1, by omega, ?_⟩
  rw [order_displacement h hA hB hf.2.1, ite_eq_left rfl, ho, Nat.cast_add, add_comm]
  norm_num

include hA in
theorem atOrder_two (hne : total h (ofOn hB) ≠ 0) : AtOrder T A B 0 2 := by
  apply atOrder_origin h hA hB (n := 0)
  rw [Nat.cast_zero]
  exact analyticOrderAt_eq_zero.mpr (.inr (by rwa [reduced_zero]))

theorem cycle_of_reduced {r : ℝ} {m : ℕ} (hne : r ≠ 0) (hr : r ∈ domain T A B)
    (hm : 0 < m) (ho : analyticOrderAt (reduced h (ofOn hA) (ofOn hB)) r = m) :
    Cycle T A B r m := by
  refine ⟨hne,(returnFacts h hA hB).exactOrder.mpr ⟨hr,hm,?_⟩⟩
  rw [order_displacement h hA hB hr, ite_eq_right hne, zero_add, ho]

end AbelChebyshev
end
