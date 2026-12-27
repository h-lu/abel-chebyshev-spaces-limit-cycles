module

public import Abel.Initial.Sites

/-!
# Transporting the differential through the two untouched portions

At the middle input x the variation has a factor of order exactly
three at the ordinary site. Both other sites have a nonzero factor.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Initial.Patch
open Arc Smooth AbelChebyshev.Infinite

variable (D : Patch) {n : ℕ} (i : Site) (v : Params n)

def change (z : ℝ) := deriv (fun t : ℝ => D.value (D.g + t • D.dir n v) i z) 0
def seen := Quadratic.response (scalar 1 (-D.c)) (D.push v)
def multiplier := (deriv D.finish ∘ D.middle) * (D.middle ^ 2) * id

theorem change_eq {z : ℝ} (h : Trip D.g (D.startAt i) 1 (D.input i z)) :
    D.change i v z = (D.multiplier * D.seen v) (D.incoming i z) := by
  let x := D.incoming i z
  let C := scalar 1 (-D.c)
  let f := fun t : ℝ => endpoint (t • D.push v) C x
  obtain ⟨h₁,h₂⟩ := h.split (D.before i) (D.lr.trans D.hr)
  obtain ⟨hm,hr⟩ := h₂.split D.lr D.hr
  have hq : x ∈ Quadratic.domainQ C := by
    unfold Trip at hm
    rw [D.flat_A,D.middle_B] at hm
    exact hm
  have he : endpoint 0 C x = D.middle x := by
    rw [middle,out,D.flat_A,D.middle_B]
  have h₀ : f 0 = D.middle x := by simpa [f]
  have hd : HasDerivAt f (D.middle x ^ 2 * (x * D.seen v x)) 0 := by
    rw [← he]
    exact Quadratic.variation hq _
  have hl : Trip D.g D.r 1 (f 0) := h₀.symm ▸ (show Trip D.g D.r 1 (D.middle x) from hr)
  have hpost : HasDerivAt (D.finish ∘ f) (deriv D.finish (f 0) *
      (D.middle x ^ 2 * (x * D.seen v x))) 0 :=
    hl.analytic.differentiableAt.hasDerivAt.comp 0 hd
  have heq : (fun t : ℝ => D.value (D.g + t • D.dir n v) i z) =ᶠ[𝓝 0] D.finish ∘ f := by
    have ht : ContinuousAt (fun t : ℝ => (x,t • D.push v,C)) 0 := by fun_prop
    have hu : ExistsOn one_pos (x,(0:ℝ) • D.push v,C) := by rw [zero_smul]; exact hq
    filter_upwards [hd.continuousAt.eventually hl.stable,ht.eventually hu.local_solution.2]
      with t hv hu'
    let g := D.g + t • D.dir n v
    have ha : Connects (A g) B (D.startAt i) D.l (D.input i z) x := by
      apply (h₁.connects (D.before i)).congr _ (eqOn_refl _ _)
      intro s hs
      simp [g,D.dir_support v (.inl hs.2)]
    have hb : Connects (A g) B D.l D.r x (f t) := by
      apply (Connects.iff_block D.lr).mpr
      unfold g
      rw [D.middle_A,D.middle_B]
      exact ⟨hu',rfl⟩
    have hc : Connects (A g) B D.r 1 (f t) (D.finish (f t)) := by
      apply (hv.connects D.hr).congr _ (eqOn_refl _ _)
      intro s hs
      simp [g,D.dir_support v (.inr hs.1)]
    have hall := ha.trans (hb.trans hc D.lr.le D.hr.le) (D.before i).le (D.lr.trans D.hr).le
    exact ((Connects.iff_block ((D.before i).trans (D.lr.trans D.hr))).mp hall).2
  rw [change,(hpost.congr_of_eventuallyEq heq).deriv,h₀]
  simp only [multiplier,Pi.mul_apply,Pi.pow_apply,Function.comp_apply,id_eq,x]
  ring

theorem change_germ : D.change i v =ᶠ[𝓝 0] (D.multiplier * D.seen v) ∘ D.incoming i := by
  filter_upwards [(D.input_reg i).continuousAt.eventually (D.feasible_one i).stable] with z hz
  exact D.change_eq i v hz

theorem multiplier_reg : AnalyticAt ℝ D.multiplier (D.point i) :=
  (((D.to_right i).analytic.deriv.comp (D.middle_exists i).analytic).mul
    ((D.middle_exists i).analytic.pow 2)).mul analyticAt_id

theorem seen_reg : AnalyticAt ℝ (D.seen v) (D.point i) :=
  Quadratic.response_reg _ _ _ (D.points_in i)

theorem change_reg : AnalyticAt ℝ (D.change i v) 0 :=
  (((D.multiplier_reg i).mul (D.seen_reg i v)).comp (f:=D.incoming i)
    (D.incoming_reg i)).congr (D.change_germ i v).symm

def skip (i : Site) : ℕ := if i = none then 3 else 0

theorem multiplier_order : analyticOrderAt D.multiplier (D.point i) = skip i := by
  have hm : AnalyticAt ℝ D.middle (D.point i) := (D.middle_exists i).analytic
  have hf : AnalyticAt ℝ D.finish (D.middle (D.point i)) := (D.to_right i).analytic
  have hp : (deriv D.finish ∘ D.middle) (D.point i) ≠ 0 := (D.to_right i).positive.ne'
  have hd : deriv D.middle (D.point i) ≠ 0 := (D.middle_exists i).positive.ne'
  rw [multiplier,analyticOrderAt_mul ((hf.deriv.comp hm).mul (hm.pow 2)) analyticAt_id,
    analyticOrderAt_mul (hf.deriv.comp hm) (hm.pow 2),
    (hf.deriv.comp hm).analyticOrderAt_eq_zero.mpr hp,zero_add,analyticOrderAt_pow hm]
  by_cases h : i = none
  · have h₀ : D.middle (D.point i) = 0 := by rw [h,point_zero,middle_zero]
    rw [hm.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h₀ hd,h,point_zero,analyticOrderAt_id]
    norm_num [skip]
  · have hn : D.point i ≠ 0 := by rw [← D.point_zero]; exact D.points_inj.ne h
    rw [hm.analyticOrderAt_eq_zero.mpr (D.middle_ne (D.middle_exists i) hn),
      (show AnalyticAt ℝ id (D.point i) from analyticAt_id).analyticOrderAt_eq_zero.mpr hn]
    simp [skip,h]

theorem change_order : analyticOrderAt (D.change i v) 0 =
    (skip i : ℕ∞) + analyticOrderAt (D.seen v) (D.point i) := by
  rw [analyticOrderAt_congr (D.change_germ i v),analyticOrderAt_comp_of_deriv_ne_zero
    (D.incoming_reg i) (D.incoming_ne i)]
  change analyticOrderAt _ (D.point i) = _
  rw [analyticOrderAt_mul (D.multiplier_reg i) (D.seen_reg i v),D.multiplier_order i]

theorem seen_order {k : ℕ} (hz : ∀ j < k, iteratedDeriv (j + skip i) (D.change i v) 0 = 0) :
    (k:ℕ∞) ≤ analyticOrderAt (D.seen v) (D.point i) := by
  have h : (skip i : ℕ∞) ≤ analyticOrderAt (D.change i v) 0 := by
    rw [D.change_order]
    exact le_self_add
  have h' : ((skip i + k : ℕ):ℕ∞) ≤ analyticOrderAt (D.change i v) 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (D.change_reg i v)]
    intro j hj
    rcases lt_or_ge j (skip i) with hu|hu
    · exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (D.change_reg i v)).mp h j hu
    · simpa [Nat.sub_add_cancel hu] using hz (j-skip i) (by omega)
  rwa [D.change_order,Nat.cast_add,ENat.add_le_add_iff_left (by simp)] at h'

end AbelChebyshev.Initial.Patch
end
