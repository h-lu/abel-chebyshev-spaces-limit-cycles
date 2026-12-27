module

public import Abel.Bounded.Coefficients

/-!
# Actual solutions and the domain of the return

The initial coordinate is determined by the central amplitude on
the left half. Uniqueness at the other end of a segment makes this
parameterization exhaustive, including for solutions not closed.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev
open Arc

theorem Connects.unique_left {A B : ℝ → ℝ} {l r x y z : ℝ}
    (h : Connects A B l r x z) (h' : Connects A B l r y z)
    (hl : l < r) (ha : Continuous A) (hb : Continuous B) : x = y := by
  let C : C(ℝ,ℝ) := ⟨A,ha⟩
  let D : C(ℝ,ℝ) := ⟨B,hb⟩
  obtain ⟨hx,ex⟩ := (Connects.iff_block (A:=C) (B:=D) hl).mp h
  obtain ⟨hy,ey⟩ := (Connects.iff_block (A:=C) (B:=D) hl).mp h'
  have he := hx.flow_ivp.diff hy.flow_ivp (stop one_pos)
  unfold endpoint at ex ey
  rw [ex,ey,sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right (Real.exp_ne_zero _))

namespace Bounded.Pair
open Smooth AbelChebyshev.Infinite
variable (P : Pair) {T c : ℝ}

def initial (x : ℝ) := final P.f (x/P.S)
def delta (T : ℝ) := displacement T (P.cubic T) (P.affine T)

theorem facts (ht : 0 < T) : ReturnFacts T (P.cubic T) (P.affine T) :=
  returnFacts ht (P.cubic_smooth T).continuous.continuousOn
    (P.affine_smooth T).continuous.continuousOn

theorem center_exists (ht : 0 < T) : ∃ c ∈ Ioo 0 T, P.time T c = 0 := by
  have hc : Continuous (P.time T) := by unfold time; fun_prop
  exact intermediate_value_Ioo ht.le hc.continuousOn (show (0:ℝ) ∈ Ioo (P.time T 0)
    (P.time T T) by rw [P.time_zero,P.time_end ht]; exact ⟨by norm_num,Real.sqrt_pos.mpr P.pos⟩)

theorem raw_left {u : ℝ} (hu : u ≤ 0) :
    P.raw u = 2*u * A P.f (u^2) := by
  rw [raw,tail,tail,half_left _ _ hu,(Flat.of_compact P.cf).right _ (by linarith),A_apply,
    show (-1*u)^2 / 1 = u^2 by ring]
  ring

theorem raw_right {u : ℝ} (hu : 0 ≤ u) :
    P.raw u = 2*u*P.S * A P.g (u^2/P.S) := by
  have := P.pos
  rw [raw,tail,tail,half_left 1 _ (by linarith),(Flat.of_compact P.cg).right _ hu,A_apply]
  field_simp
  ring

theorem square_deriv (T t : ℝ) :
    HasDerivAt (fun y => (P.time T y)^2) (2*(P.time T t)*P.speed T) t := by
  have hd : HasDerivAt (P.time T) (P.speed T) t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul (P.speed T)).add_const (-1))
  simpa using! hd.pow 2

theorem connect_left (ht : 0 < T) (hc : c ∈ Ioo 0 T) (he : P.time T c = 0) (x : ℝ) :
    Connects (P.cubic T) (P.affine T) 0 c (P.initial x) (x/P.S) := by
  obtain ⟨y,hy,hy₀,hy₁⟩ := P.left.good.connects le_rfl one_pos (x/P.S)
  have hl (t) (h : t ∈ Icc 0 c) : P.time T t ≤ 0 :=
    ((P.time_mono ht).monotone h.2).trans_eq he
  refine ⟨fun t => y ((P.time T t)^2),hy.retime _ (fun t => 2*P.time T t*P.speed T)
    ?_ (fun t _ => (P.square_deriv T t).hasDerivWithinAt) ?_ ?_,?_,?_⟩
  · intro t h
    have hh := P.time_mem ht (Icc_subset_Icc_right hc.2.le h)
    exact ⟨sq_nonneg _,by nlinarith [hl t h,hh.1]⟩
  · intro t h
    rw [cubic,P.raw_left (hl _ h)]
    ring
  · intro t _
    rw [affine,B_apply]
    ring
  · dsimp only
    rw [P.time_zero,show (-1:ℝ)^2 = 1 by norm_num,hy₁]; rfl
  · simpa [he] using hy₀

theorem connect_right (ht : 0 < T) (hc : c ∈ Ioo 0 T) (he : P.time T c = 0) (x : ℝ) :
    Connects (P.cubic T) (P.affine T) c T (x/P.S) (final P.g x/P.S) := by
  obtain ⟨y,hy,hy₀,hy₁⟩ := P.right.connects le_rfl one_pos x
  have hp := P.pos
  have hl (t) (h : t ∈ Icc c T) : 0 ≤ P.time T t :=
    he.symm.trans_le ((P.time_mono ht).monotone h.1)
  refine ⟨fun t => P.S⁻¹ * y ((P.time T t)^2/P.S),
    hy.reparam P.S⁻¹ _ (fun t => 2*P.time T t*P.speed T/P.S)
      ?_ (fun t _ => ((P.square_deriv T t).div_const P.S).hasDerivWithinAt) ?_ ?_,?_,?_⟩
  · intro t h
    have hh := P.time_mem ht (Icc_subset_Icc_left hc.1.le h)
    exact ⟨div_nonneg (sq_nonneg _) hp.le,(div_le_one hp).mpr
      ((pow_le_pow_left₀ (hl t h) hh.2 2).trans_eq (Real.sq_sqrt hp.le))⟩
  · intro t h
    rw [cubic,P.raw_right (hl _ h)]
    field_simp
  · intro t _
    rw [affine,B_apply]
    ring
  · simp [he,hy₀,div_eq_inv_mul]
  · dsimp only
    rw [P.time_end ht,Real.sq_sqrt hp.le,div_self hp.ne',hy₁,div_eq_inv_mul]
    rfl

theorem transfer (ht : 0 < T) (x : ℝ) :
    P.initial x ∈ domain T (P.cubic T) (P.affine T) ∧
      P.delta T (P.initial x) = (final P.g - target P.S P.f) x / P.S := by
  obtain ⟨c,hc,he⟩ := P.center_exists ht
  obtain ⟨y,hy,hy₀,hy₁⟩ := (P.connect_left ht hc he x).trans (P.connect_right ht hc he x)
    hc.1.le hc.2.le
  have h : Solves T (P.cubic T) (P.affine T) (P.initial x) y := ⟨hy₀,hy.cont,hy⟩
  refine ⟨⟨y,h⟩,?_⟩
  rw [delta,displacement,← ((P.facts ht).1 _ _ h).1,hy₁,Pi.sub_apply,target,sub_div,
    mul_div_cancel_left₀ _ P.pos.ne']
  rfl

theorem domain_range (ht : 0 < T) :
    domain T (P.cubic T) (P.affine T) = range P.initial := by
  ext r
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨c,hc,he⟩ := P.center_exists ht
    have h : Connects (P.cubic T) (P.affine T) 0 c r (y c) :=
      ⟨y,Segment.restrict hy.2.2 (Icc_subset_Icc_right hc.2.le),hy.1,rfl⟩
    have hl := P.connect_left ht hc he (P.S * y c)
    rw [mul_div_cancel_left₀ _ P.pos.ne'] at hl
    exact ⟨_,hl.unique_left h hc.1 (P.cubic_smooth T).continuous (P.affine_smooth T).continuous⟩
  · rintro ⟨x,rfl⟩
    exact (P.transfer ht x).1

end Bounded.Pair
end AbelChebyshev
end
