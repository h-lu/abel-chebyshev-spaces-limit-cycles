module

public import Abel.Orders
public import Mathlib.Order.SuccPred.ENat
public import Mathlib.Data.Fintype.BigOperators

/-!
# Interpolation constraints and analytic division at repeated sites
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace AbelChebyshev.Finite

def ManyOrders (D : Set ℝ) (f : ℝ → ℝ) (n : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → ℝ) (w : ι → ℕ),
    Function.Injective x ∧ (∀ i, x i ∈ D) ∧ (∑ i, w i) = n ∧
      ∀ i, (w i : ℕ∞) ≤ analyticOrderAt f (x i)

variable {D : Set ℝ} {f : ℝ → ℝ} {n : ℕ}

theorem ManyOrders.neg (h : ManyOrders D f n) : ManyOrders D (-f) n := by
  obtain ⟨ι,hi,x,w,hx,hD,hs,hw⟩ := h
  exact ⟨ι,hi,x,w,hx,hD,hs,fun i => by rw [analyticOrderAt_neg]; exact hw i⟩

theorem ManyOrders.divide (h : ManyOrders D f (n+1)) (ho : IsOpen D) :
    ∃ q ∈ D, f q = 0 ∧ ∀ g : ℝ → ℝ, AnalyticOnNhd ℝ g D →
      (∀ t ∈ D, f t = (t-q)*g t) → ManyOrders D g n := by
  classical
  obtain ⟨ι,hi,x,w,hx,hD,hs,hw⟩ := h
  obtain ⟨i,hi',hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne (Nat.succ_ne_zero _))
  have hne : analyticOrderAt f (x i) ≠ 0 := by
    intro he
    have hwi := hw i
    rw [he,nonpos_iff_eq_zero,Nat.cast_eq_zero] at hwi
    exact hp hwi
  refine ⟨x i,hD i,apply_eq_zero_of_analyticOrderAt_ne_zero hne,?_⟩
  intro g hg he
  have ord (j : ι) : analyticOrderAt f (x j) =
      analyticOrderAt (fun t => t - x i) (x j) + analyticOrderAt g (x j) := by
    have hq : AnalyticAt ℝ (fun t => t - x i) (x j) := analyticAt_id.sub analyticAt_const
    rw [← analyticOrderAt_fun_mul hq (hg _ (hD j))]
    exact analyticOrderAt_congr ((ho.eventually_mem (hD j)).mono fun t ht => he t ht)
  refine ⟨ι,hi,x,Function.update w i (w i - 1),hx,hD,?_,?_⟩
  · rw [Finset.sum_update_of_mem hi']
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hi'] at hs
    omega
  · intro j
    have hu := hw j
    rw [ord j] at hu
    by_cases hij : j = i
    · subst j
      rw [Function.update_self]
      rw [analyticOrderAt_id_sub_const_self,add_comm] at hu
      exact (ENat.add_le_add_iff_right (k := 1) (by simp)).mp
        (by rw [← Nat.cast_one (R := ℕ∞), ← Nat.cast_add, Nat.sub_add_cancel (by omega)]; exact hu)
    · rw [Function.update_of_ne hij]
      rwa [analyticOrderAt_id_sub_const_of_ne (hx.ne hij),zero_add] at hu

variable {ι : Type} [Fintype ι] {x : ι → ℝ} {w : ι → ℕ}

/-- The two conclusions needed for stability: no excess multiplicities and
no zeros outside the labelled sites. Empty weights are allowed. -/
theorem exhaust_orders (ha : AnalyticOnNhd ℝ f D)
    (hx : Function.Injective x) (hD : ∀ i, x i ∈ D)
    (hw : ∀ i, (w i : ℕ∞) ≤ analyticOrderAt f (x i))
    (bound : ¬ ManyOrders D f ((∑ i, w i)+1)) :
    (∀ i, analyticOrderAt f (x i) = w i) ∧
      ∀ t ∈ D, f t = 0 → t ∈ range x := by
  classical
  constructor
  · intro i
    refine le_antisymm (le_of_not_gt ?_) (hw _)
    intro hgt
    apply bound
    refine ⟨ι,inferInstance,x,Function.update w i (w i + 1),hx,hD,?_,?_⟩
    · rw [Finset.sum_update_of_mem (Finset.mem_univ _),
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) w]
      omega
    · intro j
      by_cases e : j = i
      · subst j
        rw [Function.update_self,Nat.cast_add,Nat.cast_one]
        exact ENat.natCast_add_one_le_iff.mpr hgt
      · rw [Function.update_of_ne e]
        exact hw _
  · intro t ht he
    by_contra hn
    apply bound
    let x' : Option ι → ℝ := fun i => i.elim t x
    let w' : Option ι → ℕ := fun i => i.elim 1 w
    refine ⟨Option ι,inferInstance,x',w',?_,?_,?_,?_⟩
    · rintro (_|i) (_|j) eq
      · rfl
      · exact False.elim (hn ⟨j,eq.symm⟩)
      · exact False.elim (hn ⟨i,eq⟩)
      · exact congrArg some (hx eq)
    · rintro (_|i)
      · exact ht
      · exact hD i
    · simp [Fintype.sum_option,w',add_comm]
    · rintro (_|i)
      · change ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt f t
        rw [Nat.cast_one]
        exact Order.one_le_iff_pos.mpr (pos_of_ne_zero ((ha t ht).analyticOrderAt_ne_zero.mpr he))
      · exact hw i

end AbelChebyshev.Finite
end
