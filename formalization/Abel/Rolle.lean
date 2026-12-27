module

public import Abel.Definitions
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Tactic

/-!
# Rolle's theorem with weighted zeros, including the two endpoints

Witnesses are finite sets with positive integral weights. The extra lower
bound on the locations lets us add the lost multiplicities and new interior
zeros without any repeated point. There is no upper cap on the weights.
-/

@[expose] public noncomputable section
open Set
open scoped ContDiff
namespace AbelChebyshev

def Vanishes (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) (m : ℕ) : Prop :=
  ∀ j < m, iteratedDerivWithin j f I x = 0

def ZerosFrom (I : Set ℝ) (f : ℝ → ℝ) (l : ℝ) (n : ℕ) : Prop :=
  ∃ (s : Finset ℝ) (w : ℝ → ℕ), n ≤ ∑ x ∈ s, w x ∧
    ∀ x ∈ s, l ≤ x ∧ x ∈ I ∧ 0 < w x ∧ Vanishes I f x (w x)

abbrev ManyZeros (a b : ℝ) (f : ℝ → ℝ) (n : ℕ) := ZerosFrom (Icc a b) f a n

variable {a b l u x y : ℝ} {I : Set ℝ} {f g : ℝ → ℝ} {m n : ℕ}

theorem Vanishes.value (hz : Vanishes I f x n) (hn : 0 < n) : f x = 0 := by
  simpa using hz 0 hn

theorem Vanishes.one (hz : f x = 0) : Vanishes I f x 1 := by
  intro j hj
  obtain rfl : j = 0 := by omega
  simpa

theorem Vanishes.deriv (hz : Vanishes I f x n) :
    Vanishes I (derivWithin f I) x (n-1) := by
  intro j hj
  rw [← iteratedDerivWithin_succ']
  exact hz _ (by omega)

theorem Vanishes.congr (hz : Vanishes I f x n) (hx : x ∈ I) (he : EqOn f g I) :
    Vanishes I g x n :=
  fun _ hj => (iteratedDerivWithin_congr he hx).symm.trans (hz _ hj)

theorem Vanishes.mul (hz : Vanishes I f x n) (hx : x ∈ I)
    (hu : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I) :
    Vanishes I (f*g) x n := by
  intro j hj
  rw [iteratedDerivWithin_mul hx hu ((hf x hx).of_le (by simp)) ((hg x hx).of_le (by simp))]
  apply Finset.sum_eq_zero
  intro i hi
  have il := Finset.mem_range.mp hi
  rw [hz i (by omega), mul_zero, zero_mul]

namespace ZerosFrom

theorem zero (I : Set ℝ) (f : ℝ → ℝ) (l : ℝ) : ZerosFrom I f l 0 :=
  ⟨∅, fun _ => 0, by simp⟩

theorem mono (hz : ZerosFrom I f u n) (hl : l ≤ u) (hm : m ≤ n) : ZerosFrom I f l m := by
  obtain ⟨s,w,hs,hw⟩ := hz
  exact ⟨s,w,hm.trans hs,fun x hx => ⟨hl.trans (hw x hx).1, (hw x hx).2⟩⟩

theorem congr (hz : ZerosFrom I f l n) (he : EqOn f g I) : ZerosFrom I g l n := by
  obtain ⟨s,w,hs,hw⟩ := hz
  refine ⟨s,w,hs,fun x hx => ?_⟩
  obtain ⟨hl,hi,hp,hv⟩ := hw x hx
  exact ⟨hl,hi,hp,hv.congr hi he⟩

theorem root (hz : ZerosFrom I f l n) (hn : 0 < n) : ∃ x ∈ I, f x = 0 := by
  obtain ⟨s,w,hs,hw⟩ := hz
  obtain ⟨x,hx⟩ := Finset.nonempty_of_ne_empty (s := s) (by
    rintro rfl; simp at hs; omega)
  obtain ⟨_,hi,hp,hv⟩ := hw x hx
  exact ⟨x,hi,hv.value hp⟩

theorem prepend (hz : ZerosFrom I f u n) (hlt : x < u) (hx : x ∈ I)
    (hv : Vanishes I f x m) : ZerosFrom I f x (m+n) := by
  by_cases hm : m = 0
  · exact hz.mono hlt.le (by omega)
  obtain ⟨s,w,hs,hw⟩ := hz
  have hn : x ∉ s := fun h => hlt.not_ge (hw x h).1
  refine ⟨insert x s,Function.update w x m,?_,?_⟩
  · rw [Finset.sum_insert hn, Function.update_self, Finset.sum_update_of_notMem hn]
    omega
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · rw [Function.update_self]
      exact ⟨le_rfl,hx,Nat.pos_of_ne_zero hm,hv⟩
    · have h := hlt.trans_le (hw t ht).1
      rw [Function.update_of_ne h.ne']
      exact ⟨h.le,(hw t ht).2⟩

/-- Transfer a multiplicity certificate across a smooth nonvanishing factor. -/
theorem cancel (hz : ZerosFrom I (f*g) l n) (hu : UniqueDiffOn ℝ I)
    (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I) (hne : ∀ x ∈ I, g x ≠ 0) :
    ZerosFrom I f l n := by
  obtain ⟨s,w,hs,hw⟩ := hz
  refine ⟨s,w,hs,fun t ht => ?_⟩
  obtain ⟨hl,hi,hp,hv⟩ := hw t ht
  refine ⟨hl,hi,hp, (hv.mul hi hu (hf.mul hg) (hg.inv hne)).congr hi ?_⟩
  intro x hx
  simp [hne x hx]

theorem rolle_aux (hf : DifferentiableOn ℝ f (Icc a b))
    (s : Finset ℝ) (w : ℝ → ℕ)
    (hw : ∀ x ∈ s, x ∈ Icc a b ∧ 0 < w x ∧ Vanishes (Icc a b) f x (w x))
    (hl : ∀ x ∈ s, l ≤ x) :
    ZerosFrom (Icc a b) (derivWithin f (Icc a b)) l ((∑ x ∈ s, w x) - 1) := by
  induction s using Finset.induction_on_min generalizing l with
  | empty => simpa using zero (Icc a b) (derivWithin f (Icc a b)) l
  | insert x s hlt ih =>
    have hnot : x ∉ s := fun hx => (hlt x hx).false
    obtain ⟨hx,hp,hv⟩ := hw x (Finset.mem_insert_self _ _)
    have lx := hl x (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hnot]
    rcases s.eq_empty_or_nonempty with rfl | hn
    · exact ((zero _ _ (x+1)).prepend (lt_add_one _) hx hv.deriv).mono lx (by simp)
    let y := s.min' hn
    have hy : y ∈ s := s.min'_mem hn
    have xy := hlt y hy
    have hs := fun t ht => hw t (Finset.mem_insert_of_mem ht)
    obtain ⟨hyI,hyP,hyV⟩ := hs y hy
    have inc : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hyI.2
    obtain ⟨z,hz,hz0⟩ := exists_hasDerivAt_eq_zero (f' := derivWithin f (Icc a b)) xy
      (hf.continuousOn.mono inc) ((hv.value hp).trans (hyV.value hyP).symm)
      (fun t ht => (hf t (inc (Ioo_subset_Icc_self ht))).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds (hx.1.trans_lt ht.1) (ht.2.trans_le hyI.2)))
    have prev := ih hs (l := y) (fun t ht => s.min'_le t ht)
    have mid := prev.prepend hz.2 (inc (Ioo_subset_Icc_self hz)) (Vanishes.one hz0)
    exact (mid.prepend hz.1 hx hv.deriv).mono lx (by omega)

theorem rolle (hz : ManyZeros a b f (n+1)) (hf : DifferentiableOn ℝ f (Icc a b)) :
    ManyZeros a b (derivWithin f (Icc a b)) n := by
  obtain ⟨s,w,hs,hw⟩ := hz
  exact (rolle_aux hf s w (fun x h => (hw x h).2)
    (fun x h => (hw x h).1)).mono le_rfl (by omega)

end ZerosFrom
end AbelChebyshev
end
