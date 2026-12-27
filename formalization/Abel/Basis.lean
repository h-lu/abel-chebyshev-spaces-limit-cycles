module

public import Abel.Rolle
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A derivative criterion for extended complete Chebyshev families

The finite weighted tests are run on arbitrary representatives on the interval.
The criterion implies linear independence there as well as the zero bounds.
-/

@[expose] public noncomputable section
open Set
open scoped ContDiff
namespace AbelChebyshev

/-- The restricted sum test from the independent audit, re-elaborated here. -/
theorem spanOn_iff {I : Set ℝ} {d : ℕ} {g : ℝ → ℝ} {F : Fin d → ℝ → ℝ} :
    I.domRestrict g ∈ spanOn I F ↔
      ∃ c : Fin d → ℝ, ∀ t ∈ I, g t = ∑ i, c i * F i t := by
  rw [spanOn, Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  constructor
  · intro h t ht
    have e := congrFun h (⟨t,ht⟩ : I)
    simpa [Finset.sum_apply, smul_eq_mul, domRestrict] using e.symm
  · intro h
    funext t
    simpa [Finset.sum_apply, smul_eq_mul, domRestrict] using (h t t.property).symm

def combination (F : ℕ → ℝ → ℝ) {n : ℕ} (c : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, c i * F i.val t

/-- Zero interpolation at all prefix lengths, including repeated sites. -/
def Unisolvent (T : ℝ) (F : ℕ → ℝ → ℝ) (d : ℕ) : Prop :=
  ∀ n ≤ d, ∀ c : Fin n → ℝ, ManyZeros 0 T (combination F c) n → ∀ i, c i = 0

namespace Unisolvent
variable {T : ℝ} {F G : ℕ → ℝ → ℝ} {d n : ℕ}

theorem mono (h : Unisolvent T F d) (hn : n ≤ d) : Unisolvent T F n :=
  fun _ hi => h _ (hi.trans hn)

theorem et (h : Unisolvent T F d) (ht : 0 < T) (hd : 0 < d)
    (reg : ∀ i < d, ContDiffOn ℝ ∞ (F i) (Icc 0 T)) :
    ET T (Icc 0 T) (fun i : Fin d => F i.val) := by
  refine ⟨hd,fun i => ⟨(reg _ i.isLt).continuousOn, (reg _ i.isLt).of_le (by simp)⟩,?_,?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    apply h _ le_rfl c
    have he : EqOn (fun _ => (0:ℝ)) (combination F c) (Icc 0 T) := by
      intro t ht'
      simpa [combination, Finset.sum_apply, domRestrict] using
        (congrFun hc (⟨t, ht'⟩ : Icc 0 T)).symm
    apply ZerosFrom.congr _ he
    refine ⟨{0},fun _ => d,by simp,?_⟩
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨le_rfl,⟨le_rfl,ht.le⟩,hd,fun j _ => by simp⟩
  · intro g hg hn s hs w hw
    obtain ⟨c,hc⟩ := spanOn_iff.mp hg
    by_contra! hbig
    have hz : ManyZeros 0 T g d := by
      refine ⟨s,w,by omega,fun t ht' => ⟨(hs ht').1,hs ht',(hw t ht').1,(hw t ht').2.2⟩⟩
    have he : EqOn g (combination F c) (Icc 0 T) := fun t ht' => hc t ht'
    have hc0 := h _ le_rfl c (hz.congr he)
    apply hn
    funext t
    change g t = 0
    simp [hc _ t.property,hc0]

theorem ect (h : Unisolvent T F d) (ht : 0 < T) (hd : 0 < d)
    (reg : ∀ i < d, ContDiffOn ℝ ∞ (F i) (Icc 0 T))
    (pos : ∀ t ∈ Icc 0 T, 0 < F 0 t) :
    ECT T (Icc 0 T) (fun i : Fin d => F i.val) := by
  refine ⟨h.et ht hd reg, ⟨⟨0,hd⟩,rfl,pos⟩, fun j => ?_⟩
  exact (h.mono j.isLt).et ht (Nat.succ_pos _) (fun i hi => reg i (hi.trans_le j.isLt))

/-- A nonzero constant followed by primitives of a family. The individual
primitives may have different nonzero normalizations. -/
theorem raise (h : Unisolvent T G d) (ht : 0 < T)
    (c₀ : ℝ) (hne : c₀ ≠ 0) (h0 : ∀ t ∈ Icc 0 T, F 0 t = c₀)
    (w : ℕ → ℝ) (hw : ∀ i < d, w i ≠ 0)
    (hf : ∀ i < d, ∀ t ∈ Icc 0 T,
      HasDerivWithinAt (F (i+1)) (w i * G i t) (Icc 0 T) t) :
    Unisolvent T F (d+1) := by
  intro n hn c hz
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    let e : Fin n → ℝ := fun i => c i.succ * w i.val
    have hd (t : ℝ) (ht' : t ∈ Icc 0 T) : HasDerivWithinAt (combination F c)
        (combination G e t) (Icc 0 T) t := by
      have ge (i : Fin n) : i.val < d := lt_of_lt_of_le i.isLt (Nat.le_of_succ_le_succ hn)
      have hs := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun (i : Fin n) _ =>
        (hf _ (ge i) t ht').const_mul (c i.succ))
      have hconst : HasDerivWithinAt (F 0) 0 (Icc 0 T) t :=
        (hasDerivWithinAt_const t (Icc 0 T) c₀).congr h0 (h0 t ht')
      have ha := ((hconst.const_mul (c 0)).fun_add hs)
      simp only [mul_zero, zero_add, ← mul_assoc] at ha
      have he : combination F c = fun u => c 0 * F 0 u +
          ∑ i : Fin n, c i.succ * F (i.val + 1) u :=
        funext fun _ => Fin.sum_univ_succ _
      rw [he]
      exact ha
    have zd := hz.rolle (fun t ht' => (hd t ht').differentiableWithinAt)
    have he : EqOn (derivWithin (combination F c) (Icc 0 T)) (combination G e) (Icc 0 T) :=
      fun t ht' => (hd t ht').derivWithin (uniqueDiffOn_Icc ht t ht')
    have tail (i : Fin n) : c i.succ = 0 := by
      have hu : e i = 0 := h n (Nat.le_of_succ_le_succ hn) e (zd.congr he) i
      exact (mul_eq_zero.mp hu).resolve_right (hw _ (by omega))
    obtain ⟨x,hx,hcx⟩ := hz.root (Nat.succ_pos _)
    rw [combination, Fin.sum_univ_succ] at hcx
    have head : c 0 = 0 := by
      simpa [tail, h0 x hx, hne] using hcx
    exact fun i => Fin.cases head tail i

theorem weighted (h : Unisolvent T F d) (ht : 0 < T) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ ∞ g (Icc 0 T)) (hne : ∀ x ∈ Icc 0 T, g x ≠ 0)
    (hf : ∀ i < d, ContDiffOn ℝ ∞ (F i) (Icc 0 T))
    (he : ∀ i < d, ∀ x ∈ Icc 0 T, G i x = F i x * g x) : Unisolvent T G d := by
  intro n hn c hz
  have he' : EqOn (combination G c) (combination F c * g) (Icc 0 T) := by
    intro x hx
    rw [Pi.mul_apply, combination, combination, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [he _ (i.isLt.trans_le hn) x hx, mul_assoc]
  have hc : ContDiffOn ℝ ∞ (combination F c) (Icc 0 T) :=
    ContDiffOn.sum (fun i _ => contDiffOn_const.mul (hf _ (i.isLt.trans_le hn)))
  exact h _ hn c ((hz.congr he').cancel (uniqueDiffOn_Icc ht) hc hg hne)

theorem powers (ht : 0 < T) (d : ℕ) : Unisolvent T (fun i t => t ^ i) d := by
  induction d with
  | zero =>
    intro n hn c _ i
    have := i.isLt; omega
  | succ d ih =>
    apply ih.raise ht 1 one_ne_zero (by simp) (fun i => (i:ℝ)+1) (by intros; positivity)
    intro i _ t _
    simpa using! ((hasDerivAt_id' t).pow (i+1)).hasDerivWithinAt (s := Icc 0 T)

end Unisolvent
end AbelChebyshev
end
