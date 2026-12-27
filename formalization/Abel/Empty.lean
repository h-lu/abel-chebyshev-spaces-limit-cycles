module

public import Abel.Enlarge
public import Abel.Reduced

/-!
# The case N = 0 in Theorem A

The equation x' = x² has constant nonzero reduced displacement. It fits in
the cubic space and requires no hypothesis about the length of the period.
-/

@[expose] public noncomputable section
open Set Polynomial
open scoped ContDiff
namespace AbelChebyshev
variable {T : ℝ} (ht : 0 < T)

include ht in
theorem four_constant : FourSpace T (evalTime (X^3)) (fun _ => 0) (fun _ => 1) := by
  have hf := (evalTime_smooth (X^3)).contDiffOn (s := Icc 0 T)
  refine ⟨hf,contDiffOn_const,contDiffOn_const,ect_four ht hf ?_,
    span_four.mpr ⟨0,0,0,0,by simp⟩,span_four.mpr ⟨1,0,0,0,by simp⟩⟩
  intro t h
  rw [polynomial_third ht _ _ h]
  norm_num [evalTime,third,derivative_pow,derivative_mul]

include ht in
theorem realizes_empty (r : Fin 0 → ℝ) (m : Fin 0 → ℕ) :
    Realizes T (fun _ => 0) (fun _ => 1) r 2 m := by
  let hA : ContinuousOn (fun _ => (0:ℝ)) (Icc 0 T) := continuousOn_const
  let hB : ContinuousOn (fun _ => (1:ℝ)) (Icc 0 T) := continuousOn_const
  have he : Arc.ofOn hA = 0 := rfl
  have hb : Arc.ofOn hB = Arc.scalar T 1 := by ext; simp
  have ht' : Arc.total ht (Arc.ofOn hB) ≠ 0 := by
    rw [hb, Arc.total_scalar, mul_one]
    exact ht.ne'
  refine ⟨returnFacts ht hA hB,?_,atOrder_two ht hA hB ht',fun i => Fin.elim0 i⟩
  ext s
  have hr : range r = ∅ := by simp
  rw [hr,insert_empty_eq,mem_singleton_iff]
  constructor
  · intro hs
    by_contra hn
    have hz := ((closed_iff_reduced ht hA hB hn).mp hs).2
    rw [Arc.reduced,he,zero_mul,add_zero] at hz
    exact ht' hz
  · rintro rfl
    exact ReturnFacts.originClosed _ _ _

include ht in
theorem finite_zero {k : ℕ} (r : Fin k → ℝ) (m₀ : ℕ) (m : Fin k → ℕ)
    (hp : Prescription r m₀ m) (hz : m₀ - 2 + ∑ i, m i = 0) :
    let N := m₀ - 2 + ∑ i, m i
    ∃ (f : Polynomial ℝ) (A B : ℝ → ℝ),
      f.natDegree ≤ max 3 (2 * N - 2) ∧ FourSpace T (evalTime f) A B ∧
      Realizes T A B r m₀ m ∧
      (1 ≤ N → Geometry T A B ∧ AffineOnTime T B ∧ SignChanges T A B) := by
  obtain ⟨_,_,hm,hm'⟩ := hp
  have hk : k = 0 := by
    by_contra! hk
    let i : Fin k := ⟨0,Nat.pos_of_ne_zero hk⟩
    have h := Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := hm' i
    omega
  subst k
  obtain rfl : m₀ = 2 := by omega
  exact ⟨X^3,_,_,by simp, four_constant ht,realizes_empty ht r m,fun h => by omega⟩

end AbelChebyshev
end
