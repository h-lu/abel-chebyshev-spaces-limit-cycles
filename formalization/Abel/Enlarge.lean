module

public import Abel.Four
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Extending the four polynomial generators in Corollary 3.3

Keep the first four polynomials unchanged. For each j > 0 append any
polynomial with third derivative X^j f'''. The common factor f''' is
nowhere zero by the closed ET hypothesis. This gives an exact extension
in every finite dimension without a smallness hypothesis on f.
-/

@[expose] public noncomputable section
open Set Polynomial
open scoped ContDiff
namespace AbelChebyshev

theorem evalTime_smooth (p : Polynomial ℝ) : ContDiff ℝ ∞ (evalTime p) :=
  p.contDiff_aeval (𝕜 := ℝ) ∞

theorem polynomial_primitive (p : Polynomial ℝ) : ∃ q, derivative q = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,rfl⟩ := hp
    obtain ⟨v,rfl⟩ := hq
    exact ⟨u+v,map_add _ _ _⟩
  | monomial n a =>
    exact ⟨monomial (n+1) (a / (n+1)), by
      rw [derivative_monomial_succ, div_mul_cancel₀ _ (by positivity)]⟩

def third (p : Polynomial ℝ) := derivative (derivative (derivative p))

theorem polynomial_primitive_three (p : Polynomial ℝ) : ∃ q, third q = p := by
  obtain ⟨u,rfl⟩ := polynomial_primitive p
  obtain ⟨v,rfl⟩ := polynomial_primitive u
  obtain ⟨w,rfl⟩ := polynomial_primitive v
  exact ⟨w,rfl⟩

variable {T : ℝ} (ht : 0 < T)

include ht in
theorem polynomial_derivWithin (p : Polynomial ℝ) :
    EqOn (derivWithin (evalTime p) (Icc 0 T)) (evalTime (derivative p)) (Icc 0 T) :=
  fun t h => (p.hasDerivAt t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht t h)

include ht in
theorem polynomial_third (p : Polynomial ℝ) (x : ℝ) (hx : x ∈ Icc 0 T) :
    iteratedDerivWithin 3 (evalTime p) (Icc 0 T) x = evalTime (third p) x := by
  rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr (polynomial_derivWithin ht _) hx,
    iteratedDerivWithin_succ',iteratedDerivWithin_congr (polynomial_derivWithin ht _) hx,
    iteratedDerivWithin_succ',iteratedDerivWithin_zero,polynomial_derivWithin ht _ hx]
  rfl

include ht in
theorem polynomial_extension (f : Polynomial ℝ)
    (hf : ET T (Icc 0 T) (four (evalTime f))) (n : ℕ) (hn : 0 < n) :
    ∃ P : Fin (n+3) → Polynomial ℝ, P 0 = 1 ∧
      ECT T (Icc 0 T) (fun i => evalTime (P i)) ∧
      spanOn (Icc 0 T) (four (evalTime f)) ≤
        spanOn (Icc 0 T) (fun i => evalTime (P i)) := by
  choose Q hQ using fun i : ℕ => polynomial_primitive_three (X^(i+1) * third f)
  let R := prepend f Q
  let S := prepend 1 (prepend X (prepend (X^2) R))
  let P := fun i : Fin (n+3) => S i.val
  have hR (i : ℕ) : third (R i) = X^i * third f := by
    cases i with
    | zero => simp [R,prepend]
    | succ i => exact hQ i
  have hne (t : ℝ) (ht' : t ∈ Icc 0 T) : evalTime (third f) t ≠ 0 := by
    rw [← polynomial_third ht f t ht']
    exact third_ne_of_et ht (evalTime_smooth _).contDiffOn hf t ht'
  have e : (fun i => evalTime (P i)) =
      fun i : Fin (n+3) => augment (fun j => evalTime (R j)) i.val := by
    funext i t
    change evalTime (S i.val) t = _
    generalize i.val = k
    match k with
    | 0 | 1 | 2 => simp [evalTime,S,prepend,augment]
    | _+3 => rfl
  refine ⟨P,rfl,?_,?_⟩
  · rw [e]
    apply ect_augment ht (evalTime_smooth _).contDiffOn hne
      (fun i _ => (evalTime_smooth (R i)).contDiffOn)
    intro i _ t h
    rw [polynomial_third ht _ _ h,hR]
    simp [evalTime]
  · rw [e]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have he : four (evalTime f) i = augment (fun j => evalTime (R j)) i.val := by
      fin_cases i <;> rfl
    dsimp only
    rw [he]
    exact Submodule.subset_span ⟨⟨i.val,by omega⟩,rfl⟩

include ht in
theorem FourSpace.enlarge {f : Polynomial ℝ} {A B : ℝ → ℝ}
    (h : FourSpace T (evalTime f) A B) (d : ℕ) (hd : 4 ≤ d) :
    PolynomialSpace T d A B := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+3 := ⟨d-3,by omega⟩
  obtain ⟨P,hp,he,hs⟩ := polynomial_extension ht f h.2.2.2.1.1 n (by omega)
  exact ⟨P,⟨0,rfl,hp⟩,he,(finrank_span_eq_card he.1.2.2.1).trans (Fintype.card_fin _),
    hs h.2.2.2.2.1,hs h.2.2.2.2.2⟩

/-- A distinct positive list of any desired length, to specialize the finite construction. -/
theorem simple_list (k : ℕ) :
    Prescription (fun i : Fin k => (i.val : ℝ) + 1) 2 (fun _ => 1) := by
  refine ⟨fun i j he => ?_, fun i => by positivity,le_rfl,fun _ => le_rfl⟩
  exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel he))

end AbelChebyshev
end
