module

public import Abel.Basis

/-!
# Third derivative test and its converse

The leading quadratic subspace is fixed. After three applications of Rolle
the test is reduced to monomials times a common nowhere zero function.
-/

@[expose] public noncomputable section
open Set
open scoped ContDiff
namespace AbelChebyshev

def prepend {α : Type} (x : α) (F : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => F i

def augment (F : ℕ → ℝ → ℝ) :=
  prepend (fun _ : ℝ => (1:ℝ)) (prepend id (prepend (fun t => t^2) F))

variable {T : ℝ} (ht : 0 < T) {d : ℕ} {F : ℕ → ℝ → ℝ}

include ht in
theorem Unisolvent.augment
    (h : Unisolvent T (fun i => iteratedDerivWithin 3 (F i) (Icc 0 T)) d)
    (hf : ∀ i < d, ContDiffOn ℝ ∞ (F i) (Icc 0 T)) :
    Unisolvent T (AbelChebyshev.augment F) (d+3) := by
  let J := Icc (0:ℝ) T
  let F₁ i := derivWithin (F i) J
  let F₂ i := derivWithin (F₁ i) J
  have ud := uniqueDiffOn_Icc ht
  have reg1 (i) (hi : i < d) : ContDiffOn ℝ ∞ (F₁ i) J :=
    ((contDiffOn_infty_iff_derivWithin ud).mp (hf i hi)).2
  have reg2 (i) (hi : i < d) : ContDiffOn ℝ ∞ (F₂ i) J :=
    ((contDiffOn_infty_iff_derivWithin ud).mp (reg1 i hi)).2
  have h₂ : Unisolvent T (prepend (fun _ => 2) F₂) (d+1) := by
    apply h.raise ht 2 (by norm_num) (by intros; rfl) (fun _ => 1) (by simp)
    intro i hi t ht'
    simp only [one_mul,iteratedDerivWithin_succ,iteratedDerivWithin_zero]
    exact ((reg2 i hi).differentiableOn (by simp) t ht').hasDerivWithinAt
  have h₁ : Unisolvent T (prepend (fun _ => 1) (prepend (fun t => 2*t) F₁)) (d+2) := by
    apply h₂.raise ht 1 one_ne_zero (by intros; rfl) (fun _ => 1) (by simp)
    intro i hi t ht'
    rw [one_mul]
    cases i with
    | zero =>
      simpa using! (((hasDerivAt_id' t).const_mul (2:ℝ)).hasDerivWithinAt (s := J))
    | succ i => exact ((reg1 i (by omega)).differentiableOn (by simp) t ht').hasDerivWithinAt
  apply h₁.raise ht 1 one_ne_zero (by intros; rfl) (fun _ => 1) (by simp)
  intro i hi t ht'
  rw [one_mul]
  match i with
  | 0 => exact (hasDerivAt_id t).hasDerivWithinAt
  | 1 =>
    change HasDerivWithinAt (fun u => u^2) (2*t) _ t
    simpa using! (((hasDerivAt_id' t).fun_pow 2).hasDerivWithinAt (s := J))
  | i+2 => exact ((hf i (by omega)).differentiableOn (by simp) t ht').hasDerivWithinAt

include ht in
theorem ect_augment {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Icc 0 T))
    (hne : ∀ t ∈ Icc 0 T, g t ≠ 0)
    (hf : ∀ i < d, ContDiffOn ℝ ∞ (F i) (Icc 0 T))
    (hder : ∀ i < d, ∀ t ∈ Icc 0 T,
      iteratedDerivWithin 3 (F i) (Icc 0 T) t = t ^ i * g t) :
    ECT T (Icc 0 T) (fun i : Fin (d+3) => augment F i.val) := by
  have hu : Unisolvent T (fun i => iteratedDerivWithin 3 (F i) (Icc 0 T)) d :=
    (Unisolvent.powers ht d).weighted ht g hg hne (by intros; fun_prop) hder
  refine (hu.augment ht hf).ect ht (by omega) ?_ (fun _ _ => one_pos)
  intro i hi
  match i with
  | 0 => exact contDiffOn_const
  | 1 => exact contDiffOn_id
  | 2 => exact contDiffOn_id.pow 2
  | i+3 => exact hf i (by omega)

include ht in
theorem ect_four {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 T))
    (hne : ∀ t ∈ Icc 0 T, iteratedDerivWithin 3 f (Icc 0 T) t ≠ 0) :
    ECT T (Icc 0 T) (four f) := by
  have hreg (n : ℕ) : ContDiffOn ℝ ∞ (iteratedDerivWithin n f (Icc 0 T)) (Icc 0 T) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [iteratedDerivWithin_succ]
      exact ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc ht)).mp ih).2
  have e : four f = fun i : Fin (1+3) => augment (fun _ => f) i.val := by
    funext i; fin_cases i <;> rfl
  rw [e]
  apply ect_augment ht (hreg 3) hne (fun _ _ => hf)
  intro i hi t _
  obtain rfl : i = 0 := by omega
  simp

theorem span_four {I : Set ℝ} {f g : ℝ → ℝ} :
    I.domRestrict g ∈ spanOn I (four f) ↔
    ∃ a b c d : ℝ, ∀ t ∈ I, g t = a + b*t + c*t^2 + d*f t := by
  rw [spanOn_iff]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u 0,u 1,u 2,u 3,fun t ht' => ?_⟩
    rw [hu t ht']
    simp [Fin.sum_univ_succ,four,add_assoc]
  · rintro ⟨a,b,c,d,he⟩
    refine ⟨![a,b,c,d],fun t ht' => ?_⟩
    rw [he t ht']
    simp [Fin.sum_univ_succ,four,add_assoc]


include ht in
/-- The closed-interval multiplicity bound forces the third derivative
to be nonzero even at the two endpoints. Subtract the quadratic jet. -/
theorem third_ne_of_et {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Icc 0 T))
    (het : ET T (Icc 0 T) (four f)) (x : ℝ) (hx : x ∈ Icc 0 T) :
    iteratedDerivWithin 3 f (Icc 0 T) x ≠ 0 := by
  let J := Icc (0:ℝ) T
  let f₁ := derivWithin f J
  let f₂ := derivWithin f₁ J
  let a := -f x + f₁ x * x - f₂ x / 2 * x^2
  let b := -f₁ x + f₂ x * x
  let c := -f₂ x / 2
  let q := fun t => a + b*t + c*t^2 + f t
  let q₁ := fun t => b + 2*c*t + f₁ t
  let q₂ := fun t => 2*c + f₂ t
  have ud := uniqueDiffOn_Icc ht
  have hd₁ := ((contDiffOn_infty_iff_derivWithin ud).mp hf).2
  have hd₂ := ((contDiffOn_infty_iff_derivWithin ud).mp hd₁).2
  have eq₁ : EqOn (derivWithin q J) q₁ J := by
    intro t h
    have dt := (hasDerivAt_id' t).hasDerivWithinAt (s := J)
    have e := ((((hasDerivWithinAt_const t J a).fun_add (dt.const_mul b)).fun_add
      ((dt.fun_pow 2).const_mul c)).fun_add
      ((hf.differentiableOn (by simp) t h).hasDerivWithinAt)).derivWithin (ud t h)
    rw [show derivWithin q J t = _ from e]
    unfold q₁ f₁ J
    norm_num
    ring
  have eq₂ : EqOn (derivWithin q₁ J) q₂ J := by
    intro t h
    have dt := (hasDerivAt_id' t).hasDerivWithinAt (s := J)
    have e := (((hasDerivWithinAt_const t J b).fun_add (dt.const_mul (2*c))).fun_add
      ((hd₁.differentiableOn (by simp) t h).hasDerivWithinAt)).derivWithin (ud t h)
    rw [show derivWithin q₁ J t = _ from e]
    simp [q₂, f₂, f₁, J]
  have eq₃ : derivWithin q₂ J x = derivWithin f₂ J x := by
    have e := ((hasDerivWithinAt_const x J (2*c)).fun_add
      ((hd₂.differentiableOn (by simp) x hx).hasDerivWithinAt)).derivWithin (ud x hx)
    exact e.trans (zero_add _)
  have mem : J.domRestrict q ∈ spanOn J (four f) :=
    span_four.mpr ⟨a,b,c,1,fun t _ => by simp [q]⟩
  have nz : J.domRestrict q ≠ 0 := by
    intro e
    have hu : ∑ i : Fin 4, (![a,b,c,(1:ℝ)] i) • J.domRestrict (four f i) = 0 := by
      rw [← e]
      funext t
      simp [Finset.sum_apply,domRestrict,Fin.sum_univ_succ,four,q,add_assoc]
    exact one_ne_zero (Fintype.linearIndependent_iff.mp het.2.2.1 _ hu 3)
  intro h0
  have hj : Vanishes J q x 4 := by
    intro j hj
    interval_cases j
    · rw [iteratedDerivWithin_zero]
      unfold q a b c
      ring
    · rw [iteratedDerivWithin_succ', iteratedDerivWithin_zero, eq₁ hx]
      unfold q₁ b c
      ring
    · rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr eq₁ hx,
        iteratedDerivWithin_succ',iteratedDerivWithin_zero,eq₂ hx]
      unfold q₂ c
      ring
    · rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr eq₁ hx,
        iteratedDerivWithin_succ',iteratedDerivWithin_congr eq₂ hx,
        iteratedDerivWithin_succ',iteratedDerivWithin_zero,eq₃]
      simpa only [iteratedDerivWithin_succ,iteratedDerivWithin_zero] using h0
  have bound := het.2.2.2 q mem nz {x} (by simpa using hx) (fun _ => 4)
    (by simpa only [Finset.mem_singleton,forall_eq] using!
      (show 1 ≤ 4 ∧ 4 ≤ 4 - 1 + 1 ∧ Vanishes J q x 4 from ⟨by decide,by decide,hj⟩))
  simp at bound

end AbelChebyshev
end
