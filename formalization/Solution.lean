module

public import Abel.Finite.Realization
public import Abel.Bounded.Cycles
public import Abel.Raise.Growth
public import Abel.Limit.Realization

/-! # Independent proofs of the Abel equation theorems -/

open Set Filter
open scoped Topology ContDiff

set_option autoImplicit false

noncomputable section
namespace AbelChebyshev
@[expose] public section

/-- Theorem A (p. 2). The degree bound always holds. All optional features are simultaneous. -/
theorem theoremA :
    ∀ (T : ℝ), 0 < T → ∀ (k : ℕ) (r : Fin k → ℝ) (m₀ : ℕ) (m : Fin k → ℕ),
    Prescription r m₀ m →
    let N := m₀ - 2 + ∑ i, m i
    ∃ (f : Polynomial ℝ) (A B : ℝ → ℝ),
      f.natDegree ≤ max 3 (2 * N - 2) ∧ FourSpace T (evalTime f) A B ∧
      Realizes T A B r m₀ m ∧
      (1 ≤ N → Geometry T A B ∧ AffineOnTime T B ∧ SignChanges T A B) := by
  intro T ht k r m₀ m hp N
  by_cases hz : N = 0
  · exact finite_zero ht r m₀ m hp hz
  let n := N - 1
  have hs : N = n+1 := by omega
  obtain ⟨C,hC⟩ := Finite.Scale.choose_scale ht (Finset.univ.image r)
  let x : Option (Fin k) → ℝ := fun i => i.elim 0 r
  let w : Option (Fin k) → ℕ := fun i => i.elim (m₀-2) m
  have hi : Function.Injective x := by
    intro i j he
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact ((hp.2.1 j) (Eq.symm he)).elim
    | some i =>
      cases j with
      | none => exact ((hp.2.1 i) he).elim
      | some j => exact congrArg some (hp.1 he)
  have hg : ∀ i, x i ∈ C.good := by
    rintro (_ | i)
    · exact C.zero_good
    · exact hC (r i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hw : ∑ i, w i = n+1 := by rw [Fintype.sum_option]; exact hs
  let G : Finite.Grid C n (Option (Fin k)) := ⟨x,w,hi,hg,hw⟩
  obtain ⟨f,A,B,hd,hfour,hgeo,haff,hsg,hret,hex,hzero,hcycle⟩ := G.realize
  have hcycles (i : Fin k) : Cycle T A B (r i) (m i) :=
    hcycle (some i) (hp.2.1 i) (hp.2.2.2 i)
  refine ⟨f,A,B,?_,hfour,⟨hret,?_,?_,hcycles⟩,fun _ => ⟨hgeo,haff,hsg⟩⟩
  · rw [show 2*N-2 = 2*n by omega]
    exact hd
  · ext s
    constructor
    · intro hc
      by_cases hn : s = 0
      · exact .inl hn
      obtain ⟨i,hi⟩ := hex s hc hn
      cases i with
      | none => exact .inl hi.symm
      | some i => exact .inr ⟨i,hi⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ReturnFacts.originClosed _ _ _
      · exact (hcycles i).2.1.1
  · have h : AtOrder T A B 0 (m₀ - 2 + 2) := hzero none rfl
    rwa [Nat.sub_add_cancel hp.2.2.1] at h

/-- Theorem B (p. 3). One equation for both sides and every index. Other cycles may intervene. -/
theorem theoremB :
    ∀ (T : ℝ), 0 < T → ∀ (M : ℕ), 2 ≤ M →
    ∀ (k : Sign → ℕ → ℕ) (s : Sign → ℕ → Sign), (∀ θ n, 1 ≤ k θ n) →
    ∃ (f A B : ℝ → ℝ) (a b : ℝ),
      FourSpace T f A B ∧ ReturnFacts T A B ∧
      a < 0 ∧ 0 < b ∧ domain T A B = Ioo a b ∧ AtOrder T A B 0 M ∧
      ∀ θ : Sign, ∃ r : ℕ → ℝ,
        StrictMono (fun n => θ.val * r n) ∧
        Tendsto r atTop (𝓝 (if θ.val = 1 then b else a)) ∧
        ∀ n, 0 < θ.val * r n ∧ Cycle T A B (r n) (k θ n) ∧
          leadingSign T A B (r n) (k θ n) = (s θ n).val := by
  intro T ht M hM k s hk
  let label : Bool → Sign := fun i => ⟨Infinite.sign i,by cases i <;> simp [Infinite.sign]⟩
  have labels (θ : Sign) : ∃ i, label i = θ := by
    rcases θ.property with h|h
    · exact ⟨false,Subtype.ext h.symm⟩
    · exact ⟨true,Subtype.ext h.symm⟩
  let l := fun i => k (label i)
  let u := fun i n => (s (label i) n).val * (-Infinite.sign i)^(l i n)
  obtain ⟨P,ho,h⟩ := Bounded.realize (M-2) l u
  rw [Nat.sub_add_cancel hM] at ho
  refine ⟨P.cubic T,P.cubic T,P.affine T,P.edge false,P.edge true,
    P.space ht,P.facts ht,P.edges.1,P.edges.2,P.domain_eq ht,
    P.at_zero ht (by omega) ho,fun θ => ?_⟩
  obtain ⟨i,rfl⟩ := labels θ
  obtain ⟨z,hm,hz,hh⟩ := h i
  refine ⟨fun n => P.node i (z n),fun n j hnj =>
    P.node_decreases i (hh j).1 (hm hnj),?_,fun n =>
    ⟨P.node_sign i (hh n).1,P.cycle ht (hh n).1 (hk _ n) (s:=s (label i) n) (hh n).2⟩⟩
  have hlim := (P.node_limit i).comp hz
  cases i <;> simpa [label,Infinite.sign,Function.comp_def,show (-1:ℝ) ≠ 1 by norm_num] using hlim

section

-- Keep the real normed-space instance used by the frozen declaration.
attribute [local instance 2000] NormedField.toNormedSpace

/-- Theorem C (p. 3). The analytic time interval excludes T. The closed list is exhaustive.
The exponent includes the order at the current index. -/
theorem theoremC :
    ∀ (T : ℝ), 0 < T → ∀ (k : ℕ → ℕ) (L : ℕ → ℝ), (∀ n, 1 ≤ k n) → (∀ n, 0 < L n) →
    ∃ (f A B : ℝ → ℝ) (r : ℕ → ℝ),
      FourSpace T f A B ∧
      AnalyticOn ℝ f (Ico 0 T) ∧ AnalyticOn ℝ A (Ico 0 T) ∧ AnalyticOn ℝ B (Ico 0 T) ∧
      Geometry T A B ∧ AffineOnTime T A ∧ ReturnFacts T A B ∧ domain T A B = univ ∧
      AtOrder T A B 0 2 ∧ closed T A B = insert 0 (range r) ∧
      StrictMono r ∧ Tendsto r atTop atTop ∧
      ∀ n, L n < r n ∧ Cycle T A B (r n) (k n) ∧
        leadingSign T A B (r n) (k n) = (-1 : ℝ) ^ (∑ j ∈ Finset.range (n + 1), k j) := by
  exact Global.Growth.realize Raise.growth

end

/-- Corollary 3.3 (pp. 7–8). Both full finite realization and the absence of a dimension-only
bound. The polynomial space may depend on the data or on the proposed bound K. -/
theorem corollary33 :
    ∀ (T : ℝ), 0 < T → ∀ (d : ℕ), 4 ≤ d →
    (∀ (k : ℕ) (r : Fin k → ℝ) (m₀ : ℕ) (m : Fin k → ℕ),
      Prescription r m₀ m → ∃ A B, PolynomialSpace T d A B ∧ Realizes T A B r m₀ m) ∧
    (∀ K : ℕ, ∃ (A B : ℝ → ℝ) (r : Fin (K + 1) → ℝ),
      PolynomialSpace T d A B ∧ ReturnFacts T A B ∧
      Function.Injective r ∧ ∀ i, Cycle T A B (r i) 1) := by
  intro T ht d hd
  have realize (k : ℕ) (r : Fin k → ℝ) (m₀ : ℕ) (m : Fin k → ℕ)
      (hp : Prescription r m₀ m) :
      ∃ A B, PolynomialSpace T d A B ∧ Realizes T A B r m₀ m := by
    obtain ⟨f,A,B,_,hspace,hreal,_⟩ := theoremA T ht k r m₀ m hp
    exact ⟨A,B,hspace.enlarge ht d hd,hreal⟩
  refine ⟨realize,fun K => ?_⟩
  have hp := simple_list (K+1)
  obtain ⟨A,B,hspace,hreal⟩ := realize _ _ _ _ hp
  exact ⟨A,B,_,hspace,hreal.1,hp.1,hreal.2.2.2⟩

end
end AbelChebyshev
end
