module

public import Abel.Infinite.Stage

/-!
# One smooth profile with both infinite lists of contacts
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc Smooth
attribute [local instance] Station.add Station.mod Station.complete

variable {ε : ℝ} {T : Branches} {F : ℝ → ℝ}
  {p : Station T 3} {l : Bool → ℕ → ℕ} {s : Bool → ℕ → ℝ}

theorem Station.sequence (p : Station T 3) (ha : Aim F T) (l : Bool → ℕ → ℕ)
    (s : Bool → ℕ → ℝ) (hε : 0 < ε) :
    ∃ x : (n : ℕ) → Station T (n+3), x 0 = p ∧
      ∀ n, Advances F (fun i => l i n) (fun i => s i n) (budget ε n) (x n) (x (n+1)) := by
  have h := fun n (q : Station T (n+3)) =>
    q.advance ha (fun i => l i n) (fun i => s i n) (budget_pos hε n)
  let x := Nat.rec (motive:=fun n => Station T (n+3)) p
    (fun n q => (h n q).choose)
  exact ⟨x,rfl,fun n => (h n (x n)).choose_spec⟩

theorem tends_to_end {v : ℕ → ℝ} (hp : ∀ n, 0 < v n) (hh : ∀ n, v (n+1) < v n / 2) :
    StrictAnti v ∧ Tendsto v atTop (𝓝[>] 0) := by
  refine ⟨strictAnti_nat_of_succ_lt (fun n => (hh n).trans (half_lt_self (hp n))),?_⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul (v 0)
  rw [mul_zero] at ht
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds ht (fun n => (hp n).le) ?_,Eventually.of_forall hp⟩
  intro n
  change v n ≤ v 0 * (1/2:ℝ)^n
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; linarith [hh n]

def ListAt (F : ℝ → ℝ) (l : Bool → ℕ → ℕ) (s : Bool → ℕ → ℝ) (g : Profile) :=
  ∀ i, ∃ z : ℕ → ℝ, StrictAnti z ∧ Tendsto z atTop (𝓝[>] 0) ∧
    ∀ n, 0 < z n ∧ Hit F i (l i n) (s i n) (z n) (slice g)

theorem Station.prescribe (p : Station T 3) (ha : Aim F T) (l : Bool → ℕ → ℕ)
    (s : Bool → ℕ → ℝ) (hε : 0 < ε) (hε' : ε < a) (hn : Near 3 (ε/2) p.g 0) :
    ∃ g, Compact g ∧ Near 3 ε g 0 ∧ Good g ∧ p.holds (slice g) ∧ ListAt F l s g := by
  obtain ⟨x,rfl,hx⟩ := p.sequence ha l s (half_pos hε)
  obtain ⟨g,hg,h₀,ht⟩ := compact_limit (p:=fun n => (x n).g) (k:=3) (half_pos hε)
    (fun n => (x n).free.data.2) (fun n => (hx n).1)
  have hsmall := h₀.triangle hn
  have hgood := near_good hg hsmall hε'
  have hs : ∀ n, (x n).holds (slice g) := by
    intro n
    apply (x n).limit hgood ht
    filter_upwards [eventually_ge_atTop n] with m hm
    exact Nat.decreasingInduction (motive:=fun j _ => (x j).holds (slice (x m).g))
      (fun j _ h => ((hx j).2.2 _ h).1) rfl hm
  refine ⟨g,hg,hsmall,hgood,hs 0,fun i => ?_⟩
  have he := tends_to_end (v:=fun n => (x (n+1)).site i) (fun n => (x _).pos _)
    (fun n => (hx (n+1)).2.1 i)
  exact ⟨_,he.1,he.2,fun n => ⟨(x _).pos _,((hx n).2.2 _ (hs _)).2 i⟩⟩

end AbelChebyshev.Infinite
end
