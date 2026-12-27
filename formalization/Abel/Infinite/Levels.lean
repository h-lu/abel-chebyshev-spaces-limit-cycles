module

public import Abel.Infinite.Raise
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Increasing finite sets of escape conditions

The weights on opposite branches have irrational ratio. After orders
zero and one each weight occurs only once, so the one-row construction
suffices for arbitrary finite extensions.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc Smooth

theorem cost_mono (i : Bool) : StrictMono (fun n => cost (i,n)) :=
  fun m n h => mul_lt_mul_of_pos_left (sub_lt_sub_right (by exact_mod_cast h) _) (exponent_pos i)

theorem cross_ne (m n : ℕ) (h : 0 < cost (false,m)) :
    cost (false,m) ≠ cost (true,n) := by
  have e : exponent false = a * exponent true := by
    simp [exponent,q,α,β]
    have := a_pos
    field_simp
    ring
  dsimp [cost,weight] at *
  have hm := pos_of_mul_pos_right h (exponent_pos false).le
  rw [e,mul_assoc,mul_left_comm]
  intro he
  apply irrational_sqrt_two.ne_rational ((n:ℤ)-1) ((m:ℤ)-1)
  push_cast
  exact (eq_div_iff hm.ne').mpr (mul_left_cancel₀ (exponent_pos true).ne' he)

theorem cost_injective {j j' : Row} (hp : 0 < cost j) (he : cost j = cost j') :
    j = j' := by
  rcases j with ⟨_|_,m⟩ <;> rcases j' with ⟨_|_,n⟩
  · rw [(cost_mono false).injective he]
  · exact (cross_ne m n hp he).elim
  · exact (cross_ne n m (he ▸ hp) he.symm).elim
  · rw [(cost_mono true).injective he]

def cut (k : ℕ) : Finset Row :=
  (Finset.univ ×ˢ Finset.range (k+2)).filter (fun j => cost j ≤ k)

theorem cost_gt (k : ℕ) (i : Bool) : (k:ℝ) < cost (i,k+2) := by
  dsimp [cost,weight]
  push_cast
  nlinarith [exponent_gt i, Nat.cast_nonneg (α:=ℝ) k]

theorem mem_cut {k : ℕ} {j : Row} : j ∈ cut k ↔ cost j ≤ (k:ℝ) := by
  rcases j with ⟨i,n⟩
  simp only [cut, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range,and_iff_right_iff_imp]
  intro h
  exact (cost_mono i).lt_iff_lt.mp (h.trans_lt (cost_gt k i))

theorem cut_mono : Monotone cut :=
  fun _ _ h _ hj => mem_cut.mpr ((mem_cut.mp hj).trans (by exact_mod_cast h))

/-- First order beyond the cutoff on one branch. -/
theorem first_missing (k : ℕ) (i : Bool) :
    ∃ m : ℕ, ∀ n : ℕ, (i,n) ∈ cut k ↔ n < m := by
  have h : ∃ m : ℕ, (k:ℝ) < cost (i,m) := ⟨_,cost_gt k i⟩
  refine ⟨Nat.find h,fun n => mem_cut.trans ⟨fun hn => ?_,fun hn => ?_⟩⟩
  · exact (cost_mono i).lt_iff_lt.mp (hn.trans_lt (Nat.find_spec h))
  · exact not_lt.mp (Nat.find_min h hn)

abbrev Branches := Bool → ℝ → ℝ

def requested (T : Branches) (j : Row) := iteratedDeriv j.2 (T j.1) 0

def Matches (S : Finset Row) (d : ℝ) (g : Profile) (T : Branches) :=
  ∀ j ∈ S, reading d j (slice g) = requested T j

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {O : Arc 1 → Y} {S R : Finset Row} {d ε : ℝ} {g : Profile} {k : ℕ} {T : Branches}

theorem Free.enlarge (hf : Free O (cut k) d g) (ho : Regular O)
    (hm : Matches (cut k) d g T) (hr : cut k ⊆ R) (hε : 0 < ε) :
    ∃ d' g', Free O R d' g' ∧ Matches R d' g' T ∧
      Near k ε g' g ∧ O (slice g') = O (slice g) := by
  induction R using Finset.strongInductionOn generalizing ε with
  | _ R ih =>
    by_cases h : R ⊆ cut k
    · rw [Finset.Subset.antisymm h hr]
      exact ⟨d,g,hf,hm,Near.refl _ _ hε,rfl⟩
    obtain ⟨l,hl,hn⟩ := Finset.not_subset.mp h
    obtain ⟨j,hj,hmax⟩ := R.exists_max_image cost ⟨l,hl⟩
    have hc : (k:ℝ) < cost j := (lt_of_not_ge (mt mem_cut.mpr hn)).trans_le (hmax l hl)
    have hp := (Nat.cast_nonneg k).trans_lt hc
    have hs := Finset.subset_erase.mpr ⟨hr,mt mem_cut.mp hc.not_ge⟩
    obtain ⟨e,f,hf',hm',hn',he⟩ := ih _ (Finset.erase_ssubset hj) hs (half_pos hε)
    have hlt : ∀ u ∈ R.erase j, cost u < cost j := by
      intro u hu
      obtain ⟨hne,hu'⟩ := Finset.mem_erase.mp hu
      exact (hmax u hu').lt_of_ne (fun h => hne (cost_injective hp h.symm).symm)
    obtain ⟨e',f',h',hn'',he',hj'⟩ :=
      hf'.raise ho hp hlt (requested T j) (by linarith : (k:ℝ) < cost j + 1) (half_pos hε)
    rw [Finset.insert_erase hj] at h'
    refine ⟨e',f',h',?_,hn''.triangle hn',(congrArg Prod.fst he').trans he⟩
    intro u hu
    by_cases h : u = j
    · exact h.symm ▸ hj'
    have heq := Finset.mem_erase.mpr ⟨h,hu⟩
    exact (congrFun (congrArg Prod.snd he') ⟨u,heq⟩).trans (hm' u heq)

end AbelChebyshev.Infinite
end
