module

public import Abel.Limit.Analytic
public import Abel.Limit.Shape
public import Abel.Global.Seed
public import Abel.Unfold.Insert

/-!
# The sequence of finite stages

The only input to the induction besides the initial family and the
insertion theorem is a one-order extension with no additional zero.
A new reciprocal node may be chosen below an arbitrary positive bound.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Inward Intercept

def Growth := ∀ {K : Set ℂ} {S : Sites} {m : ℕ}, Region K → 5 ≤ m →
  ∀ (P : Stage K S m) (l : ℕ), l+2 ≤ m → ∀ ε : ℝ, 0 < ε →
    ∃ Q : Stage K S (m+1), Close K l ε Q.base P.base

variable {K : Set ℂ} {S : Sites} {m n k l : ℕ} {ε L : ℝ}

theorem Growth.many (h : Growth) (hK : Region K) (hm : 5 ≤ m) (P : Stage K S m)
    (hl : l+2 ≤ m) (he : 0 < ε) (j : ℕ) :
    ∃ Q : Stage K S (m+j), Close K l ε Q.base P.base := by
  induction j generalizing ε with
  | zero => exact ⟨P,Close.refl _ _ he _⟩
  | succ j ih =>
    obtain ⟨Q,hQ⟩ := ih (half_pos he)
    obtain ⟨R,hR⟩ := h hK (by omega) Q l (by omega) _ (half_pos he)
    exact ⟨R,hR.halves hQ⟩

theorem Growth.advance (h : Growth) (hK : Region K) (hm : 5 ≤ m) (P : Stage K S m)
    (hl : l+2 ≤ m) (he : 0 < ε) (hk : 0 < k) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∃ Q : Stage K (insert (ρ,k) S) (m+1),
        Close K l ε Q.base P.base := by
  have hh := h.many hK hm P hl (half_pos he) (1+k)
  rw [← Nat.add_assoc] at hh
  obtain ⟨Q,hQ⟩ := hh
  filter_upwards [Q.insert_contact hk hK.compact l (half_pos he)]
    with ρ hr
  obtain ⟨R,hR⟩ := hr
  exact ⟨R,hR.halves hQ⟩

def border (n : ℕ) := (1/2:ℝ)^n
theorem border_pos (n : ℕ) : 0 < border n := by unfold border; positivity
theorem border_limit : Tendsto border atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

structure State (n : ℕ) where
  K : Set ℂ
  S : Sites
  P : Stage K S (5+n)
  region : Region K
  covers : Covers K n
  last : ℝ
  pos : 0 < last
  radius : ℝ
  rad : 0 < radius
  guard : ∀ γ, dist γ (arc P.base) ≤ radius → Tiny γ ∧ (Pins S γ → Window S γ (border n))

namespace State
attribute [local instance] Stage.add Stage.mod Stage.complete

def base (a : State n) := a.P.base
def line (a : State n) := arc a.base

theorem reserve {δ : ℝ} (P : Stage K S (5+n)) (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∀ γ, dist γ (arc P.base) ≤ r →
      Tiny γ ∧ (Pins S γ → Window S γ (border n)) := by
  have hw := P.window
  have he := hw.tiny.near.and (hw.persist P.chart.obs.finite (border_pos n))
  obtain ⟨d,h₁,h₂⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hd h₁)
  exact ⟨r,hr,(lt_min_iff.mp hr').1,fun _ h => h₂ (Metric.mem_ball.mpr
    (h.trans_lt (lt_min_iff.mp hr').2))⟩

theorem start : ∃ a : State 0, a.S = ∅ ∧
    ∀ g : ℝ → ℝ, (∀ j ≤ 3, ∀ x ∈ Icc (-1:ℝ) 1,
      dist (iteratedDeriv j g x) (iteratedDeriv j a.base.1 x) ≤ a.radius) → Shape g := by
  obtain ⟨P,hP⟩ := Seed.first_stage ∅
  obtain ⟨K,hK,_,h₁,Q,hQ⟩ := P.protect ⟨isCompact_empty,empty_subset _⟩ 0
  obtain ⟨δ,hd,hg⟩ := shape_tolerance Q.nice.time (by rw [hQ]; exact hP)
  obtain ⟨r,hr,h₀,h⟩ := reserve (n:=0) Q hd
  exact ⟨⟨K,∅,Q,hK,h₁,1,zero_lt_one,r,hr,h⟩,rfl,fun g hg' =>
    hg g fun j hj x hx => (hg' j hj x hx).trans h₀.le⟩

structure Next (a : State n) (b : State (n+1)) (k : ℕ) (L : ℝ) : Prop where
  small : b.last < a.last/2
  large : L < 1/b.last
  extend : a.K ⊆ b.K
  sites : b.S = insert (b.last,k) a.S
  half : b.radius < a.radius/2
  close : Close a.K (3+n) (a.radius/2) b.base a.base

theorem step (a : State n) (h : Growth) (hk : 0 < k) (hl : 0 < L) :
    ∃ b : State (n+1), Next a b k L := by
  have he := h.advance (l:=3+n) a.region (by omega) a.P (by omega) (half_pos a.rad) hk
  obtain ⟨ρ,⟨hp,hρ⟩,Q,hQ⟩ := ((show ∀ᶠ z in 𝓝[>] (0:ℝ),
    z ∈ Ioo 0 (min (a.last/2) (1/L)) from
    Ioo_mem_nhdsGT (lt_min (half_pos a.pos) (one_div_pos.mpr hl))).and he).exists
  obtain ⟨T,hT,ha,hb,R,hR⟩ := Q.protect a.region (n+1)
  obtain ⟨r,hr,h₀,hg⟩ := reserve (n:=n+1) R (half_pos a.rad)
  obtain ⟨hs,ht⟩ := lt_min_iff.mp hρ
  have h' : L < 1/ρ := by rw [lt_div_iff₀ hp,mul_comm]; exact (lt_div_iff₀ hl).mp ht
  refine ⟨⟨T,insert (ρ,k) a.S,R,hT,hb,ρ,hp,r,hr,hg⟩,hs,h',ha,rfl,h₀,?_⟩
  change Close a.K (3+n) (a.radius/2) R.base a.P.base
  rw [hR]; exact hQ

theorem sequence (a : State 0) (h : Growth) {k : ℕ → ℕ} {L : ℕ → ℝ}
    (hk : ∀ i, 1 ≤ k i) (hl : ∀ i, 0 < L i) :
    ∃ p : ∀ n, State n, p 0 = a ∧ ∀ n, Next (p n) (p (n+1)) (k n) (L n) := by
  have ht (n : ℕ) (b : State n) := b.step h (hk n) (hl n)
  let p := Nat.rec (motive:=State) a (fun n b => (ht n b).choose)
  exact ⟨p,rfl,fun n => (ht n (p n)).choose_spec⟩

end State
end AbelChebyshev.Global
end
