module

public import Abel.Limit.Sequence
public import Abel.Infinite.Prescribe

/-!
# Summable changes and the limiting regularity
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Inward Intercept Smooth

structure Chain (k : ℕ → ℕ) (L : ℕ → ℝ) where
  p : ∀ n, State n
  next : ∀ n, State.Next (p n) (p (n+1)) (k n) (L n)
  empty : (p 0).S = ∅
  shape : ∀ g : ℝ → ℝ, (∀ j ≤ 3, ∀ x ∈ Icc (-1:ℝ) 1,
    dist (iteratedDeriv j g x) (iteratedDeriv j (p 0).base.1 x) ≤ (p 0).radius) → Shape g

variable {k : ℕ → ℕ} {L : ℕ → ℝ}

theorem Growth.chain (h : Growth) (hk : ∀ n, 1 ≤ k n) (hl : ∀ n, 0 < L n) :
    Nonempty (Chain k L) := by
  obtain ⟨a,ha,hg⟩ := State.start
  obtain ⟨p,rfl,hp⟩ := a.sequence h hk hl
  exact ⟨p,hp,ha,hg⟩

namespace Chain
variable (P : Chain k L)

def node (n : ℕ) := (P.p (n+1)).last
def b (n : ℕ) := (P.p n).base
def lines (n : ℕ) := arc (P.b n)
def radius (n : ℕ) := (P.p n).radius
def protectedSet (n : ℕ) := (P.p n).K
def sites (n : ℕ) := (P.p n).S

theorem pos (n : ℕ) : 0 < P.node n := (P.p _).pos

theorem decreases : StrictAnti P.node ∧ Tendsto P.node atTop (𝓝[>] 0) :=
  Infinite.tends_to_end P.pos (fun n => (P.next (n+1)).small)

theorem mono : Monotone P.protectedSet := monotone_nat_of_le_succ fun i => (P.next i).extend

theorem sites_succ (n : ℕ) : P.sites (n+1) = insert (P.node n,k n) (P.sites n) :=
  (P.next n).sites

theorem sites_mono : Monotone P.sites :=
  monotone_nat_of_le_succ fun i => by rw [P.sites_succ]; exact subset_insert _ _

theorem member (n : ℕ) : (P.node n,k n) ∈ P.sites (n+1) := by simp [sites_succ]

theorem known (n : ℕ) {t : ℝ} {j : ℕ} (ht : (t,j) ∈ P.sites n) : t ∈ range P.node := by
  induction n with
  | zero => simp [sites,P.empty] at ht
  | succ n ih =>
    rw [sites_succ] at ht
    rcases ht with he|h
    · exact ⟨n,(congrArg Prod.fst he).symm⟩
    exact ih h

theorem nice (n : ℕ) : Nice (P.protectedSet n) (P.b n) := (P.p n).P.nice
theorem window (n : ℕ) : Window (P.sites n) (P.lines n) 0 := (P.p n).P.window
theorem high_eq (n : ℕ) : contrast (P.lines n) high = 0 := (P.p n).P.high (by omega)

theorem positive (n : ℕ) : 0 < P.radius n := (P.p n).rad

theorem sum : Summable P.radius := by
  have hb (n : ℕ) : P.radius n ≤ P.radius 0 * (1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (show P.radius (n+1) < P.radius n/2 from (P.next n).half).le.trans (by linarith)
  exact ((summable_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num)
    (by norm_num)).mul_left (P.radius 0)).of_nonneg_of_le (fun n => (P.positive n).le) hb

theorem close {n i : ℕ} (h : n ≤ i) :
    Close (P.protectedSet n) (3+n) (P.radius n) (P.b i) (P.b n) := by
  induction h using Nat.decreasingInduction with
  | self => exact Close.refl _ _ (P.positive i) _
  | of_succ n h ih =>
    exact (ih.restrict (P.next n).extend (by omega) (P.next n).half.le).halves (P.next n).close

theorem time_near (j : ℕ) :
    ∀ᶠ n in atTop, NearTime j (P.radius n) (P.b (n+1)).1 (P.b n).1 := by
  filter_upwards [eventually_ge_atTop j] with n hn
  exact (P.close (Nat.le_succ n)).real.restrict (by omega) le_rfl

theorem in_radius {β : Line} (ht : Tendsto P.lines atTop (𝓝 β)) (n : ℕ) :
    dist β (P.lines n) ≤ P.radius n := by
  apply le_of_tendsto (ht.dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop n] with i hi
  exact (P.close hi).arc_dist.le

theorem regular_limit : ∃ g : Profile, Inward.Regular g ∧ AnalyticOnNhd ℝ g (Ico (-1:ℝ) 1) ∧
    Shape g ∧ Tendsto P.lines atTop (𝓝 (Inward.restrict g)) := by
  obtain ⟨g,hg,h₁,ht⟩ := time_limit (f:=fun n => (P.b n).1) P.sum
    (fun n => (P.nice n).time) P.time_near
  have ha := analytic_limit P.sum P.nice P.mono (fun n => (P.p n).covers)
    (fun n => (P.close (Nat.le_succ n)).complex) h₁
  refine ⟨g,hg,ha,P.shape g ?_,arc_limit (p:=P.b) (by simpa only [iteratedDeriv_zero] using! ht 0)⟩
  intro j hj x hx
  apply le_of_tendsto (((ht j).tendsto_at hx).dist tendsto_const_nhds)
  exact Eventually.of_forall fun i => ((P.close (Nat.zero_le i)).real j hj x
    ⟨by linarith [hx.1],by linarith [hx.2]⟩).le

end Chain
end AbelChebyshev.Global
end
