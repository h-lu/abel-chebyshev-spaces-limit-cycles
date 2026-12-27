module

public import Abel.Smooth.Profile
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Smooth limits with successively increasing derivative bounds

Only finitely many derivatives are controlled in each step. Uniform
bounds for the whole real line follow from the support conditions.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Smooth
open Arc

variable {ε : ℝ} {k : ℕ} {f g : Profile}

def budget (ε : ℝ) (n : ℕ) := ε / 4 * (1/2:ℝ)^n

theorem budget_pos (h : 0 < ε) (n : ℕ) : 0 < budget ε n := by
  unfold budget; positivity

theorem budget_sum (ε : ℝ) : Summable (budget ε) :=
  (summable_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_left _

theorem budget_total (ε : ℝ) : ∑' n, budget ε n = ε/2 := by
  unfold budget
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

theorem Compact.sub (hf : Compact f) (hg : Compact g) : Compact (f-g) :=
  ⟨hf.smooth.sub hg.smooth,fun t h => by rw [ContinuousMap.sub_apply,hf.small t h,
    hg.small t h,sub_zero]⟩

theorem Compact.bound (hf : Compact f) (j : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ j f t‖ ≤ ‖timeJet j f‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · have h := (timeJet j f).norm_coe_le_norm ⟨t,ht⟩
    rw [timeJet_apply hf.smooth] at h
    exact h
  have he : (f : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.eventually_mem ht] with s hs
    exact hf.small _ (by by_contra! h; exact hs ⟨h.1.le,h.2.le⟩)
  rw [he.iteratedDeriv_eq,iteratedDeriv_const_zero,norm_zero]
  exact norm_nonneg _

theorem sum_bound {ι E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {v : ι → ℝ} {f : ι → E} (hs : Summable v) (hb : ∀ i, ‖f i‖ ≤ v i) :
    ‖∑' i, f i‖ ≤ ∑' i, v i := by
  have hf : Summable (fun i => ‖f i‖) :=
    hs.of_norm_bounded (by simpa using hb)
  exact (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum hb hs)

theorem compact_limit {p : ℕ → Profile} (hε : 0 < ε)
    (hp : ∀ n, Compact (p n))
    (hc : ∀ n, Near (n+k) (budget ε n) (p (n+1)) (p n)) :
    ∃ g : Profile, Compact g ∧ Near k ε g (p 0) ∧
      Tendsto (fun n => slice (p n)) atTop (𝓝 (slice g)) := by
  let q := fun n => p (n+1) - p n
  have hq : ∀ n, Compact (q n) := fun n => (hp _).sub (hp _)
  let v := fun j n => ‖timeJet j (q n)‖
  have hv : ∀ j n, j ≤ n+k → v j n ≤ budget ε n := by
    intro j n hj
    unfold v q
    rw [timeJet_sub (hp _).smooth (hp _).smooth,← dist_eq_norm]
    exact (hc n j hj).le
  have hs : ∀ j : ℕ, (j:ℕ∞) ≤ ⊤ → Summable (v j) := by
    intro j _
    apply (budget_sum ε).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop j] with n hn
    simpa only [v,norm_norm] using hv j n (by omega)
  have hb : ∀ (j : ℕ) n t, (j:ℕ∞) ≤ ⊤ → ‖iteratedFDeriv ℝ j (q n) t‖ ≤ v j n :=
    fun j n t _ => (hq _).bound _ _
  have hsm : ContDiff ℝ ∞ (fun t => ∑' n, q n t) :=
    contDiff_tsum (f:=fun n => (q n : ℝ → ℝ)) (fun n => (hq n).smooth) hs hb
  let u : Profile := ⟨_,hsm.continuous⟩
  have hu : Compact u := by
    refine ⟨hsm,fun t ht => ?_⟩
    change ∑' n, q n t = 0
    simp [(fun n => (hq n).small t ht)]
  refine ⟨u + p 0,hu.add (hp _),?_,?_⟩
  · intro j hj
    rw [timeJet_add hu.smooth (hp _).smooth,dist_eq_norm,add_sub_cancel_right]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    rw [← budget_total]
    apply ((timeJet j u).norm_le (by rw [budget_total]; positivity)).mpr
    intro t
    rw [timeJet_apply hu.smooth,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedFDeriv ℝ j (fun t => ∑' n, q n t) t.val‖ ≤ _
    rw [iteratedFDeriv_tsum_apply (f:=fun n => (q n : ℝ → ℝ)) (fun n => (hq n).smooth)
      hs hb le_top]
    exact sum_bound (budget_sum ε) (fun n => (hb j n _ le_top).trans (hv j n (by omega)))
  · have hsum : Summable (fun n => slice (q n)) := by
      simpa [v] using (hs 0 le_top).of_norm
    have he : slice u = ∑' n, slice (q n) := by
      ext t
      rw [slice_apply,← ContinuousMap.tsum_apply hsum]
      simp [u]
    rw [map_add,he]
    have ht := hsum.hasSum.tendsto_sum_nat.add_const (slice (p 0))
    simpa only [q,map_sub,Finset.sum_range_sub (fun i => slice (p i)),sub_add_cancel] using ht

end AbelChebyshev.Smooth
end
