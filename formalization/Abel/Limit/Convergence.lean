module

public import Abel.Global.Close
public import Abel.Inward.Geometry
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Passing to a smooth limit with analytic continuation in time

Successive differences need only be summably small eventually for each
fixed derivative and on each fixed compact subset of complex time.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Inward Smooth

variable {X E : Type} [NormedAddCommGroup E] [CompleteSpace E]

def pointLimit (f : ℕ → X → E) (x : X) :=
  (∑' n, (f (n+1) x - f n x)) + f 0 x

theorem uniform_limit {f : ℕ → X → E} {K : Set X} {u : ℕ → ℝ}
    (hs : Summable u)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ K, dist (f (n+1) x) (f n x) ≤ u n) :
    TendstoUniformlyOn f (pointLimit f) atTop K := by
  have ht := tendstoUniformlyOn_tsum_nat_eventually
    (f:=fun n x => f (n+1) x - f n x) (s:=K) hs
    (hb.mono fun n hn x hx => by rw [← dist_eq_norm]; exact hn x hx)
  have hc : TendstoUniformlyOn (fun _ : ℕ => f 0) (f 0) atTop K :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε he => Eventually.of_forall fun _ _ _ => by simpa
  refine (ht.add hc).congr (Eventually.of_forall fun n x _ => ?_)
  simp only [Pi.add_apply,Finset.sum_range_sub (fun i => f i x),sub_add_cancel]

def band := Ioo (-2:ℝ) 2

theorem band_open : IsOpen band := isOpen_Ioo

theorem in_band {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : x ∈ band :=
  ⟨by linarith [hx.1],by linarith [hx.2]⟩

def clamp (x : ℝ) := max (-3/2:ℝ) (min x (3/2))

theorem clamp_mem (x : ℝ) : clamp x ∈ band := by
  rw [clamp,band,mem_Ioo]
  exact ⟨lt_max_of_lt_left (by norm_num),max_lt (by norm_num) (min_lt_of_right_lt (by norm_num))⟩

theorem clamp_eq {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    clamp =ᶠ[𝓝 x] id := by
  filter_upwards [Ioo_mem_nhds (show (-3/2:ℝ) < x by linarith [hx.1])
    (show x < 3/2 by linarith [hx.2])] with t ht
  rw [clamp,min_eq_left ht.2.le,max_eq_right ht.1.le]; rfl

variable {f : ℕ → ℝ → ℝ} {u : ℕ → ℝ}

def segmentLimit (f : ℕ → ℝ → ℝ) (j : ℕ) := pointLimit (fun n => iteratedDeriv j (f n))

theorem time_limit (hs : Summable u)
    (hf : ∀ n, ContDiff ℝ ω (f n))
    (hb : ∀ j, ∀ᶠ n in atTop, NearTime j (u n) (f (n+1)) (f n)) :
    ∃ g : Profile, Regular g ∧
      (∀ x ∈ Icc (-1:ℝ) 1, ∀ᶠ t in 𝓝 x, Tendsto (fun n => f n t) atTop (𝓝 (g t))) ∧
      ∀ j, TendstoUniformlyOn (fun n => iteratedDeriv j (f n)) (iteratedDeriv j g) atTop
        (Icc (-1:ℝ) 1) := by
  have ht (j : ℕ) : TendstoUniformlyOn (fun n => iteratedDeriv j (f n))
      (segmentLimit f j) atTop band :=
    uniform_limit hs ((hb j).mono fun _ h x hx => (h j le_rfl x (Ioo_subset_Icc_self hx)).le)
  have hd (j : ℕ) (x) (hx : x ∈ band) :
      HasDerivAt (segmentLimit f j) (segmentLimit f (j+1) x) x := by
    apply hasDerivAt_of_tendstoUniformlyOn band_open (ht (j+1)) _
      (fun x hx => (ht j).tendsto_at hx) hx
    refine Eventually.of_forall fun n t _ => ?_
    rw [iteratedDeriv_succ]
    exact ((hf n).differentiable_iteratedDeriv j (by simp) t).hasDerivAt
  have hc (j : ℕ) : ContinuousOn (segmentLimit f j) band :=
    fun x hx => (hd j x hx).continuousAt.continuousWithinAt
  have ha (j n : ℕ) : ContDiffOn ℝ (n:ℕ∞ω) (segmentLimit f j) band := by
    induction n generalizing j with
    | zero => simpa only [Nat.cast_zero,contDiffOn_zero] using! hc j
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen band_open]
      exact ⟨fun x hx => (hd j x hx).differentiableAt.differentiableWithinAt,
        by simp,(ih (j+1)).congr fun t h => (hd j t h).deriv⟩
  let g : Profile := ⟨segmentLimit f 0 ∘ clamp,(hc 0).comp_continuous (by unfold clamp; fun_prop)
    clamp_mem⟩
  have he (x) (hx : x ∈ Icc (-1:ℝ) 1) : (g:ℝ → ℝ) =ᶠ[𝓝 x] segmentLimit f 0 :=
    (clamp_eq hx).mono fun _ h => congrArg (segmentLimit f 0) h
  have he' (j : ℕ) (x) (hx : x ∈ band) :
      iteratedDeriv j (segmentLimit f 0) x = segmentLimit f j x := by
    induction j generalizing x with
    | zero => simp
    | succ j ih =>
      have h : iteratedDeriv j (segmentLimit f 0) =ᶠ[𝓝 x] segmentLimit f j :=
        (band_open.eventually_mem hx).mono ih
      rw [iteratedDeriv_succ,h.deriv_eq,(hd j _ hx).deriv]
  refine ⟨g,fun x hx => ((contDiffOn_infty.mpr (ha 0)).contDiffAt
    (band_open.mem_nhds (in_band hx))).congr_of_eventuallyEq (he _ hx),?_,fun j => ?_⟩
  · intro x hx
    filter_upwards [he x hx,band_open.eventually_mem (in_band hx)] with t he ht'
    rw [he]
    simpa only [iteratedDeriv_zero] using! (ht 0).tendsto_at ht'
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε heps
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (ht j) ε heps] with n hn x hx
  rw [(he _ hx).iteratedDeriv_eq,he' j x (in_band hx)]
  exact hn x (in_band hx)

theorem arc_limit {g : Profile} {p : ℕ → Coeff}
    (ht : TendstoUniformlyOn (fun n => (p n).1) g atTop (Icc (-1:ℝ) 1)) :
    Tendsto (fun n => arc (p n)) atTop (𝓝 (Inward.restrict g)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε he] with n hn
  rw [dist_comm,ContinuousMap.dist_lt_iff he]
  exact fun t => hn t.val t.property

end AbelChebyshev.Global
end
