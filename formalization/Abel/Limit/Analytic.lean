module

public import Abel.Limit.Convergence

/-!
# Complex neighborhoods of the half-open time interval

The protected compact set can be enlarged after every finite step.
Each fixed real point short of the right endpoint eventually belongs
to the interior of one such set.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Smooth Inward

def sector := {z : ℂ | 2*|z.im| < 1-z.re}
def reach (n : ℕ) : ℝ := 1-(1/2:ℝ)^n

theorem sector_open : IsOpen sector := isOpen_lt (by fun_prop) (by fun_prop)

theorem reach_lt (n : ℕ) : reach n < 1 := sub_lt_self _ (by positivity)

theorem reach_limit : Tendsto reach atTop (𝓝 1) := by
  simpa only [sub_zero] using! (tendsto_const_nhds (x:=(1:ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num))

structure Region (K : Set ℂ) : Prop where
  compact : IsCompact K
  inside : K ⊆ sector

def Covers (K : Set ℂ) (n : ℕ) := ∀ x ∈ Icc (-1:ℝ) (reach n), (x:ℂ) ∈ interior K

variable {K : Set ℂ} {S : Sites} {m : ℕ}

theorem Stage.protect (P : Stage K S m) (hK : Region K) (n : ℕ) :
    ∃ L : Set ℂ, Region L ∧ K ⊆ L ∧ Covers L n ∧ ∃ Q : Stage L S m, Q.base = P.base := by
  obtain ⟨U,hu,hh⟩ := P.enlarge
  have ht := hK.compact.union (isCompact_Icc.image
    (f:=fun x : ℝ => (x:ℂ)) (s:=Icc (-1:ℝ) (reach n)) (by fun_prop))
  have hs : K ∪ (fun x : ℝ => (x:ℂ)) '' Icc (-1) (reach n) ⊆ U ∩ sector := by
    rintro z (h|⟨x,hx,rfl⟩)
    · exact ⟨hu.2.1 h,hK.inside h⟩
    exact ⟨hu.2.2 x,by simp [sector,hx.2.trans_lt (reach_lt n)]⟩
  obtain ⟨L,hL,h₁,h₂⟩ := exists_compact_between ht (hu.1.inter sector_open) hs
  exact ⟨L,⟨hL,h₂.trans inter_subset_right⟩,subset_union_left.trans (h₁.trans interior_subset),
    fun x hx => h₁ (.inr ⟨x,hx,rfl⟩),hh _ (h₂.trans inter_subset_left)⟩

theorem covers_time {K : ℕ → Set ℂ} (h : ∀ n, Covers (K n) n)
    {x : ℝ} (hx : x ∈ Ico (-1:ℝ) 1) : ∃ n, (x:ℂ) ∈ interior (K n) := by
  obtain ⟨n,hn⟩ := (reach_limit.eventually (lt_mem_nhds hx.2)).exists
  exact ⟨n,h n _ ⟨hx.1,hn.le⟩⟩

theorem analytic_limit {K : ℕ → Set ℂ} {f : ℕ → Coeff} {u : ℕ → ℝ}
    {g : ℝ → ℝ} (hs : Summable u)
    (hf : ∀ n, Nice (K n) (f n)) (hm : Monotone K) (hc : ∀ n, Covers (K n) n)
    (hb : ∀ n, NearComplex (K n) (u n) (f (n+1)).2 (f n).2)
    (hg : ∀ x ∈ Icc (-1:ℝ) 1, ∀ᶠ t in 𝓝 x, Tendsto (fun n => (f n).1 t) atTop (𝓝 (g t))) :
    AnalyticOnNhd ℝ g (Ico (-1:ℝ) 1) := by
  intro x hx
  obtain ⟨N,hN⟩ := covers_time hc hx
  let U := interior (K N)
  let F := fun n => (f n).2
  have ht : TendstoUniformlyOn F (pointLimit F) atTop U := by
    refine uniform_limit hs ?_
    filter_upwards [eventually_ge_atTop N] with n hn z hz
    exact (hb n z (hm hn (interior_subset hz))).le
  have hd : DifferentiableOn ℂ (pointLimit F) U := by
    refine ht.tendstoLocallyUniformlyOn.differentiableOn ?_ isOpen_interior
    filter_upwards [eventually_ge_atTop N] with n hn
    obtain ⟨V,hv,h⟩ := (hf n).hol
    exact h.mono (interior_subset.trans ((hm hn).trans hv.2.1))
  have ha : AnalyticAt ℝ (pointLimit F) (x:ℂ) :=
    (hd.analyticAt (isOpen_interior.mem_nhds hN)).restrictScalars
  have h₁ : AnalyticAt ℝ (fun t : ℝ => (pointLimit F t).re) x :=
    (Complex.reCLM.analyticAt _).comp
      (ha.comp (f:=Complex.ofRealCLM) (Complex.ofRealCLM.analyticAt x))
  refine h₁.congr ?_
  filter_upwards [hg x (Ico_subset_Icc_self hx),
    (Complex.ofRealCLM.continuous.tendsto x).eventually (isOpen_interior.mem_nhds hN)]
    with t h₀ h₁
  have he : Tendsto (fun n => F n (t:ℂ)) atTop (𝓝 (g t:ℂ)) := by
    exact ((Complex.ofRealCLM.continuous.tendsto _).comp h₀).congr
      (fun n => ((hf n).real t).symm)
  have heq : pointLimit F (t:ℂ) = (g t:ℂ) := tendsto_nhds_unique (ht.tendsto_at h₁) he
  simp [heq]

end AbelChebyshev.Global
end
