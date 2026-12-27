module

public import Abel.Pulse.Profile

/-!
# Restoring analytic time dependence at a fixed small scale
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Pulse
open Global Inward

variable {n m l j : ℕ} {ρ η ε : ℝ} {K : Set ℂ}

theorem piece_nice (h : localized K ρ) (hη : 0 < η) (m n : ℕ) (i : Bool) :
    Nice K (piece m n i ρ η) := by
  let X := fun z : ℂ => (1-z)/(ρ:ℂ)^2
  let D := fun z => argC i (X z)^2+(η:ℂ)^2
  let U := D ⁻¹' Complex.slitPlane
  have hc : Continuous D := by unfold D X argC; fun_prop
  have hu : ComplexDomain K U := by
    refine ⟨Complex.isOpen_slitPlane.preimage hc,fun z hz => to_slit (h.2.2 i z hz).ne _,?_⟩
    intro x
    change argC i ((1-(x:ℂ))/(ρ:ℂ)^2) ^ 2 + (η:ℂ)^2 ∈ Complex.slitPlane
    have he := arg_real i ((1-x)/ρ^2)
    push_cast at he
    rw [he,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_add,Complex.mem_slitPlane_iff]
    exact Or.inl (by rw [Complex.ofReal_re]; positivity)
  refine ⟨contDiff_iff_contDiffAt.mpr fun x =>
    (piece_reg m n i ρ (x:=x) (.inr hη.ne')).comp (f:=fun t => (η,t)) x (by fun_prop),
    ⟨U,hu,?_⟩,piece_real m n i ρ η⟩
  intro z hz
  have hd : DifferentiableAt ℂ X z := by unfold X; fun_prop
  have he := (templateC_diff n i (z:=X z) (η:=η) hz).comp z hd
  exact ((he.mul
    (show DifferentiableAt ℂ (fun z => (1-(ρ:ℂ)^2*X z/2)^(n+1)) z from by fun_prop)).const_mul ((ρ:ℂ)^degree m n i)).differentiableWithinAt

theorem complex_zero (h : localized K ρ) (m n : ℕ) (i : Bool) :
    ∀ z ∈ K, (piece m n i ρ 0).2 z = 0 := by
  intro z hz
  simp only [piece,templateC_off n i (h.2.2 i z hz),zero_mul,mul_zero]

theorem complex_cont (h : localized K ρ) (m n : ℕ) (i : Bool) {z : ℂ} (hz : z ∈ K) :
    ContinuousAt (fun v : ℝ × ℂ => (piece m n i ρ v.1).2 v.2) (0,z) := by
  have ht := (templateC_cont n i (h.2.2 i z hz)).comp_of_eq
    (f:=fun v : ℝ × ℂ => (v.1,(1-v.2)/(ρ:ℂ)^2)) (by exact (show Continuous (fun v : ℝ × ℂ => (v.1,(1-v.2)/(ρ:ℂ)^2)) by fun_prop).continuousAt (x:=(0,z))) rfl
  exact continuousAt_const.mul (ht.mul (by fun_prop))

theorem complex_small (hK : Region K) (h : localized K ρ) (m n : ℕ) (i : Bool)
    (he : 0 < ε) : ∀ᶠ η in 𝓝 (0:ℝ), ∀ z ∈ K, ‖(piece m n i ρ η).2 z‖ < ε := by
  apply hK.compact.eventually_forall_of_forall_eventually
  intro z hz
  exact (complex_cont h m n i hz).norm.eventually
    (gt_mem_nhds (by simpa only [complex_zero h m n i z hz,norm_zero] using he))

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ → ℝ}

theorem finite_deriv (hf : ContDiff ℝ (↑(n+1):ℕ∞ω) (Function.uncurry F)) :
    ContDiff ℝ n (fun z : E × ℝ => deriv (F z.1) z.2) := by
  have hc : ContDiff ℝ (↑(n+1):ℕ∞ω)
      (Function.uncurry (fun z : E × ℝ => F z.1)) :=
    hf.comp (f:=fun z : (E × ℝ) × ℝ => (z.1.1,z.2)) (by fun_prop)
  have hd := hc.fderiv (g:=Prod.snd) (n:=(n:ℕ∞ω)) contDiff_snd (by simp)
  exact hd.clm_apply (contDiff_const (c:=(1:ℝ)))

theorem finite_cont (hf : ContDiff ℝ n (Function.uncurry F)) (hj : j ≤ n) :
    Continuous (fun z : E × ℝ => iteratedDeriv j (F z.1) z.2) := by
  induction j generalizing n F with
  | zero => simp only [iteratedDeriv_zero]; exact hf.continuous
  | succ j ih =>
    simp only [iteratedDeriv_succ']
    exact ih (F:=fun q => deriv (F q))
      (finite_deriv (n:=j) (hf.of_le (by exact_mod_cast hj))) le_rfl
end

theorem piece_limit (m n : ℕ) (i : Bool) (ρ : ℝ) (he : 0 < ε) :
    ∀ᶠ η in 𝓝 0, NearTime n ε (piece m n i ρ η).1 (piece m n i ρ 0).1 := by
  have hh : ∀ᶠ η in 𝓝 0, ∀ j ∈ Finset.range (n+1), ∀ x ∈ Icc (-2:ℝ) 2,
      dist (iteratedDeriv j (piece m n i ρ η).1 x) (iteratedDeriv j (piece m n i ρ 0).1 x) < ε := by
    apply (Finset.range (n+1)).finite_toSet.eventually_all.mpr
    intro j hj
    have hc := finite_cont (F:=fun s => (piece m n i ρ s).1) (piece_smooth m n i ρ)
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro x _
    have ht := hc.continuousAt (x:=(0,x))
    exact (ht.dist (ht.comp_of_eq (f:=fun v : ℝ × ℝ => (0,v.2)) (by fun_prop) rfl)).eventually
      (gt_mem_nhds (by simpa using he))
  exact hh.mono fun _ h j hj => h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

theorem arc_limit (m n : ℕ) (i : Bool) (ρ : ℝ) :
    Tendsto (fun η => arc (piece m n i ρ η)) (𝓝 0) (𝓝 (arc (piece m n i ρ 0))) :=
  Metric.tendsto_nhds.mpr fun _ he => (piece_limit m n i ρ he).mono fun _ h => h.arc_dist

end AbelChebyshev.Pulse
end
