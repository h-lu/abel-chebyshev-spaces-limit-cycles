module

public import Abel.Seed.Solve

/-!
# The adjusted family and its tangent to the sixth direction
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Arc Inward Intercept Smooth

def setting (z : Param) := initial z (solution.c z)
def control (l e : ℝ) := solution.c ((l,e),0)
def tuned (l e : ℝ) := setting ((l,e),0)
def dir (l : ℝ) := last + push (deriv (control l) 0)

theorem setting_reg : ContDiffAt ℝ ω setting 0 := by
  have := solution.reg.contDiffAt (n:=ω)
  unfold setting initial; fun_prop

@[simp] theorem setting_zero : setting 0 = 0 := by rw [setting,initial_zero,solution.zero,map_zero]

theorem setting_rows : ∀ᶠ z in 𝓝 (0:Param), ∀ i : Fin 5, row i.val (line (setting z)) = z.2 i := by
  have ht : Tendsto setting (𝓝 0) (𝓝 0) := by simpa using setting_reg.continuousAt.tendsto
  filter_upwards [ht.eventually rows_eq,solution.holds] with z he hs
  exact fun i => (he i).trans (congrFun hs i)

theorem setting_near : Tendsto setting (𝓝 0) (𝓝 0) := by simpa using setting_reg.continuousAt.tendsto

theorem control_reg : ContDiffAt ℝ ω (Function.uncurry control) (0,0) :=
  solution.reg.contDiffAt.comp (f:=fun v : ℝ × ℝ => (v,(0:Ctrl))) (0,0) (by fun_prop)

theorem tuned_reg : ContDiffAt ℝ ω (Function.uncurry tuned) (0,0) :=
  setting_reg.comp (f:=fun v : ℝ × ℝ => (v,(0:Ctrl))) (0,0) (by fun_prop)

theorem tuned_eq (l e : ℝ) : tuned l e = (l,e • last + push (control l e)) := rfl
@[simp] theorem tuned_zero : tuned 0 0 = 0 := setting_zero

theorem odd_near : ∀ᶠ l in 𝓝 (0:ℝ), tuned l 0 = (l,0) := by
  filter_upwards [solution.off] with l hl
  rw [tuned_eq,control,hl,zero_smul,map_zero,add_zero]

theorem tuned_near : Tendsto (Function.uncurry tuned) (𝓝 (0,0)) (𝓝 0) :=
  setting_zero ▸ tuned_reg.continuousAt.tendsto

theorem tuned_rows : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), ∀ i < 5, row i (line (tuned z.1 z.2)) = 0 := by
  have ht : Tendsto (fun v : ℝ × ℝ => (v,(0:Ctrl))) (𝓝 (0,0)) (𝓝 0) :=
    (show Continuous (fun v : ℝ × ℝ => (v,(0:Ctrl))) by fun_prop).tendsto _
  filter_upwards [ht.eventually setting_rows] with z hz
  exact fun i hi => hz ⟨i,hi⟩

theorem dir_reg : ContDiffAt ℝ ω dir 0 := by
  have hc := (control_reg.fderiv_right (m:=ω) (by simp)).comp
    (f:=fun l : ℝ => (l,(0:ℝ))) 0 (by fun_prop)
  have hh : ContDiffAt ℝ ω (fun l => fderiv ℝ (Function.uncurry control) (l,0) (0,1)) 0 :=
    hc.clm_apply contDiffAt_const
  have hd : (fun l => deriv (control l) 0) =ᶠ[𝓝 0]
      fun l => fderiv ℝ (Function.uncurry control) (l,0) (0,1) := by
    have ht : ContinuousAt (fun l : ℝ => (l,(0:ℝ))) 0 := by fun_prop
    filter_upwards [ht.eventually (control_reg.eventually (by simp))] with l hl
    have h : HasDerivAt (fun e => (l,e)) (0,1) (0:ℝ) :=
      HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id' _)
    exact (((hl.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt _ h).deriv
  exact contDiffAt_const.add (push.contDiff.contDiffAt.comp _ (hh.congr_of_eventuallyEq hd))

theorem tuned_deriv : ∀ᶠ l in 𝓝 (0:ℝ), HasDerivAt (tuned l) (0,dir l) 0 := by
  have ht : ContinuousAt (fun l : ℝ => (l,(0:ℝ))) 0 := by fun_prop
  filter_upwards [ht.eventually (control_reg.eventually (by simp))] with l hl
  have hc : DifferentiableAt ℝ (control l) 0 :=
    (hl.differentiableAt (by simp)).comp 0 (f:=fun e => (l,e)) (by fun_prop)
  have hd : HasDerivAt (fun e : ℝ => e • last) last 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const last
  exact HasDerivAt.prodMk (hasDerivAt_const 0 l)
    (hd.add (push.hasFDerivAt.comp_hasDerivAt 0 hc.hasDerivAt))

@[simp] theorem dir_zero : dir 0 = last := by
  have ht : Tendsto (fun e : ℝ => (((0:ℝ),e),(0:Ctrl))) (𝓝 0) (𝓝 0) :=
    (show Continuous (fun e : ℝ => (((0:ℝ),e),(0:Ctrl))) by fun_prop).tendsto _
  have he : rows ∘ tuned 0 =ᶠ[𝓝 0] fun _ => 0 := ht.eventually solution.holds
  have hr : HasFDerivAt rows (fderiv ℝ rows 0) (tuned 0 0) := by
    rw [tuned_zero]; exact (rows_reg.differentiableAt (by simp)).hasFDerivAt
  have hh := (hr.comp_hasDerivAt 0 tuned_deriv.self_of_nhds).deriv
  rw [he.deriv_eq,deriv_const',dir,show ((0,last + push (deriv (control 0) 0)):Point) =
    (0,last) + embed (deriv (control 0) 0) by ext <;> simp [embed],map_add,free_column,zero_add] at hh
  have h₀ : deriv (control 0) 0 = 0 := (injective_iff_map_eq_zero _).mp matrix_inj _ hh.symm
  rw [dir,h₀,map_zero,add_zero]

end AbelChebyshev.Seed
end
