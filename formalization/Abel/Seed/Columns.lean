module

public import Abel.Seed.Weights

/-!
# Derivatives of the analytic end germ in the six basis directions
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Seed
open Arc Inward Intercept Smooth

theorem output_variation {b : ℝ → Arc 1} {v : Arc 1} (he : b 0 = 0)
    (hd : HasDerivAt b v 0) (r : Coord) :
    HasDerivAt (fun x => output (b x) r)
      (-r.val^2 * total one_pos (v * atCoord r w)) 0 := by
  have hh : HasDerivAt (fun x => V (b x)) (velocity v) 0 := by
    have h : DifferentiableAt ℝ V (b 0) := he.symm ▸ V_analytic.differentiableAt
    rw [← tangent_zero,tangent,← he]
    exact h.hasFDerivAt.comp_hasDerivAt 0 hd
  have h₁ : HasDerivAt (fun x => V (b x) (r,stop one_pos)) (velocity v (r,stop one_pos)) 0 :=
    (ContinuousMap.evalCLM (M:=ℝ) ℝ (r,stop one_pos)).hasFDerivAt.comp_hasDerivAt 0 hh
  have h₂ := (hasDerivAt_const 0 r.val).div h₁ (by simp [he])
  have he' : (w * along v).curry r = v * atCoord r w := by ext; simp [mul_comm]
  convert! h₂ using 1
  simp only [he,V_zero,ContinuousMap.one_apply,velocity,ContinuousMap.mul_apply,rMap_apply,
    J_stop,he']
  ring

def path (i : Fin 6) (x : ℝ) : Point := (0,x • unit i)

@[fun_prop] theorem path_reg (i : Fin 6) : ContDiff ℝ ω (path i) := by unfold path; fun_prop
@[simp] theorem path_zero (i : Fin 6) : path i 0 = 0 := by exact Prod.ext rfl (zero_smul _ _)

def column (i : Fin 6) (h : ℝ) := deriv (fun x => difference (path i x) h) 0

theorem column_reg (i : Fin 6) :
    ContDiffAt ℝ ω (Function.uncurry (fun x => difference (path i x))) (0,0) := by
  have h : ContDiffAt ℝ ω (Function.uncurry difference) (path i 0,0) := by
    rw [path_zero]; exact chart.reg
  exact h.comp (f:=fun v : ℝ × ℝ => (path i v.1,v.2)) (0,0) (by fun_prop)

theorem column_analytic (i : Fin 6) : AnalyticAt ℝ (column i) 0 := by
  let F := fun h x => difference (path i x) h
  have hf : ContDiffAt ℝ ω (Function.uncurry F) (0,0) :=
    (column_reg i).comp (f:=fun v : ℝ × ℝ => (v.2,v.1)) (0,0) (by fun_prop)
  exact ((joint_deriv hf).comp (f:=fun h => (h,(0:ℝ))) 0 (by fun_prop)).analyticAt

theorem difference_variation (i : Fin 6) (r : Coord) :
    HasDerivAt (fun x => Inward.difference (line (path i x)) r)
      (2*r.val^2 * integral i.val r) 0 := by
  have h₁ : (fun x => right (line (path i x))) = fun x : ℝ => x • P i.val := by
    ext x; simp [right_eq,path,evenArc_unit]
  have h₂ : (fun x => left (line (path i x))) = fun x : ℝ => -(x • P i.val) := by
    ext x; simp [left_eq,path,evenArc_unit]
  have hd : HasDerivAt (fun x : ℝ => x • P i.val) (P i.val) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const (P i.val)
  have hr := output_variation (by simp) hd r
  have hl := output_variation (by simp) hd.neg r
  simp only [funext_iff] at h₁ h₂
  simp only [Inward.difference,h₁,h₂]
  convert! hl.sub hr using 1
  rw [neg_mul (P _),map_neg,integral]
  ring

theorem column_eq (i : Fin 6) :
    ∀ᶠ h in 𝓝[>] 0, column i h = 2*(rim h).val^2 * integral i.val (rim h) := by
  have ht : Tendsto (fun v : ℝ × ℝ => (path i v.2,v.1)) (𝓝 (0,0)) (𝓝 (0,0)) := by
    simpa using! (show Continuous (fun v : ℝ × ℝ => (path i v.2,v.1)) from
      ((path_reg i).continuous.comp continuous_snd).prodMk continuous_fst).tendsto (0,0)
  have he : ∀ᶠ h in 𝓝 (0:ℝ), ∀ᶠ x in 𝓝 (0:ℝ), 0 < h →
      Inward.D (line (path i x)) h = difference (path i x) h := by
    rw [nhds_prod_eq] at ht
    exact (ht.eventually chart.eq).curry
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with h he hh
  exact ((difference_variation i (rim h)).congr_of_eventuallyEq
    (he.mono fun _ h => (h hh).symm)).deriv

def factor (i : Fin 6) (h : ℝ) :=
  2*(rim h).val^2 * (mass i.val (rim h) / (1+h^2)^i.val)

theorem column_scaled (i : Fin 6) :
    column i =ᶠ[𝓝[>] 0] (fun h => h^(2*i.val) * factor i h) := by
  filter_upwards [column_eq i,self_mem_nhdsWithin] with h he hh
  rw [he,integral_rim (show i.val ≤ 8 by omega) hh,factor]
  ring

theorem factor_reg (i : Fin 6) : Continuous (factor i) := by
  unfold factor
  fun_prop (disch:=intros; positivity)

theorem factor_pos (i : Fin 6) : 0 < factor i 0 := by
  simp only [factor,rim_zero,show high.val = 1 from rfl]
  have := mass_pos i.val high
  positivity

end AbelChebyshev.Seed
end
