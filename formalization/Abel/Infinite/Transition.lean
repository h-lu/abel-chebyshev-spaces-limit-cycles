module

public import Abel.Infinite.Bump

/-!
# The actual local change of coordinates across [1,2]
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc

variable (i : Bool) {z u : ℝ}

def transPath (u z : ℝ) : Arc 1 :=
  flow one_pos (sectionX i 1 z,block 1 2 (A (u • test)),block 1 2 B)

def transX (u z t : ℝ) := extend one_pos (transPath i u z) (t-1)
def transK (u z t : ℝ) := test t * kernel i t (sign i / transX i u z t)
def transition (u z : ℝ) := coord i 2 (transX i u z 2)

theorem trans_input (hu : |u| < a/2) (z : ℝ) : transX i u z 1 = sectionX i 1 z := by
  have h := ((good_test hu).existsOn (l:=1) (r:=2) zero_le_one one_lt_two
    (sectionX i 1 z)).flow_ivp
  rw [transX,sub_self,extend_start]
  exact h.1

theorem trans_output (u z : ℝ) : transX i u z 2 = out (u • test) 1 2 (sectionX i 1 z) := by
  rw [transX,show (2:ℝ)-1 = 1 by norm_num,extend_stop]; rfl

theorem trans_segment (hu : |u| < a/2) (z : ℝ) :
    Segment (A (u • test)) B (Icc 1 2) (transX i u z) := by
  have h : IVP one_pos (block 1 2 (A (u • test))) (block 1 2 B)
      (sectionX i 1 z) (transPath i u z) :=
    ((good_test hu).existsOn zero_le_one one_lt_two _).flow_ivp
  have hs : Segment (fun t => A (u • test) (1+t)) (fun t => B (1+t))
      (Icc 0 1) (extend one_pos (transPath i u z)) := by
    intro t ht
    simpa only [block_apply,show (2:ℝ)-1 = 1 by norm_num,one_mul] using h.derivative ht
  exact hs.retime (fun t => t-1) (fun _ => 1) (fun _ ht =>
    ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩) (fun t _ =>
    ((hasDerivAt_id' t).sub_const 1).hasDerivWithinAt) (by simp) (by simp)

theorem trans_sign (hu : |u| < a/2) (hz : 0 < sign i/sectionX i 1 z)
    {t : ℝ} (ht : t ∈ Icc (1:ℝ) 2) : 0 < sign i/transX i u z t :=
  segment_sign i (good_test hu) zero_le_one (trans_segment i hu z)
    (by rwa [trans_input i hu z]) ht

theorem transPath_reg (z : ℝ) (hz : AnalyticAt ℝ (sectionX i 1) z) :
    ContDiffAt ℝ ω (Function.uncurry (transPath i)) (0,z) := by
  have h : Good ((0:ℝ) • test) := by simpa using base_good
  have he (u : ℝ) : block 1 2 (A (u • test)) =
      block 1 2 (A 0) - u • block 1 2 test := by
    ext; simp; ring
  have hc := (h.existsOn zero_le_one one_lt_two (sectionX i 1 z)).analytic.contDiffAt (n:=ω)
  refine hc.comp (f:=fun v : ℝ × ℝ =>
    (sectionX i 1 v.2,block 1 2 (A (v.1 • test)),block 1 2 B)) (0,z) ?_
  rw [show (fun v : ℝ × ℝ => (sectionX i 1 v.2,block 1 2 (A (v.1 • test)),block 1 2 B)) =
      fun v : ℝ × ℝ => (sectionX i 1 v.2,block 1 2 (A 0) - v.1 • block 1 2 test,block 1 2 B)
      from funext fun v => by rw [he]]
  exact (hz.contDiffAt.comp (f:=Prod.snd) ((0:ℝ),z) contDiffAt_snd).prodMk (by fun_prop)

theorem trans_zero (hz : 0 < sign i/sectionX i 1 z) (he : coord i 1 (sectionX i 1 z) = z) :
    transition i 0 z = z := by
  rw [transition,trans_output,zero_smul,base_conserves i zero_le_one one_lt_two hz,he]

theorem transition_id : ∀ᶠ z in 𝓝 0, transition i 0 z = z := by
  filter_upwards [section_sign i zero_lt_one,section_coord i zero_lt_one] with z h₁ h₂
  exact trans_zero i h₁ h₂

theorem trans_positive : 0 < sign i/transX i 0 0 2 :=
  trans_sign i (by simpa using half_pos a_pos)
    (section_sign i zero_lt_one).self_of_nhds (right_mem_Icc.mpr one_le_two)

theorem transition_regular : ContDiffAt ℝ ω (Function.uncurry (transition i)) (0,0) := by
  have hc : ContDiffAt ℝ ω (fun v : ℝ × ℝ => transX i v.1 v.2 2) (0,0) :=
    (ContinuousMap.evalCLM ℝ (Set.projIcc (0:ℝ) 1 zero_le_one (2-1)) : Arc 1 →L[ℝ] ℝ).contDiff.contDiffAt.comp
      (0,0) (transPath_reg i 0 (section_analytic i zero_lt_one))
  have hn : transX i 0 0 2 ≠ 0 := by
    intro he
    have h := trans_positive i
    simp [he] at h
  have hs := χ_smooth i (add_pos (trans_positive i) (mul_pos (β_pos i) two_pos))
  exact hs.comp (f:=fun v : ℝ × ℝ => ((2:ℝ),sign i/transX i v.1 v.2 2)) (0,0)
    (contDiffAt_const.prodMk (contDiffAt_const.div hc hn))

end AbelChebyshev.Infinite
end
