module

public import Abel.Inward.Rectangle

/-!
# A single analytic fixed point for the two signs and both limits
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Inward
open Arc

def along : Arc 1 →L[ℝ] Rect := ContinuousMap.compCLM ℝ ℝ ⟨Prod.snd,continuous_snd⟩
def atEnd : Rect →L[ℝ] Line :=
  ContinuousMap.compCLM ℝ ℝ ⟨fun r => (r,stop one_pos),by fun_prop⟩
def atCoord (r : Coord) : Rect →L[ℝ] Arc 1 :=
  ContinuousMap.compCLM ℝ ℝ ⟨fun t => (r,t),by fun_prop⟩
def rMap : Rect := ⟨fun p => p.1.val,by fun_prop⟩

@[simp] theorem along_apply (g : Arc 1) (p : Patch) : along g p = g p.2 := rfl
@[simp] theorem atEnd_apply (U : Rect) (r : Coord) : atEnd U r = U (r,stop one_pos) := rfl
@[simp] theorem atCoord_apply (r : Coord) (U : Rect) (t : Time) : atCoord r U t = U (r,t) := rfl
@[simp] theorem rMap_apply (p : Patch) : rMap p = p.1.val := rfl

def residual (p : Arc 1 × Rect) :=
  p.2 + (1/2:ℝ) • (p.2*p.2) - rMap * J (along p.1 * (1+p.2))

theorem regular_residual : ContDiff ℝ ω residual := by unfold residual; fun_prop

theorem residual_id :
    fderiv ℝ (fun U => residual (0,U)) 0 = ContinuousLinearMap.id ℝ Rect := by
  have h := hasFDerivAt_id (𝕜:=ℝ) (0:Rect)
  have hf := h.add ((h.mul h).const_smul (1/2:ℝ))
  simp only [residual,map_zero,zero_mul,mul_zero,sub_zero]
  erw [hf.fderiv]
  ext; simp

theorem normalized_exists :
    ∃ V : Arc 1 → Rect, V 0 = 1 ∧ AnalyticAt ℝ V 0 ∧
      ∀ᶠ g in 𝓝 0, ∀ p : Patch, V g p ^ 2 = 1 + 2*p.1.val * J (along g * V g) p := by
  obtain ⟨H,ha,h₀,he⟩ := implicitAnalytic (p:=0) (x:=0) regular_residual.contDiffAt
    (by rw [residual_id]; exact Function.bijective_id)
  refine ⟨fun g => 1+H g,by simp [h₀],analyticAt_const.add ha,?_⟩
  filter_upwards [he] with g hg
  intro p
  have hv := DFunLike.congr_fun hg p
  simp only [residual,ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.sub_apply,
    ContinuousMap.smul_apply,smul_eq_mul,map_zero,zero_mul,smul_zero,add_zero,
    ContinuousMap.zero_apply,rMap_apply] at hv
  rw [ContinuousMap.add_apply,ContinuousMap.one_apply]
  linarith

def V := normalized_exists.choose
@[simp] theorem V_zero : V 0 = 1 := normalized_exists.choose_spec.1
theorem V_analytic : AnalyticAt ℝ V 0 := normalized_exists.choose_spec.2.1

structure Valid (g : Arc 1) : Prop where
  reg : AnalyticAt ℝ V g
  pos : ∀ p, 1/2 < V g p
  eq : ∀ p : Patch, V g p ^ 2 = 1 + 2*p.1.val * J (along g * V g) p

theorem valid_near : ∀ᶠ g in 𝓝 (0:Arc 1), Valid g := by
  have hh := V_analytic.continuousAt.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [V_analytic.eventually_analyticAt,hh,normalized_exists.choose_spec.2.2]
    with g ha hn he
  refine ⟨ha,fun p => ?_,he⟩
  rw [dist_eq_norm,V_zero] at hn
  have ht := (V g - 1).norm_coe_le_norm p |>.trans_lt hn
  rw [ContinuousMap.sub_apply,ContinuousMap.one_apply,Real.norm_eq_abs,abs_lt] at ht
  linarith [ht.1]

theorem valid_zero : Valid 0 := valid_near.self_of_nhds

def W (g : Arc 1) := w * V g
def K (g : Arc 1) := atEnd (J (along g * V g))

variable {g : Arc 1}

theorem Valid.V_pos (h : Valid g) (p : Patch) : 0 < V g p :=
  (by norm_num : (0:ℝ) < 1/2).trans (h.pos p)

theorem Valid.V_start (h : Valid g) (r : Coord) : V g (r,start one_pos) = 1 := by
  have he := h.eq (r,start one_pos)
  have hz (U : Rect) : J U (r,start one_pos) = 0 := by
    change integral U (r,start one_pos) / _ = _
    rw [integral,prim_start,zero_div]
  rw [hz,mul_zero,add_zero] at he
  nlinarith [h.V_pos (r,start one_pos)]

theorem Valid.V_center (h : Valid g) (t : Time) : V g (zero,t) = 1 := by
  have he := h.eq (zero,t)
  simp only [show zero.val = 0 from rfl,mul_zero,zero_mul,add_zero] at he
  exact (sq_eq_one_iff.mp he).resolve_right (by
    have hp := h.V_pos (zero,t)
    linarith)

theorem Valid.W_sq (h : Valid g) (r : Coord) (t : Time) :
    W g (r,t) ^ 2 = 1 - (1-t.val)^2*r.val^2 +
      2*r.val*prim one_pos (g * atCoord r (W g)) t := by
  have he : (w*(along g*V g)).curry r = g * atCoord r (W g) := by
    ext; simp [W]; ring
  have hu := J_eq (along g * V g) (r,t)
  rw [integral,he] at hu
  rw [W,ContinuousMap.mul_apply,mul_pow,h.eq,mul_add,mul_one,
    mul_left_comm (w _ ^ 2),hu,w_sq]
  rfl

theorem Valid.end_sq (h : Valid g) (r : Coord) :
    V g (r,stop one_pos) ^ 2 = 1 + 2*r.val*K g r := h.eq _

theorem K_reg (h : Valid g) : AnalyticAt ℝ K g :=
  (atEnd.analyticAt _).comp ((J.analyticAt _).comp ((along.analyticAt _).mul h.reg))

theorem K_total (g : Arc 1) (r : Coord) :
    K g r = total one_pos (g * atCoord r (W g)) := by
  rw [K,atEnd_apply,J_stop]
  congr 1
  ext
  simp [W]
  ring

theorem Valid.K_center (h : Valid g) : K g zero = total one_pos g := by
  rw [K_total]
  congr 1
  ext; simp [W,h.V_center]

end AbelChebyshev.Inward
end
