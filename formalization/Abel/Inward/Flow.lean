module

public import Abel.Inward.Coordinate
public import Abel.Segment
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Verification of the compactified solution and terminal amplitude
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Inward
open Arc

def cubic : Arc 1 := ⟨fun t => t.val-1,by fun_prop⟩
def terminal (g : Arc 1) := endpoint cubic (-g)
def output (g : Arc 1) (r : Coord) := r.val / V g (r,stop one_pos)

variable {g : Arc 1} {r : Coord}

theorem w_pos (hr : Inside r) (t : Time) : 0 < w (r,t) := by
  have h := inside_iff.mp hr
  have hh := w_mono r (u:=start one_pos) (t:=t) t.property.1
  apply lt_of_lt_of_le _ hh
  exact Real.sqrt_pos.mpr (by simpa [start] using h)

theorem Valid.W_pos (hg : Valid g) (hr : Inside r) (t : Time) : 0 < W g (r,t) :=
  mul_pos (w_pos hr t) (hg.V_pos _)

theorem Valid.W_start (hg : Valid g) (r : Coord) :
    W g (r,start one_pos) = Real.sqrt (1-r.val^2) := by
  rw [W,ContinuousMap.mul_apply,hg.V_start,mul_one]
  simp [w,start]

theorem Valid.W_deriv (hg : Valid g) (hr : Inside r) (t : ℝ) (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (extend one_pos (atCoord r (W g)))
      ((2*(1-t)*r.val^2 + 2*r.val*g ⟨t,ht⟩*W g (r,⟨t,ht⟩))/(2*W g (r,⟨t,ht⟩)))
      (Icc 0 1) t := by
  let f := fun y : ℝ => 1 - (1-y)^2*r.val^2 + 2*r.val *
    extend one_pos (prim one_pos (g * atCoord r (W g))) y
  have he (y : ℝ) (hy : y ∈ Icc 0 1) : f y = W g (r,⟨y,hy⟩)^2 := by
    unfold f
    rw [extend_at _ _ hy,hg.W_sq]
  have hd : HasDerivAt (fun y : ℝ => 1-(1-y)^2*r.val^2) (2*(1-t)*r.val^2) t := by
    convert! (((((hasDerivAt_id' t).const_sub 1).pow 2).mul_const (r.val^2)).const_sub 1) using 1
    simp
  have hi := D_prim one_pos (g * atCoord r (W g)) t ht
  rw [extend_at _ _ ht,ContinuousMap.mul_apply,atCoord_apply] at hi
  have hf : HasDerivWithinAt f (2*(1-t)*r.val^2 + 2*r.val*(g ⟨t,ht⟩*W g (r,⟨t,ht⟩)))
      (Icc 0 1) t := hd.hasDerivWithinAt.add (hi.const_mul _)
  have hu := hf.sqrt (by rw [he t ht]; exact pow_ne_zero _ (hg.W_pos hr _).ne')
  rw [he t ht,Real.sqrt_sq (hg.W_pos hr _).le,← mul_assoc (2*r.val)] at hu
  apply hu.congr
  · intro y hy
    rw [extend_at _ _ hy,atCoord_apply,he y hy,Real.sqrt_sq (hg.W_pos hr _).le]
  · rw [extend_at _ _ ht,atCoord_apply,he t ht,Real.sqrt_sq (hg.W_pos hr _).le]

theorem Valid.trajectory (hg : Valid g) (hr : Inside r) :
    ∃ X, IVP one_pos cubic (-g) (amp r) X ∧
      ∀ t : Time, X t = r.val/W g (r,t) := by
  let X : Arc 1 := ⟨fun t => r.val/W g (r,t),
    continuous_const.div (W g |>.continuous |>.comp (by fun_prop)) (fun t => (hg.W_pos hr t).ne')⟩
  refine ⟨X,⟨?_,fun t ht => ?_⟩,fun _ => rfl⟩
  · change r.val / W g (r,_) = amp r
    rw [hg.W_start,amp]
  have hd := (hasDerivWithinAt_const t (Icc 0 1) r.val).div (hg.W_deriv hr t ht)
    (by rw [extend_at _ _ ht,atCoord_apply]; exact (hg.W_pos hr _).ne')
  rw [extend_at _ _ ht,atCoord_apply] at hd
  have he : EqOn (extend one_pos X)
      ((fun _ => r.val)/extend one_pos (atCoord r (W g))) (Icc 0 1) := by
    intro y hy
    rw [extend_at _ _ hy,Pi.div_apply,extend_at _ _ hy]; rfl
  convert! hd.congr (fun _ h => he h) (he ht) using 1
  rw [extend_at _ _ ht]
  simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,ContinuousMap.neg_apply,
    ContinuousMap.pow_apply,cubic,X,ContinuousMap.coe_mk]
  have hp := hg.W_pos hr ⟨t,ht⟩
  field_simp
  ring

theorem Valid.existsOn (hg : Valid g) (x : ℝ) :
    ExistsOn one_pos (x,cubic,-g) := by
  obtain ⟨X,hX,_⟩ := hg.trajectory (inside_coord x)
  rw [amp_coord] at hX
  exact ⟨X,hX⟩

theorem Valid.flow_at (hg : Valid g) (x : ℝ) (t : Time) :
    flow one_pos (x,cubic,-g) t = (coord x).val/W g (coord x,t) := by
  obtain ⟨X,hX,he⟩ := hg.trajectory (inside_coord x)
  rw [amp_coord] at hX
  rw [hX.flow_eq,he]

theorem Valid.output_eq (hg : Valid g) (x : ℝ) : terminal g x = output g (coord x) := by
  rw [terminal,endpoint,hg.flow_at,output,W,ContinuousMap.mul_apply,w_one,one_mul]

theorem Valid.output_cont (hg : Valid g) : Continuous (output g) :=
  (continuous_subtype_val.div ((atEnd (V g)).continuous) (fun _ => (hg.V_pos _).ne'))

theorem Valid.terminal_reg (hg : Valid g) (x : ℝ) :
    ContDiffAt ℝ ω (Function.uncurry terminal) (g,x) :=
  (endpoint_regular (hg.existsOn x)).comp (f:=fun v : Arc 1 × ℝ => (v.2,cubic,-v.1))
    (g,x) (by fun_prop)

theorem Valid.positive (hg : Valid g) (x : ℝ) : 0 < deriv (terminal g) x :=
  endpoint_pos (hg.existsOn x)

theorem Valid.mono (hg : Valid g) : StrictMono (terminal g) :=
  fun x y h => (hg.existsOn x).flow_ivp.strictMono (hg.existsOn y).flow_ivp h (stop one_pos)

end AbelChebyshev.Inward
end
