module

public import Abel.Inward.Range
public import Abel.Finite.Jets

/-!
# A reduced, compact comparison for the two inward halves

Both comparisons are left minus right in signed amplitude. The
reduced comparison also tests the order at the zero initial value.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Inward
open Arc

def L (t : Time) : Coord := ⟨t.val-1,by constructor <;> linarith [t.property.1,t.property.2]⟩
def R (t : Time) : Coord := ⟨1-t.val,by constructor <;> linarith [t.property.1,t.property.2]⟩
def left : Line →L[ℝ] Arc 1 := -ContinuousMap.compCLM ℝ ℝ ⟨L,by unfold L; fun_prop⟩
def right : Line →L[ℝ] Arc 1 := ContinuousMap.compCLM ℝ ℝ ⟨R,by unfold R; fun_prop⟩

@[simp] theorem left_apply (β : Line) (t : Time) : left β t = -β (L t) := rfl
@[simp] theorem right_apply (β : Line) (t : Time) : right β t = β (R t) := rfl

structure Small (β : Line) : Prop where
  l : Valid (left β)
  r : Valid (right β)

theorem small_near : ∀ᶠ β in 𝓝 (0:Line), Small β := by
  have hl : Tendsto left (𝓝 (0:Line)) (𝓝 0) := by simpa using left.continuous.tendsto 0
  have hr : Tendsto right (𝓝 (0:Line)) (𝓝 0) := by simpa using right.continuous.tendsto 0
  exact (hl.eventually valid_near).and (hr.eventually valid_near) |>.mono fun _ h => ⟨h.1,h.2⟩

theorem small_zero : Small 0 := small_near.self_of_nhds

/-- Compact comparison on the closed signed interval. -/
def contrast (β : Line) := K (right β) - K (left β)
def difference (β : Line) (r : Coord) := output (left β) r - output (right β) r
def gap (β : Line) := terminal (left β) - terminal (right β)
def D (β : Line) (h : ℝ) := difference β (rim h)
def denominator (β : Line) (r : Coord) :=
  V (left β) (r,stop one_pos) * V (right β) (r,stop one_pos) *
    (V (left β) (r,stop one_pos) + V (right β) (r,stop one_pos))

variable {β : Line} {h : ℝ}

theorem Small.contrast_reg (hβ : Small β) : AnalyticAt ℝ contrast β :=
  ((K_reg hβ.r).comp (right.analyticAt _)).sub ((K_reg hβ.l).comp (left.analyticAt _))

theorem Small.contrast_zero (hβ : Small β) :
    contrast β zero = total one_pos (right β) - total one_pos (left β) := by
  rw [contrast,ContinuousMap.sub_apply,hβ.r.K_center,hβ.l.K_center]

theorem Small.gap_reg (hβ : Small β) (x : ℝ) :
    ContDiffAt ℝ ω (Function.uncurry gap) (β,x) :=
  ((hβ.l.terminal_reg x).comp (f:=fun v : Line × ℝ => (left v.1,v.2)) (β,x)
    (by fun_prop)).sub
  ((hβ.r.terminal_reg x).comp (f:=fun v : Line × ℝ => (right v.1,v.2)) (β,x)
    (by fun_prop))

theorem Small.analytic (hβ : Small β) (x : ℝ) : AnalyticAt ℝ (gap β) x :=
  regular_slice (hβ.gap_reg x)

theorem Small.den_pos (hβ : Small β) (r : Coord) : 0 < denominator β r :=
  mul_pos (mul_pos (hβ.l.V_pos _) (hβ.r.V_pos _)) (add_pos (hβ.l.V_pos _) (hβ.r.V_pos _))

theorem Small.compare (hβ : Small β) (r : Coord) :
    difference β r = 2*r.val^2 * contrast β r / denominator β r := by
  have hp := hβ.l.V_pos (r,stop one_pos)
  have hq := hβ.r.V_pos (r,stop one_pos)
  rw [difference,output,output,contrast,ContinuousMap.sub_apply,div_sub_div _ _ hp.ne' hq.ne',
    div_eq_div_iff (mul_pos hp hq).ne' (hβ.den_pos _).ne',denominator]
  linear_combination r.val * V (left β) (r,stop one_pos) * V (right β) (r,stop one_pos) *
    (hβ.r.end_sq r - hβ.l.end_sq r)

theorem Small.difference_zero (hβ : Small β) (r : Coord) :
    difference β r = 0 ↔ r = zero ∨ contrast β r = 0 := by
  rw [hβ.compare,div_eq_zero_iff]
  simp only [(hβ.den_pos _).ne',or_false,mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),
    show (2:ℝ) ≠ 0 by norm_num,false_or]
  exact or_congr_left' (fun _ => show r.val = 0 ↔ r = zero from ⟨fun e => Subtype.ext e,fun e => e ▸ rfl⟩)

theorem Small.difference_pos (hβ : Small β) {r : Coord} (hr : r ≠ zero)
    (hp : 0 < contrast β r) : 0 < difference β r := by
  have h : r.val ≠ 0 := fun h => hr (Subtype.ext h)
  rw [hβ.compare]
  exact div_pos (mul_pos (mul_pos two_pos (sq_pos_of_ne_zero h)) hp) (hβ.den_pos _)

theorem Small.gap_eq (hβ : Small β) (x : ℝ) : gap β x = difference β (coord x) := by
  rw [gap,Pi.sub_apply,difference,hβ.l.output_eq,hβ.r.output_eq]

theorem Small.gap_zero (hβ : Small β) (x : ℝ) :
    gap β x = 0 ↔ x = 0 ∨ contrast β (coord x) = 0 := by
  rw [hβ.gap_eq,hβ.difference_zero,← coord_zero,coord_inj.eq_iff]

theorem Small.D_eq (hβ : Small β) (hh : 0 < h) : D β h = gap β (1/h) := by
  rw [D,rim_eq hh,hβ.gap_eq]

theorem Small.range_incl (hβ : Small β) (ha : 0 < contrast β low) (hb : contrast β high = 0) :
    Set.range (terminal (left β)) ⊆ Set.range (terminal (right β)) := by
  have hl := sub_pos.mp (hβ.difference_pos (r:=low)
    (fun e => by have := congrArg Subtype.val e; norm_num [low,zero] at this) ha)
  have hr := sub_eq_zero.mp ((hβ.difference_zero high).mpr (.inr hb))
  rw [hβ.l.range,hβ.r.range]
  exact Ioo_subset_Ioo hl.le hr.le

end AbelChebyshev.Inward
end
