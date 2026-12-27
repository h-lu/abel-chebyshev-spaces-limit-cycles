module

public import Abel.Raise.Inner

/-!
# The complementary regime s=h and a=ρ/h near zero

At the center the extra response vanishes. The normalized difference
therefore retains the leading nonzero coefficient of the old stage.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Raise
open Global Intercept Inward Pulse Short

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {K : Set ℂ} {m n : ℕ} {G : Args Y m → Coeff}
  {u : Controls m} {e : ℝ}

def outerInput (w : Variables Y m × ℝ) : Input (Args Y m) :=
  ((w.1.1,point (w.1.1*w.2) w.1.2,w.1.2.2.2,w.2),1)

theorem outer_reg : ContDiff ℝ ∞ (outerInput (Y:=Y) (m:=m)) := by
  have hh := (point_reg (Y:=Y) (m:=m)).of_le (m:=∞) (by simp)
  exact (contDiff_fst.fst.prodMk
    ((hh.comp (f:=fun z : Variables Y m × ℝ => (z.1.1*z.2,z.1.2)) (by fun_prop)).prodMk
      (contDiff_fst.snd.snd.snd.prodMk contDiff_snd))).prodMk contDiff_const

omit [NormedSpace ℝ Y] in
@[simp] theorem outer_at (u : Controls m) :
    outerInput ((0,(0:Y),u),0) = source u.2 0 1 := by
  simp [outerInput,point,source]

variable (B : Expansion (arc ∘ G)) (T : Tail G)

def outer (V : Outlet m n G e 0 1) (v : Variables Y m) (a : ℝ) :=
  B.far (old v) a + T.amp V (outerInput (v,a))

local notation "c₀" => row m (arc (G 0))
variable (V : Outlet m n G u.2 0 1)

theorem outer_smooth (hm : 5 ≤ m) :
    ContDiffAt ℝ ∞ (Function.uncurry (outer B T V)) ((0,0,u),0) := by
  have hv := T.amp_reg V hm
  rw [← outer_at u] at hv
  exact ((B.far_reg u.1).comp
    (f:=fun z : Variables Y m × ℝ => (old z.1,z.2)) ((0,0,u),0) old_reg.contDiffAt).add
      (hv.comp _ outer_reg.contDiffAt)

theorem outer_value (hm : 5 ≤ m) (hn : m ≤ n) : outer B T V (0,0,u) 0 = c₀ := by
  rw [outer,outer_at,T.amp_outer V hm hn,add_zero]
  exact B.far_zero u.1

theorem outer_eq (hK : Region K) (hg : Matched K n G 0) (hm : 5 ≤ m) (hn : m ≤ n) :
    ∀ᶠ w : Variables Y m × ℝ in 𝓝 ((0,0,u),0), 0 < w.1.1 → 0 < w.2 →
      Inward.D (curve n G (w.1.1*w.2,w.1.2)) w.1.1 = w.1.1^(2*m)*outer B T V w.1 w.2 := by
  have ht := (outer_reg (Y:=Y) (m:=m)).continuous.tendsto ((0,0,u),0)
  rw [outer_at] at ht
  filter_upwards [ht.eventually (T.change V hK hg hm hn),
    ((old_reg (Y:=Y) (m:=m)).continuous.tendsto ((0,0,u),0)).eventually (B.far_eq u.1)]
    with w hv hb hs ha
  have hh := hv (.inr one_pos) hs (mul_pos hs ha) one_pos
  rw [show (outerInput w).1.1*(outerInput w).2 = w.1.1 from mul_one _] at hh
  refine hh.trans ?_
  rw [outer,mul_add]
  exact congrArg (· + _) (hb hs)

include B T in
theorem far (hK : Region K) (hg : Matched K n G 0) (hm : 5 ≤ m) (hn : m ≤ n)
    (hc : c₀ ≠ 0) (u : Controls m) :
    ∀ᶠ w : Variables Y m × ℝ in 𝓝 ((0,0,u),0), 0 < w.1.1 → 0 < w.2 →
      Inward.D (curve n G (w.1.1*w.2,w.1.2)) w.1.1 ≠ 0 := by
  let W := ordinary hg.plot hn u.2 0 one_pos
  have hh : outer B T W (0,0,u) 0 ≠ 0 := (outer_value B T W hm hn).trans_ne hc
  filter_upwards [(outer_smooth B T W hm).continuousAt.eventually_ne hh,
    outer_eq B T W hK hg hm hn] with w hv he hp hx
  rw [he hp hx]
  exact mul_ne_zero (pow_ne_zero _ hp.ne') hv

end AbelChebyshev.Raise
end
