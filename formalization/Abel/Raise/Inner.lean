module

public import Abel.Raise.Trials
public import Abel.Short.Change

/-!
# Combining the old expansion and the short interval at s=ρ
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Raise
open Global Intercept Inward Pulse Short

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {K : Set ℂ} {S : Sites} {O : Line → Y} {m n : ℕ} {G : Args Y m → Coeff}
  {u : Controls m} {e x : ℝ}

def old (v : Variables Y m) : ℝ × Args Y m := (v.1,v.2.1,v.2.2.1)
def innerInput (w : Variables Y m × ℝ) : Input (Args Y m) :=
  ((w.1.1,point w.1.1 w.1.2,w.1.2.2.2,1),w.2)

theorem old_reg : ContDiff ℝ ∞ (fun z : Variables Y m × ℝ => (old z.1,z.2)) := by
  unfold old; fun_prop

theorem inner_reg : ContDiff ℝ ∞ (innerInput (Y:=Y) (m:=m)) :=
  (contDiff_fst.fst.prodMk
    ((point_reg.of_le (by simp) |>.comp contDiff_fst).prodMk
      (contDiff_fst.snd.snd.snd.prodMk contDiff_const))).prodMk contDiff_snd

omit [NormedSpace ℝ Y] in
@[simp] theorem inner_at (u : Controls m) (x : ℝ) :
    innerInput ((0,(0:Y),u),x) = source u.2 1 x := by
  simp [innerInput,point,source]

variable (B : Expansion (arc ∘ G)) (T : Tail G)

def inner (V : Outlet m n G e 1 x) (v : Variables Y m) (t : ℝ) :=
  B.near (old v) t + T.amp V (innerInput (v,t))

local notation "c₀" => row m (arc (G 0))
variable (V : Outlet m n G u.2 1 x)

theorem inner_smooth (hm : 5 ≤ m) :
    ContDiffAt ℝ ∞ (Function.uncurry (inner B T V)) ((0,0,u),x) := by
  have hv := T.amp_reg V hm
  rw [← inner_at u x] at hv
  exact ((B.near_reg u.1 x).comp
    (f:=fun z : Variables Y m × ℝ => (old z.1,z.2)) ((0,0,u),x) old_reg.contDiffAt).add
      (hv.comp _ inner_reg.contDiffAt)

theorem inner_model (hm : 5 ≤ m) (hn : m ≤ n) :
    ∀ᶠ z : Controls m × ℝ in 𝓝 (u,x), 0 < z.2 →
      inner B T V (0,0,z.1) z.2 = profile n c₀ T.strength z.1 z.2 := by
  have ht : ContinuousAt (fun z : Controls m × ℝ => (z.1.2,z.2)) (u,x) := by fun_prop
  filter_upwards [ht.eventually (T.amp_inner V hm hn)] with z hz hp
  rw [inner,inner_at,hz hp,profile_eq]
  exact congrArg (· + _) (B.near_zero z.1.1 z.2)

theorem inner_eq (hK : Region K) (hg : Matched K n G 0) (hm : 5 ≤ m) (hn : m ≤ n) :
    ∀ᶠ w : Variables Y m × ℝ in 𝓝 ((0,0,u),x), 0 < w.1.1 → 0 < w.2 →
      Inward.D (curve n G w.1) (w.1.1*w.2) = w.1.1^(2*m)*inner B T V w.1 w.2 := by
  have ht := (inner_reg (Y:=Y) (m:=m)).continuous.tendsto ((0,0,u),x)
  rw [inner_at] at ht
  filter_upwards [ht.eventually (T.change V hK hg hm hn),
    ((old_reg (Y:=Y) (m:=m)).continuous.tendsto ((0,0,u),x)).eventually (B.near_eq u.1 x)]
    with w hv hb hs hx
  have hh := hv (.inl rfl) hs (by simp only [scale,innerInput,mul_one]; exact hs) hx
  have he : changed m n G (innerInput w).1 = trial n G w.1.1 0 w.1.2 := by
    simp only [innerInput,changed,scale,mul_one,trial]
  rw [he] at hh
  refine hh.trans ?_
  rw [inner,mul_add]
  exact congrArg (· + _) (hb (mul_pos hs hx))

theorem inner_base (W : Outlet m n G u.2 1 0) (hm : 5 ≤ m) (hn : m ≤ n) :
    ∀ᶠ v in 𝓝 u, inner B T W (0,0,v) =ᶠ[𝓝[>] 0] profile n c₀ T.strength v := by
  have he := inner_model B T W hm hn
  rw [nhds_prod_eq] at he
  filter_upwards [he.curry] with v hv
  exact eventually_nhdsWithin_iff.mpr hv

include B in
theorem middle (hK : Region K) (hg : Matched K n G 0) (hm : 5 ≤ m) (hn : m ≤ n)
    (hc : c₀ ≠ 0) (hx : 0 < x) (hu : u = solve m n c₀ T.strength) :
    ∀ᶠ w : Variables Y m × ℝ in 𝓝 ((0,0,u),x), 0 < w.1.1 → 0 < w.2 →
      Inward.D (curve n G w.1) (w.1.1*w.2) ≠ 0 := by
  let W := ordinary hg.plot hn u.2 1 hx
  have hh : inner B T W (0,0,u) x ≠ 0 := by
    rw [(inner_model B T W hm hn).self_of_nhds hx]
    exact (congrArg (fun v => profile n c₀ T.strength v x) hu).trans_ne
      (profile_nonzero hc T.strength_pos.ne' m n hx)
  filter_upwards [(inner_smooth B T W hm).continuousAt.eventually_ne hh,
    inner_eq B T W hK hg hm hn] with w hv he hp hx
  rw [he hp hx]
  exact mul_ne_zero (pow_ne_zero _ hp.ne') hv

end AbelChebyshev.Raise
end
