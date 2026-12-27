module

public import Abel.Unfold.Rank
public import Abel.Global.Regular

/-!
# Smooth normalized equations for a single new contact
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Unfold
open Global Inward Intercept Smooth

variable {m k : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {b : Args Y (m+k) → Line} {c ρ x : ℝ}

def coordSet (c ρ : ℝ) (q : Args Y m) (v : Vec k) : Args Y (m+k) :=
  (q.1,Fin.append q.2 (weight ρ (coeffs c v)))

def point (m : ℕ) (c ρ : ℝ) (v : Vec k) : Args Y (m+k) :=
  coordSet c ρ 0 v

omit [NormedSpace ℝ Y] in
theorem point_eq (m : ℕ) (c ρ : ℝ) (v : Vec k) :
    point (Y:=Y) m c ρ v = rescale ρ (0,raised m c v) := by
  refine Prod.ext rfl ?_
  ext i
  refine Fin.addCases (m:=m) (n:=k) (motive:=fun i =>
    (point (Y:=Y) m c ρ v).2 i = (rescale ρ ((0:Y),raised m c v)).2 i) ?_ ?_ i
  · intro j
    simp [point,coordSet,rescale,weight,raised]
  intro j
  simp only [point,coordSet,Fin.append_right,rescale,weight,raised,Fin.val_natAdd]
  rw [show 2*(m+k)-2*(m+j.val) = 2*k-2*j.val by omega]

theorem coordSet_reg (c ρ : ℝ) :
    ContDiff ℝ ω (Function.uncurry (coordSet (Y:=Y) (m:=m) (k:=k) c ρ)) := by
  refine contDiff_fst.fst.prodMk (contDiff_pi.mpr fun i => ?_)
  refine Fin.addCases (m:=m) (n:=k) (motive:=fun i =>
    ContDiff ℝ ω (fun z : Args Y m × Vec k => (coordSet c ρ z.1 z.2).2 i)) ?_ ?_ i
  · intro j
    simp only [coordSet,Fin.append_left]; fun_prop
  intro j
  simp only [coordSet,Fin.append_right,weight]
  exact contDiff_const.mul ((contDiff_pi.mp (coeffs_reg k c) j).comp contDiff_snd)

theorem point_reg (m : ℕ) (c : ℝ) :
    ContDiff ℝ ω (Function.uncurry (point (Y:=Y) (k:=k) m c)) := by
  refine contDiff_const.prodMk (contDiff_pi.mpr fun i => ?_)
  refine Fin.addCases (m:=m) (n:=k) (motive:=fun i =>
    ContDiff ℝ ω (fun z : ℝ × Vec k => (point (Y:=Y) m c z.1 z.2).2 i)) ?_ ?_ i
  · intro j
    simp only [point,coordSet,Fin.append_left]; exact contDiff_const
  intro j
  simp only [point,coordSet,Fin.append_right,weight]
  exact (contDiff_fst.pow _).mul ((contDiff_pi.mp (coeffs_reg k c) j).comp contDiff_snd)

theorem point_near (m : ℕ) (c : ℝ) :
    Tendsto (Function.uncurry (point (Y:=Y) (k:=k) m c)) (𝓝 (0,0)) (𝓝 0) := by
  have he : Function.uncurry (point (Y:=Y) (k:=k) m c) (0,0) = 0 := by
    simp only [Function.uncurry,point_eq,rescale_zero]; rfl
  exact he ▸ (point_reg m c).continuous.tendsto (0,0)

def inner (A : Expansion b) (z : ℝ × Vec k) (x : ℝ) :=
  A.near (z.1,0,raised m (row (m+k) (b 0)) z.2) x

def equations (A : Expansion b) (ρ : ℝ) (v : Vec k) := pin k (inner A (ρ,v)) 1

def args (Y : Type) [Zero Y] (m : ℕ) (c : ℝ) (z : (ℝ × Vec k) × ℝ) :
    (ℝ × Args Y (m+k)) × ℝ := ((z.1.1,0,raised m c z.1.2),z.2)

theorem args_reg (m k : ℕ) (c : ℝ) :
    ContDiff ℝ ∞ (args (k:=k) Y m c) :=
  (contDiff_fst.fst.prodMk (contDiff_const.prodMk
    (((raised_reg m k c).of_le (by simp)).comp contDiff_fst.snd))).prodMk contDiff_snd

variable (A : Expansion b)

theorem inner_reg (x : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (inner A)) ((0,0),x) :=
  (A.near_reg (raised m (row (m+k) (b 0)) 0) x).comp
    (f:=args Y m (row (m+k) (b 0))) ((0,0),x) (args_reg m k _).contDiffAt

theorem inner_eq (x : ℝ) :
    ∀ᶠ z : (ℝ × Vec k) × ℝ in 𝓝 ((0,0),x), 0 < z.1.1*z.2 →
      Inward.D (b (point m (row (m+k) (b 0)) z.1.1 z.1.2)) (z.1.1*z.2) =
        z.1.1^(2*(m+k)) * inner A z.1 z.2 := by
  have ht := (args_reg (Y:=Y) m k (row (m+k) (b 0))).continuous.tendsto ((0,0),x)
  simp_rw [point_eq]
  exact ht.eventually (A.near_eq _ _)

theorem inner_zero (v : Vec k) : inner A (0,v) = model m (row (m+k) (b 0)) v := by
  ext x
  rw [inner,Global.Expansion.near_zero,model_eq]

theorem eqns_reg : ContDiffAt ℝ 1 (Function.uncurry (equations A)) (0,0) :=
  (smooth_pin (inner_reg A 1) k).of_le (by simp)

theorem solution :
    ∃ v : ℝ → Vec k, Tendsto v (𝓝 0) (𝓝 0) ∧
      ∀ᶠ ρ in 𝓝 0, Root (equations A ρ) (v ρ) := by
  have he : equations A 0 = matrix m k := funext fun v => by
    rw [equations,inner_zero,model_pin]
  refine root_near (eqns_reg A) (by rw [he,map_zero]) ?_
  rw [show equations A 0 = (fun v : Vec k => pin k (model m (row (m+k) (b 0)) v) 1) from
    funext fun v => by rw [equations,inner_zero]]
  exact model_rank _ _ _

include A in
theorem far_region {v : ℝ → Vec k} (hv : Tendsto v (𝓝[>] 0) (𝓝 0))
    (hc : row (m+k) (b 0) ≠ 0) :
    ClearFar (𝓝[>] 0) (fun ρ => b (point m (row (m+k) (b 0)) ρ (v ρ))) id := by
  let c := row (m+k) (b 0)
  have h := A.far_reg (raised m c 0)
  have hn : A.far (0,0,raised m c 0) 0 ≠ 0 := by rw [A.far_zero]; exact hc
  have ht : Tendsto (fun z : ℝ × ℝ × ℝ => ((z.2.1,(0:Y),raised m c (v z.1)),z.2.2))
      (𝓝[>] 0 ×ˢ 𝓝 (0,0)) (𝓝 ((0,0,raised m c 0),0)) :=
    (((continuous_fst.tendsto _).comp tendsto_snd).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (((raised_reg m k c).continuous.tendsto _).comp
        (hv.comp tendsto_fst)))).prodMk_nhds ((continuous_snd.tendsto _).comp tendsto_snd)
  filter_upwards [ht.eventually (h.continuousAt.eventually_ne hn),
    ht.eventually (A.far_eq _)] with z hz he ht hr
  change z.1 = z.2.1*z.2.2 at hr
  change Inward.D (b (point m c z.1 (v z.1))) z.2.1 ≠ 0
  rw [point_eq,show rescale z.1 ((0:Y),raised m c (v z.1)) =
    rescale (z.2.1*z.2.2) (0,raised m c (v z.1)) from congrArg (fun u => rescale u _) hr,he ht]
  exact mul_ne_zero (pow_ne_zero _ ht.ne') hz

end AbelChebyshev.Unfold
end
