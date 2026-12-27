module

public import Abel.Raise.Rank

/-!
# From rescaled solutions to the end conditions

The germ at zero only has to agree with the rescaled solution on the
positive side. The two exclusion estimates concern, respectively,
strictly positive limiting ratios and a ratio tending to infinity.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Raise
open Global Intercept Smooth Inward Pulse

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {m n : ℕ} {G : Args Y m → Coeff} {A : ℝ} {u : Controls m}

abbrev Variables (Y : Type) (m : ℕ) := ℝ × State Y m

def curve (n : ℕ) (G : Args Y m → Coeff) (z : Variables Y m) :=
  arc (trial n G z.1 0 z.2)

local notation "c₀" => row m (arc (G 0))

structure Response (n : ℕ) (G : Args Y m → Coeff) (A : ℝ) (u : Controls m) where
  F : Variables Y m → ℝ → ℝ
  reg : ContDiffAt ℝ ∞ (Function.uncurry F) ((0,0,u),0)
  base : ∀ᶠ v in 𝓝 u, F (0,0,v) =ᶠ[𝓝[>] 0] profile n (row m (arc (G 0))) A v
  eq : ∀ᶠ z : Variables Y m × ℝ in 𝓝 ((0,0,u),0), 0 < z.1.1 → 0 < z.2 →
    Inward.D (curve n G z.1) (z.1.1*z.2) = z.1.1^(2*m) * F z.1 z.2
  middle : ∀ x : ℝ, 0 < x → ∀ᶠ z : Variables Y m × ℝ in 𝓝 ((0,0,u),x), 0 < z.1.1 →
    0 < z.2 → Inward.D (curve n G z.1) (z.1.1*z.2) ≠ 0
  far : ∀ᶠ z : Variables Y m × ℝ in 𝓝 ((0,0,u),0), 0 < z.1.1 → 0 < z.2 →
    Inward.D (curve n G (z.1.1*z.2,z.1.2)) z.1.1 ≠ 0

namespace Response
variable (H : Response n G A u)
include H

theorem reg_finite :
    ∀ᶠ z : Variables Y m in 𝓝 (0,0,u),
      ContDiffAt ℝ (↑(2*(m+1)):ℕ∞ω) (H.F z) 0 := by
  have ht : ContinuousAt (fun z : Variables Y m => (z,(0:ℝ))) (0,0,u) := by fun_prop
  have hn (j : ℕ) : (j:ℕ∞ω) ≠ ∞ := by simp
  have hf := contDiffAt_infty.mp H.reg (2*(m+1))
  filter_upwards [ht.eventually (hf.eventually (hn _))] with z hz
  exact hz.comp (f:=fun x => (z,x)) 0 (by fun_prop)

theorem at_base : ∀ᶠ v in 𝓝 u, rows m (H.F (0,0,v)) = rows m (profile n c₀ A v) := by
  have ht : ContinuousAt (fun v => ((0:ℝ),(0:Y),v)) u := by fun_prop
  filter_upwards [ht.eventually H.reg_finite,H.base] with v hv he
  have hh {j : ℕ} (hj : j ≤ 2*(m+1)) :=
    iter_right hv (contDiffAt_infty.mp (profile_smooth n c₀ A v) _) he hj
  refine Prod.ext (funext fun i => ?_) ?_
  · exact congrArg (· / ((2*i.val).factorial:ℝ)) (hh (j:=2*i.val) (by omega))
  exact congrArg (· / ((2*m).factorial:ℝ)) (hh (j:=2*m) (by omega))

theorem hit (hc : c₀ ≠ 0) (ha : A ≠ 0) (hu : u = solve m n c₀ A) :
    Hit (2*(m+1)) (H.F (0,0,u)) 0 := by
  subst u
  have he {j : ℕ} (hj : j ≤ 2*(m+1)) := iter_right H.reg_finite.self_of_nhds
    (contDiffAt_infty.mp (profile_smooth n c₀ A _) _) H.base.self_of_nhds hj
  obtain ⟨hz,hn⟩ := profile_hit hc ha m n
  exact ⟨pin_zero.mpr fun j hj => (he hj.le).trans (pin_zero.mp hz j hj),
    (he le_rfl).symm ▸ hn⟩

theorem blown : ∀ᶠ z : Variables Y m in 𝓝 (0,0,u), 0 < z.1 →
    Blown (curve n G z) z.1 (z.1^(2*m)) (H.F z) (m+1) := by
  have he := H.eq
  rw [nhds_prod_eq] at he
  filter_upwards [H.reg_finite,he.curry] with z hz he hp
  refine ⟨hp,pow_ne_zero _ hp.ne',hz,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with x hx ht
  exact hx hp ht

theorem rows_smooth : ContDiffAt ℝ ∞ (fun z => rows m (H.F z)) (0,0,u) :=
  (contDiffAt_pi.mpr fun i : Fin m => (partial_d H.reg (2*i.val)).div_const ((2*i.val).factorial:ℝ)).prodMk
    ((partial_d H.reg (2*m)).div_const ((2*m).factorial:ℝ))

end Response
end AbelChebyshev.Raise
end
