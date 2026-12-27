module

public import Abel.Short.Outlet

/-!
# The principal response in the two scale limits

A small independent strength μ is admissible at every strictly positive
input. This identifies the derivatives of both outgoing constructions,
including the one that continues analytically to input zero.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Short
open Arc Inward Intercept Global Pulse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → Coeff} {m n : ℕ} {x e a : ℝ}

theorem base_exists (hn : m ≤ n) (G : E → Coeff) (e a : ℝ) (hx : 0 < x) :
    ∀ᶠ μ in 𝓝 (0:ℝ), ExistsOn one_pos
      (1/x,cubicPart 0 a,-damping m n G (0,0,e,a) μ) := by
  let d := fun μ => (1/x,cubicPart 0 a,-damping m n G (0,0,e,a) μ)
  have hd : Continuous d := by unfold d; simp only [damping_base hn]; fun_prop
  have hh : ExistsOn one_pos (d 0) := by simpa [d,damping_base hn] using plain_exists a hx
  exact (hd.tendsto 0).eventually hh.local_solution.2

namespace Outlet

theorem regular_input (V : Outlet m n G e a x) (hn : m ≤ n) (ha : a = 1 ∨ 0 < x) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (e,x), 0 < v.2 →
      V.V (source v.1 a v.2) =ᶠ[𝓝 0] direct m n G (0,0,v.1,a) v.2 := by
  have ht : ContinuousAt (fun z : (ℝ × ℝ) × ℝ => (source (E:=E) z.1.1 a z.1.2,z.2)) ((e,x),0) :=
    by unfold source; fun_prop
  have he := ht.eventually V.eq
  rw [nhds_prod_eq] at he
  filter_upwards [he.curry] with v hv hp
  filter_upwards [hv,base_exists hn G v.1 a hp] with μ hh hu
  exact hh ha hp hu

theorem inner (V : Outlet m n G e 1 x) (hn : m ≤ n) :
    ∀ᶠ v : ℝ × ℝ in 𝓝 (e,x), 0 < v.2 →
      deriv (fun μ => V.V (source v.1 1 v.2) μ ^ 2 / 2) 0 =
        v.1 * Raise.moment n (v.2^2) := by
  filter_upwards [V.regular_input hn (.inl rfl)] with v hv hp
  rw [← pulse_variation n v.1 hp]
  apply EventuallyEq.deriv_eq
  filter_upwards [hv hp] with μ hh
  simp [hh,direct,damping_base hn,-cubicPart_one]

theorem outer (V : Outlet m n G e 0 1) (hm : 5 ≤ m) (hn : m ≤ n) :
    deriv (fun μ => V.V (source e 0 1) μ ^ 2 / 2) 0 = 0 := by
  have hv := (V.regular_input hn (.inr one_pos)).self_of_nhds one_pos
  have he : (fun μ => V.V (source e 0 1) μ ^ 2 / 2) =ᶠ[𝓝 (0:ℝ)]
      fun _ => outgoing (plain 0) 0 1 ^ 2 / 2 := by
    filter_upwards [hv] with μ hh
    simp [hh,direct,damping_base hn,zero_pow (by omega : 2*m-1 ≠ 0)]
  rw [he.deriv_eq,deriv_const']

end Outlet
end AbelChebyshev.Short
end
