module

public import Abel.Raise.Inputs

/-!
# Solving the mixed system at a positive scale

At scale zero the ordinary equations are the old coordinate projection.
On its zero slice the even rows are the full rank affine moment system.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Raise
open Global Intercept Smooth Inward Pulse

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {K : Set ℂ} {S : Sites} {O : Line → Y} {m n : ℕ} {G : Args Y m → Coeff}
  {u : Controls m} {A : ℝ} {r : ℝ → State Y m}

local notation "c₀" => row m (arc (G 0))

namespace Response
variable (H : Response n G A u)

def equations (O : Line → Y) (p : Exterior) (v : State Y m) : State Y m :=
  (O (augmented n G (p,v)),rows m (H.F (p.1,v)))

theorem eq_smooth (h : Chart K S n O G) :
    ContDiffAt ℝ 1 (Function.uncurry (H.equations O)) (0,0,u) := by
  have hc := (h.obs.reg _ h.family.tiny)
  have hv := augmented_reg h.family.plot n u
  have ha : ContDiffAt ℝ ω O (augmented n G (0,0,u)) := by rw [augmented_zero]; exact hc
  exact ((ha.comp (0,0,u) hv).of_le (by simp)).prodMk
    ((H.rows_smooth.of_le (m:=1) (by simp)).comp
      (f:=fun z : Exterior × State Y m => (z.1.1,z.2)) (0,0,u) (by fun_prop))

theorem fst_eq (h : Chart K S n O G) :
    ∀ᶠ v in 𝓝 ((0:Y),u), (H.equations O 0 v).1 = 0 + v.1 := by
  have hh : ContinuousAt (fun v : State Y m => (v.1,(0:Vec m))) (0,u) := by fun_prop
  filter_upwards [hh.eventually h.ordinary] with v hv
  simp only [equations,augmented_zero,zero_add]; exact hv

theorem initial (h : Chart K S n O G) (ha : A ≠ 0) (hu : u = solve m n c₀ A) :
    Root (H.equations O 0) (0,u) := by
  have hc : ContDiffAt ℝ 1 (H.equations O 0) (0,u) :=
    (H.eq_smooth h).comp (f:=fun v => (0,v)) (0,u) (by fun_prop)
  have he : (fun v => (H.equations O 0 (0,v)).2) =ᶠ[𝓝 u]
      (fun v => rows m (profile n c₀ A v)) := H.at_base
  have hh := he.self_of_nhds
  refine ⟨Prod.ext ((H.fst_eq h).self_of_nhds.trans (zero_add _)) (hh.trans ?_),hc,?_⟩
  · change rows m (profile n c₀ A u) = 0
    rw [hu,rows_zero ha]
  apply triangular hc (H.fst_eq h)
  rw [he.fderiv_eq]
  exact rows_rank ha _ _ _ _

theorem scaled_root [CompleteSpace Y] (h : Chart K S n O G) (hm : 5 ≤ m)
    (ha : A ≠ 0) (hu : u = solve m n c₀ A) :
    ∃ r : ℝ → State Y m, Tendsto r (𝓝[>] 0) (𝓝 (0,u)) ∧
      ∀ᶠ ρ in 𝓝[>] 0, Root (H.equations O (inputs m n ρ)) (r ρ) := by
  have hr := H.initial h ha hu
  obtain ⟨R,ht,hR⟩ := root_near (H.eq_smooth h) hr.zero hr.bij
  have hi := inputs_limit (n:=n) hm (by have := h.le; omega)
  exact ⟨R ∘ inputs m n,ht.comp hi,hi.eventually hR⟩

theorem actual_root (hK : Region K) (h : Chart K S n O G) (hm : 5 ≤ m)
    (hr : Tendsto r (𝓝[>] 0) (𝓝 (0,u)))
    (he : ∀ᶠ ρ in 𝓝[>] 0, Root (H.equations O (inputs m n ρ)) (r ρ)) :
    ∀ᶠ ρ in 𝓝[>] 0, Root (readings O (m+1) ∘ arc ∘ trial n G ρ 0) (r ρ) := by
  have hp := curve_ready hK h.family hm (by have := h.le; omega) hr
  filter_upwards [self_mem_nhdsWithin,he,hp,(locations hr).eventually H.blown.eventually_nhds]
    with ρ hρ he hp hb
  change 0 < ρ at hρ
  let d := fun i : Fin (m+1) => ρ^(2*m) / ρ^(2*i.val)
  let L := (ContinuousLinearMap.id ℝ Y).prodMap ((diagonal d).comp (pack m))
  have hd : Function.Bijective L :=
    Function.bijective_id.prodMap ((diagonal_bij (d:=d) (fun _ => by unfold d; positivity)).comp
      (pack_rank m))
  refine he.post L hd ?_
  have hc : ContinuousAt (fun v => (ρ,v)) (r ρ) := by fun_prop
  filter_upwards [hp,hc.eventually hb] with v hv hb
  change readings O (m+1) (curve n G (ρ,v)) =
    (O (augmented n G (inputs m n ρ,v)),diagonal d (pack m (rows m (H.F (ρ,v)))))
  rw [augmented_eq]
  exact Prod.ext rfl (physical_rows hv (hb hρ))

end Response
end AbelChebyshev.Raise
end
