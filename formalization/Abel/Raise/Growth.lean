module

public import Abel.Raise.Outer
public import Abel.Limit.Sequence

/-!
# Growth of the order at the positive end

The fixed old observations survive. No new positive zero is inserted
in this step. Alternating this construction with finite insertion gives
the input to the convergent sequence of stages.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Raise
open Global Intercept Inward Pulse Short

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {K : Set ℂ} {S : Sites} {O : Line → Y} {m n : ℕ} {G : Args Y m → Coeff}

def response (hK : Region K) (h : Chart K S n O G) (hm : 5 ≤ m)
    (T : Tail G) (u : Controls m) (hu : u = solve m n (row m (arc (G 0))) T.strength) :
    Response n G T.strength u := by
  let B := h.expansion
  let V := flat h.family.plot m n u.2
  have hn : m ≤ n := by have := h.le; omega
  exact ⟨inner B T V,inner_smooth B T V hm,inner_base B T V hm hn,
    inner_eq B T V hK h.family hm hn,
    fun _ hx => middle B T hK h.family hm hn h.leading hx hu,
    far B T hK h.family hm hn h.leading u⟩

theorem step (hK : Region K) (h : Chart K S n O G) (hm : 5 ≤ m)
    (l : ℕ) (hl : l+2 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∃ Q : Stage K S (m+1), Close K l ε Q.base (G 0) := by
  let T := Short.tail h.family
  let u := solve m n (row m (arc (G 0))) T.strength
  exact (response hK h hm T u rfl).extend_stage hK h hm T.strength_pos.ne' rfl hl he

attribute [local instance] Stage.add Stage.mod Stage.complete

theorem growth : Growth := by
  intro K S m hK hm P
  exact step hK P.chart hm

end AbelChebyshev.Raise
end
