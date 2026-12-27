module

public import Abel.Bounded.Origin

/-!
# Simultaneous matching of both outward maps
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Bounded
open Arc Smooth AbelChebyshev.Infinite AbelChebyshev.Initial

def tolerance := a/100
theorem tol_pos : 0 < tolerance := by unfold tolerance; exact div_pos a_pos (by norm_num)
theorem tol_lt : tolerance < a := by unfold tolerance; linarith [a_pos]

structure Pair where
  S : ℝ
  f : Profile
  g : Profile
  d : ℝ
  pos : 0 < S
  left : Entry d f
  right : Good g
  cf : Compact f
  cg : Compact g
  nf : Near 3 tolerance f 0
  ng : Near 3 tolerance g 0

theorem realize (n : ℕ) (l : Bool → ℕ → ℕ) (s : Bool → ℕ → ℝ) :
    ∃ P : Pair, analyticOrderAt (final P.g - target P.S P.f) 0 = ↑(n+2) ∧
      ListAt (target P.S P.f) l s P.g := by
  obtain ⟨d,f,hf,hn⟩ := initial n (half_pos (half_pos tol_pos))
  have h := (offset_tends n d f).eventually (shiftedFree hf (half_pos (half_pos tol_pos)))
  obtain ⟨δ,hδ,g,hg,hn',he⟩ := (eventually_mem_nhdsWithin.and h).exists
  have hm := offset_matches hf.data.1 he
  let p : Station (ends (ratio n δ) d f) 3 :=
    ⟨g,d,_,_,origin_reg n,hg,hm,fun _ => 1,fun _ => one_pos⟩
  have hs := ratio_pos n hδ
  obtain ⟨g',hc,hn'',hg',hu,hl⟩ :=
    p.prescribe (aim hf.data.1 hs) l s tol_pos tol_lt (hn'.triangle hn)
  have h₀ : origin n (slice g') = origin n (slice f) + (offset n d f δ).1 :=
    Eq.trans hu (congrArg Prod.fst he)
  refine ⟨⟨ratio n δ,f,g',d,hs,hf.data.1,hg',hf.data.2,hc,?_,hn''⟩,
    origin_order hf.data.1.good hg' hδ h₀,hl⟩
  exact hn.weaken le_rfl (by linarith [tol_pos])

end AbelChebyshev.Bounded
end
