module

public import Abel.Unfold.Persistence

/-!
# Keeping the analytic coordinates after creating a contact

At the chosen positive scale solve the ordinary jet equations a second
time, with arbitrary targets and with the lower even rows left free.
This system uses the actual, unnormalized analytic flow.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Unfold
open Global Inward Intercept Smooth

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {m k n : ℕ} {G : Args Y (m+k) → Coeff} {O : Line → Y} {β : Line}
  {ρ c : ℝ} {v : Vec k} {K : Set ℂ} {S : Sites}

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem read_lower {q : Args Y m} (he : readings O (m+k) β = coordSet c ρ q v) :
    readings O m β = q := by
  have hf := congrArg Prod.fst he
  refine Prod.ext hf (funext fun i => ?_)
  have h := congrFun (congrArg Prod.snd he) (Fin.castAdd k i)
  simp only [readings,coordSet,Fin.append_left,Fin.val_castAdd] at h
  exact h

omit [NormedSpace ℝ Y] in
theorem read_leading (hk : 0 < k) (hp : 0 < ρ)
    (he : readings O (m+k) β = point m c ρ v) (hn : coeffs c v ⟨0,hk⟩ ≠ 0) :
    row m β ≠ 0 := by
  have h := congrFun (congrArg Prod.snd he) (Fin.natAdd m ⟨0,hk⟩)
  simp only [readings,point,coordSet,Fin.append_right,Fin.val_natAdd,add_zero,weight] at h
  rw [h]
  exact mul_ne_zero (pow_ne_zero _ hp.ne') hn

def shuffle (q : Args (Y × Vec k) m) : Args Y m × Vec k := ((q.1.1,q.2),q.1.2)

local notation "c₀" => row (m+k) (arc (G 0))

theorem rechart [CompleteSpace Y] (h : Chart K S n O G) (hp : 0 < ρ)
    (hr : Root (actual (m:=m) (arc ∘ G) ρ) v)
    (hm : Matched K n G (point m c₀ ρ v))
    (ht : ∀ᶠ q in 𝓝 (point m c₀ ρ v), readings O (m+k) (arc (G q)) = q)
    (hw : Window (insert (ρ,k) S) (arc (G (point m c₀ ρ v))) 0)
    (hl : row m (arc (G (point m c₀ ρ v))) ≠ 0) :
    ∃ Q : Stage K (insert (ρ,k) S) m, Q.base = G (point m c₀ ρ v) := by
  let H := fun q : Args Y m => fun w : Vec k =>
    pin k (Inward.D (arc (G (coordSet c₀ ρ q w)))) ρ
  have hc : ContDiffAt ℝ ω (Function.uncurry H) (0,v) := by
    have hg := (coordSet_reg (Y:=Y) (m:=m) (k:=k) c₀ ρ).contDiffAt (x:=(0,v))
    have ha : ContDiffAt ℝ ω ((arc ∘ G) ∘ Function.uncurry (coordSet c₀ ρ)) ((0:Args Y m),v) :=
      hm.plot.reg.comp (f:=Function.uncurry (coordSet c₀ ρ)) (0,v) hg
    exact (pin_reg (hm.tiny.reg hp) k).comp (f:=(arc ∘ G) ∘ Function.uncurry (coordSet c₀ ρ)) (0,v) ha
  obtain ⟨R,hR,h₀,hq⟩ := solve_analytic hc hr.bij
  have he : H 0 v = 0 := hr.zero
  rw [he] at hq
  let T := Args (Y × Vec k) m
  let f := fun q : T => coordSet c₀ ρ (shuffle q).1 (R (shuffle q))
  have hf : ContDiffAt ℝ ω f 0 := by
    have hs : ContDiffAt ℝ ω (shuffle (Y:=Y) (m:=m) (k:=k)) 0 := by unfold shuffle; fun_prop
    have hu : ContDiffAt ℝ ω (R ∘ shuffle) (0:T) := hR.contDiffAt.comp (f:=shuffle) 0 hs
    exact (coordSet_reg c₀ ρ).contDiffAt.comp
      (f:=fun q : T => ((shuffle q).1,R (shuffle q))) 0 (hs.fst.prodMk hu)
  have h₁ : f 0 = point m c₀ ρ v := by
    change coordSet c₀ ρ 0 (R (0,0)) = _
    rw [h₀]; rfl
  have ht' := hf.continuousAt.tendsto
  rw [h₁] at ht'
  have ht₂ : Tendsto (shuffle (Y:=Y) (m:=m) (k:=k)) (𝓝 0) (𝓝 (0,0)) :=
    (show Continuous (shuffle (Y:=Y) (m:=m) (k:=k)) by unfold shuffle; fun_prop).tendsto _
  have hc' : Chart K (insert (ρ,k) S) n (Global.extend O ρ k) (G ∘ f) := by
    refine ⟨by have := h.le; omega,h.obs.extend hp k,hm.comp hf h₁,?_,
      by simpa only [Function.comp_apply,h₁],by simpa only [Function.comp_apply,h₁]⟩
    filter_upwards [ht'.eventually ht,ht₂.eventually hq] with q hh hj
    have hu : readings O m (arc (G (f q))) = (shuffle q).1 :=
      read_lower (q:=(shuffle q).1) (c:=c₀) (ρ:=ρ) (v:=R (shuffle q)) hh
    rw [zero_add] at hj
    have hu₁ := congrArg Prod.fst hu
    have hu₂ := congrArg Prod.snd hu
    exact Prod.ext (Prod.ext hu₁ hj) hu₂
  refine ⟨⟨_,_,_,_,hc'⟩,?_⟩
  exact congrArg G h₁

end AbelChebyshev.Unfold
end
