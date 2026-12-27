module

public import Abel.Short.Movement

/-!
# The rescaled correction to the actual inward difference
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Short
open Arc Inward Intercept Global Pulse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : E → Coeff} {K : Set ℂ} {m n : ℕ} {x e a : ℝ}

theorem local_control (hK : Region K) (hg : Matched K n G 0) (hm : 5 ≤ m) (hn : m ≤ n)
    (e a x : ℝ) :
    ∀ᶠ v : Input E in 𝓝 (source e a x), 0 < scale v.1 →
      localized K (scale v.1) ∧ Inward.Small (arc (G v.1.2.1)) ∧
      Inward.Small (arc (changed m n G v.1)) := by
  let p := source (E:=E) e a x
  let L := {v : Input E | 0 < scale v.1}
  apply (eventually_nhdsWithin_iff (s:=L)).mp
  have hρ : Tendsto (fun v : Input E => scale v.1) (𝓝[L] p) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin⟩
    have ht : ContinuousAt (fun v : Input E => scale v.1) p := by unfold scale; fun_prop
    simpa only [p,source,scale,zero_mul] using! ht.continuousWithinAt.tendsto (s:=L)
  have hq : Tendsto (fun v : Input E => v.1.2.1) (𝓝[L] p) (𝓝 0) :=
    (show ContinuousAt (fun v : Input E => v.1.2.1) p by fun_prop).continuousWithinAt.tendsto
  have he : Tendsto (fun v : Input E => v.1.2.2.1) (𝓝[L] p) (𝓝 e) :=
    (show ContinuousAt (fun v : Input E => v.1.2.2.1) p by fun_prop).continuousWithinAt.tendsto
  have hb := hg.plot.reg.continuousAt.tendsto.comp hq
  have hd := (mismatch_reg hg.plot n).continuousAt.tendsto.comp hq
  have hp := (hb.add (he.smul ((arc_small true hm hn).comp hρ))).add
    (hd.smul ((arc_small false hm hn).comp hρ))
  have ht : Tendsto (fun v : Input E => arc (changed m n G v.1)) (𝓝[L] p) (𝓝 (arc (G 0))) := by
    simpa only [changed,adjust,Function.comp_def,arc_add,arc_smul,smul_zero,add_zero] using! hp
  exact (hρ.eventually (localized_near hK)).and ((hb.eventually hg.tiny).and (ht.eventually hg.tiny))

theorem Tail.change (T : Tail G) (V : Outlet m n G e a x)
    (hK : Region K) (hg : Matched K n G 0) (hm : 5 ≤ m) (hn : m ≤ n) :
    ∀ᶠ v : Input E in 𝓝 (source e a x), (v.1.2.2.2 = 1 ∨ 0 < x) →
      0 < v.1.1 → 0 < scale v.1 → 0 < v.2 →
        Inward.D (arc (changed m n G v.1)) (v.1.1*v.2) =
          Inward.D (arc (G v.1.2.1)) (v.1.1*v.2) + v.1.1^(2*m)*T.amp V v := by
  have h₀ : ContinuousAt (fun v : Input E => (v,(0:ℝ))) (source e a x) := by fun_prop
  filter_upwards [local_control hK hg hm hn e a x,h₀.eventually (T.transport V),
    (insertPower_limit hm e a x).eventually (T.transport V),T.amp_eq V hm]
    with v hv ht hu he ha hs hρ hx
  obtain ⟨hl,hb,hc⟩ := hv hρ
  have h₁ := ht ha hs hx _ (reach_old hl hs hx hb m n)
  have h₂ := hu ha hs hx _ (reach_new hl hs hx hm hn hc)
  simp only [insertPower] at h₂
  rw [difference_eq hl hs hx hb hc,h₁,h₂]
  exact congrArg (_ + ·) he

end AbelChebyshev.Short
end
