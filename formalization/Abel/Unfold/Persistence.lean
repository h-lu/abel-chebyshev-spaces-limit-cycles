module

public import Abel.Unfold.Scale

/-!
# Recovering the new order and excluding all other scaled zeros
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Unfold
open Global Inward Intercept Smooth

variable {m k : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {b : Args Y (m+k) → Line} (A : Expansion b)
local notation "c₀" => row (m+k) (b 0)

def test (b : Args Y (m+k) → Line) (ρ : ℝ) (v : Vec k) :=
  b (point m (row (m+k) (b 0)) ρ v)

def actual (b : Args Y (m+k) → Line) (ρ : ℝ) (v : Vec k) :=
  pin k (Inward.D (test b ρ v)) ρ

theorem blown :
    ∀ᶠ z : ℝ × Vec k in 𝓝 (0,0), 0 < z.1 →
      Blown (test b z.1 z.2) z.1 (z.1^(2*(m+k))) (inner A z) m := by
  have he := inner_eq A 0
  rw [nhds_prod_eq] at he
  have ht : ContinuousAt (fun z : ℝ × Vec k => (z,(0:ℝ))) (0,0) := by fun_prop
  have hf := (inner_reg A 0).of_le (m:=(↑(2*m):ℕ∞ω))
    ((show ∀ j : ℕ, (j:ℕ∞ω) ≤ ∞ from fun _ => by simp) _)
  have hfin : ∀ j : ℕ, (j:ℕ∞ω) ≠ ∞ := fun _ => by simp
  filter_upwards [he.curry,ht.eventually (hf.eventually (hfin _))] with z hz hd hp
  refine ⟨hp,pow_ne_zero _ hp.ne',hd.comp (f:=fun t => (z,t)) 0 (by fun_prop),?_⟩
  filter_upwards [hz.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t hv hh
  exact hv (mul_pos hp hh)

theorem at_one :
    ∀ᶠ z : ℝ × Vec k in 𝓝 (0,0), 0 < z.1 →
      (fun x => Inward.D (test b z.1 z.2) (z.1*x)) =ᶠ[𝓝 1]
        fun x => z.1^(2*(m+k)) * inner A z x := by
  have he := inner_eq A 1
  rw [nhds_prod_eq] at he
  filter_upwards [he.curry] with z hz hp
  filter_upwards [hz,lt_mem_nhds zero_lt_one] with x hx hh
  exact hx (mul_pos hp hh)

theorem actual_root :
    ∀ᶠ z : ℝ × Vec k in 𝓝 (0,0), 0 < z.1 → Root (equations A z.1) z.2 →
      Root (actual b z.1) z.2 := by
  filter_upwards [(at_one A).eventually_nhds] with z hz hp hr
  refine hr.post (diagonal (fun i => z.1^(2*(m+k))/z.1^i.val))
    (diagonal_bij (fun _ => by positivity)) ?_
  have ht : ContinuousAt (fun v => (z.1,v)) z.2 := by fun_prop
  filter_upwards [ht.eventually hz] with v hv
  exact diagonal_pin hp.ne' (hv hp) k

theorem actual_order (hc : c₀ ≠ 0) :
    ∀ᶠ z : ℝ × Vec k in 𝓝 (0,0), 0 < z.1 → Tiny (test b z.1 z.2) →
      Root (equations A z.1) z.2 →
      analyticOrderAt (Inward.D (test b z.1 z.2)) z.1 = k := by
  have h : Hit k (inner A (0,0)) 1 := by rw [inner_zero]; exact model_hit_one hc _ _
  filter_upwards [h.near (inner_reg A 1),at_one A] with z hz he hp ht hr
  exact (hit_iff (ht.analytic hp)).mp
    (hit_scaled hp.ne' (pow_ne_zero _ hp.ne') (he hp) (hz hr.zero))

theorem scaled_exclusion (hc : c₀ ≠ 0) {v : ℝ → Vec k}
    (hv : Tendsto v (𝓝[>] 0) (𝓝 0))
    (h₀ : ∀ᶠ ρ in 𝓝[>] 0, pin (2*m) (inner A (ρ,v ρ)) 0 = 0)
    (h₁ : ∀ᶠ ρ in 𝓝[>] 0, Root (equations A ρ) (v ρ))
    (x : ℝ) (hx : 0 ≤ x) :
    CheckAt (𝓝[>] 0) (fun ρ => test b ρ (v ρ)) id {1} x := by
  let u := fun ρ => (ρ,v ρ)
  let c := fun ρ : ℝ => ρ^(2*(m+k))
  have ht : Tendsto u (𝓝[>] 0) (𝓝 (0,0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hv
  have hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), 0 < ρ := self_mem_nhdsWithin
  have hd : ∀ᶠ ρ in 𝓝[>] 0, c ρ ≠ 0 := hp.mono fun _ h => pow_ne_zero _ h.ne'
  have he : ∀ᶠ z : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝 x, 0 < z.2 →
      Inward.D (test b z.1 (v z.1)) (z.1*z.2) = c z.1 * inner A (u z.1) z.2 := by
    have hh := (ht.comp (tendsto_fst (g:=𝓝 x))).prodMk_nhds tendsto_snd
    filter_upwards [hh.eventually (inner_eq A x),tendsto_fst.eventually hp] with z hz h hh
    exact hz (mul_pos h hh)
  rcases hx.eq_or_lt with h|h
  · subst x
    have hn : Hit (2*m) (inner A (0,0)) 0 := by rw [inner_zero]; exact model_hit_zero hc _ _
    exact CheckAt.hit ht (inner_reg A _) hn h₀ hd he (fun h => (lt_irrefl _ h).elim)
  by_cases h' : x = 1
  · subst x
    have hn : Hit k (inner A (0,0)) 1 := by rw [inner_zero]; exact model_hit_one hc _ _
    exact CheckAt.hit ht (inner_reg A _) hn (h₁.mono fun _ hr => hr.zero) hd he (by simp)
  have hn : inner A (0,0) x ≠ 0 := by rw [inner_zero]; exact model_nonzero hc _ _ h h'
  exact CheckAt.nonzero ht (inner_reg A x).continuousAt hn hd he

end AbelChebyshev.Unfold
end
