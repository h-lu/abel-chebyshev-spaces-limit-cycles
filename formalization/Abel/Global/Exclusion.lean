module

public import Abel.Global.Contact

/-!
# Uniform exclusion in the three amplitude ranges

The new reciprocal scale is ρ. Cover h near zero by the bounded ratios
h/ρ and the complementary small ratios ρ/h. The remaining range is
handled with the compact stability of the old contacts.
-/
@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Global
open Inward Intercept

variable {ι : Type} {l : Filter ι} {β : Line} {b : ι → Line} {ρ : ι → ℝ}
    {S : Sites} {R : Set ℝ} {x : ℝ}

def CheckAt (l : Filter ι) (b : ι → Line) (ρ : ι → ℝ) (R : Set ℝ) (x : ℝ) :=
  ∀ᶠ z : ι × ℝ in l ×ˢ 𝓝 x, 0 < z.2 → Inward.D (b z.1) (ρ z.1*z.2) = 0 → z.2 ∈ R

def ClearFar (l : Filter ι) (b : ι → Line) (ρ : ι → ℝ) :=
  ∀ᶠ z : ι × ℝ × ℝ in l ×ˢ 𝓝 (0,0), 0 < z.2.1 → ρ z.1 = z.2.1*z.2.2 →
    Inward.D (b z.1) z.2.1 ≠ 0

theorem CheckAt.uniform (h : ∀ x, 0 ≤ x → CheckAt l b ρ R x) (B : ℝ) :
    ∀ᶠ i in l, ∀ y ∈ Ioc 0 B, Inward.D (b i) (ρ i*y) = 0 → y ∈ R := by
  have ht : ∀ᶠ z : ι × ℝ in l ×ˢ 𝓝ˢ (Icc (0:ℝ) B),
      0 < z.2 → Inward.D (b z.1) (ρ z.1*z.2) = 0 → z.2 ∈ R :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall fun y hy => h y hy.1
  filter_upwards [ht.curry] with i hi y hy
  exact hi.self_of_nhdsSet _ (Ioc_subset_Icc_self hy) hy.1

theorem ClearFar.combine (hf : ClearFar l b ρ) (hp : ∀ᶠ i in l, 0 < ρ i)
    (hn : ∀ x, 0 ≤ x → CheckAt l b ρ R x) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in l, ∀ h ∈ Ioo 0 d, Inward.D (b i) h = 0 →
      ∃ x ∈ R, 0 < x ∧ h = ρ i * x := by
  obtain ⟨U,hU,V,hV,hs⟩ := mem_prod_iff.mp hf
  obtain ⟨A,hA,B,hB,hv⟩ := mem_nhds_prod_iff.mp hV
  obtain ⟨a,d,ha,hd⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨c,r,hc,hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  refine ⟨d,ha.2,?_⟩
  filter_upwards [hU,hp,CheckAt.uniform hn (1/r)] with i hu hi he t ht hz
  have hh := ht.1
  have h₁ : 0 < t/ρ i := div_pos hh hi
  have h₂ : 0 < ρ i/t := div_pos hi hh
  have h₃ : t = ρ i * (t/ρ i) := (mul_div_cancel₀ t hi.ne').symm
  rcases le_or_gt (t/ρ i) (1/r) with h|h
  · exact ⟨_,he _ ⟨h₁,h⟩ (h₃ ▸ hz),h₁,h₃⟩
  have hlt : ρ i/t < r := by
    rw [div_lt_iff₀ hh]
    rw [div_lt_div_iff₀ hc.2 hi] at h
    linarith
  have h₄ := hs (a:=(i,t,ρ i/t)) ⟨hu,hv ⟨hd ⟨ha.1.trans hh,ht.2⟩,hr ⟨hc.1.trans h₂,hlt⟩⟩⟩
  exact (h₄ hh (mul_div_cancel₀ _ hh.ne').symm hz).elim

theorem Window.global (w : Window S β 0) (hs : S.Finite)
    (ht : Tendsto b l (𝓝 β)) (hj : ∀ᶠ i in l, Pins S (b i))
    (hp : ∀ᶠ i in l, 0 < ρ i)
    (hn : ∀ x, 0 ≤ x → CheckAt l b ρ R x) (hf : ClearFar l b ρ) :
    ∀ᶠ i in l, ∀ T : Sites, S ⊆ T → Exact T (b i) →
      (∀ x ∈ R, 0 < x → ∃ k, (ρ i*x,k) ∈ T) → Window T (b i) 0 := by
  obtain ⟨d,hd,he⟩ := hf.combine hp hn
  filter_upwards [ht.eventually (w.persist hs hd),hj,he] with i hi hj hh T hT ho hx
  have h := hi hj
  refine ⟨h.tiny,h.sep,ho,fun t ht _ hz => ?_⟩
  rcases le_or_gt d t with h₁|h₁
  · obtain ⟨k,hk⟩ := h.clear t ht h₁ hz
    exact ⟨k,hT hk⟩
  obtain ⟨x,hr,hp,rfl⟩ := hh t ⟨ht,h₁⟩ hz
  exact hx x hr hp

theorem Window.keep (w : Window S β 0) (hs : S.Finite)
    (ht : Tendsto b l (𝓝 β)) (hj : ∀ᶠ i in l, Pins S (b i))
    (hp : ∀ᶠ i in l, 0 < ρ i)
    (hn : ∀ x, 0 ≤ x → CheckAt l b ρ ∅ x) (hf : ClearFar l b ρ) :
    ∀ᶠ i in l, Window S (b i) 0 := by
  filter_upwards [w.global hs ht hj hp hn hf,ht.eventually (w.persist_exact hs),hj] with i hi he hj
  exact hi S Subset.rfl (he hj) (by simp)

theorem Window.insert (w : Window S β 0) (hs : S.Finite)
    (ht : Tendsto b l (𝓝 β)) (hj : ∀ᶠ i in l, Pins S (b i))
    (hp : ∀ᶠ i in l, 0 < ρ i)
    (hn : ∀ x, 0 ≤ x → CheckAt l b ρ {1} x) (hf : ClearFar l b ρ)
    {k : ℕ} (hk : 0 < k) (ho : ∀ᶠ i in l, analyticOrderAt (Inward.D (b i)) (ρ i) = k) :
    ∀ᶠ i in l, Window (insert (ρ i,k) S) (b i) 0 := by
  filter_upwards [w.global hs ht hj hp hn hf,ht.eventually (w.persist_exact hs),hj,hp,ho]
    with i hi he hj hρ ho
  refine hi _ (subset_insert _ _) ?_ ?_
  · rw [Exact,forall_mem_insert]
    exact ⟨⟨hρ,hk,ho⟩,he hj⟩
  · simp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : E} {F : E → ℝ → ℝ} {u : ι → E} {c : ι → ℝ}

theorem CheckAt.hit (ht : Tendsto u l (𝓝 p)) {k : ℕ}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) (hh : Hit k (F p) x)
    (hj : ∀ᶠ i in l, pin k (F (u i)) x = 0) (hc : ∀ᶠ i in l, c i ≠ 0)
    (he : ∀ᶠ z : ι × ℝ in l ×ˢ 𝓝 x, 0 < z.2 →
      Inward.D (b z.1) (ρ z.1*z.2) = c z.1 * F (u z.1) z.2)
    (hr : 0 < x → x ∈ R) : CheckAt l b ρ R x := by
  have h := (ht.comp (tendsto_fst (g:=𝓝 x))).prodMk_nhds tendsto_snd
  filter_upwards [h.eventually (hh.stable hf),tendsto_fst.eventually hj,
    tendsto_fst.eventually hc,he] with z hz hj hc he hy hd
  have hu := (hz hj).2 ((mul_eq_zero.mp ((he hy).symm.trans hd)).resolve_left hc)
  exact hu.symm ▸ hr (hu ▸ hy)

omit [NormedSpace ℝ E] in
theorem CheckAt.nonzero (ht : Tendsto u l (𝓝 p))
    (hf : ContinuousAt (Function.uncurry F) (p,x)) (hh : F p x ≠ 0)
    (hc : ∀ᶠ i in l, c i ≠ 0)
    (he : ∀ᶠ z : ι × ℝ in l ×ˢ 𝓝 x, 0 < z.2 →
      Inward.D (b z.1) (ρ z.1*z.2) = c z.1 * F (u z.1) z.2) : CheckAt l b ρ R x := by
  have h := (ht.comp (tendsto_fst (g:=𝓝 x))).prodMk_nhds tendsto_snd
  filter_upwards [h.eventually (hf.eventually_ne hh),tendsto_fst.eventually hc,he]
    with z hz hc he hy hd
  exact (mul_ne_zero hc hz ((he hy).symm.trans hd)).elim

end AbelChebyshev.Global
end
