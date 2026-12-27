module

public import Abel.Inward.Orders

/-!
# The signs forced by consecutive positive contacts
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Inward
open Smooth

variable {x y T : ℝ} {a b : ℝ → ℝ} {m n : ℕ}

theorem sign_product (x y : ℝ) : Real.sign (x*y) = x.sign*y.sign := by
  rcases lt_trichotomy x 0 with hx|rfl|hx <;> rcases lt_trichotomy y 0 with hy|rfl|hy <;>
    simp_all [Real.sign_of_pos,Real.sign_of_neg,mul_neg_of_neg_of_pos,
      mul_neg_of_pos_of_neg,mul_pos_of_neg_of_neg]

theorem sign_power (x : ℝ) (n : ℕ) : Real.sign (x^n) = x.sign^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,sign_product,ih]

theorem sign_near {f : ℝ → ℝ} (hf : ContinuousAt f x) (hn : f x ≠ 0) :
    ∀ᶠ t in 𝓝 x, Real.sign (f t) = Real.sign (f x) := by
  rcases hn.lt_or_gt with h|h
  · filter_upwards [hf.eventually (gt_mem_nhds h)] with t ht
    rw [Real.sign_of_neg ht,Real.sign_of_neg h]
  · filter_upwards [hf.eventually (lt_mem_nhds h)] with t ht
    rw [Real.sign_of_pos ht,Real.sign_of_pos h]

theorem signs (hf : ReturnFacts T a b) (hx : AtOrder T a b x m) :
    ∀ᶠ t in 𝓝 x, Real.sign (displacement T a b t) =
      Real.sign (t-x)^m * leadingSign T a b x m := by
  obtain ⟨_,_,g,hg,hn,he⟩ := hf.factorTest.mp hx
  let f := fun t => (t-x)^m
  have ha : AnalyticAt ℝ f x := (analyticAt_id.sub analyticAt_const).pow _
  have ho : analyticOrderAt f x = m :=
    ha.analyticOrderAt_eq_natCast.mpr ⟨fun _ => 1,analyticAt_const,one_ne_zero,
      Eventually.of_forall fun _ => by simp [f]⟩
  have hd : displacement T a b =ᶠ[𝓝 x] f*g := he
  have hl : leadingSign T a b x m = Real.sign (g x) := by
    rw [leadingSign,hd.iteratedDeriv_eq,leading_mul ha hg ho.ge]
    have h : iteratedDeriv m f x = m.factorial := by
      unfold f
      rw [iteratedDeriv_comp_sub_const m (fun t : ℝ => t^m)]
      simp [iteratedDeriv_pow,Nat.descFactorial_self]
    rw [h,mul_div_cancel_left₀ _ (by positivity)]
  filter_upwards [he,sign_near hg.continuousAt hn] with t ht hb
  rw [ht,sign_product,sign_power,hb,hl]

theorem sign_interval {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t ∈ Ioo x y, f t ≠ 0)
    {u v : ℝ} (hu : u ∈ Ioo x y) (hv : v ∈ Ioo x y) (h : u < v) :
    Real.sign (f u) = Real.sign (f v) := by
  have h₀ : (0:ℝ) ∉ f '' Ioo u v := by
    rintro ⟨t,ht,he⟩
    exact hn t ⟨hu.1.trans ht.1,ht.2.trans hv.2⟩ he
  rcases (hn u hu).lt_or_gt with h₁|h₁ <;> rcases (hn v hv).lt_or_gt with h₂|h₂
  · rw [Real.sign_of_neg h₁,Real.sign_of_neg h₂]
  · exact (h₀ (intermediate_value_Ioo h.le hf.continuousOn ⟨h₁,h₂⟩)).elim
  · exact (h₀ (intermediate_value_Ioo' h.le hf.continuousOn ⟨h₂,h₁⟩)).elim
  · rw [Real.sign_of_pos h₁,Real.sign_of_pos h₂]

theorem consecutive (hf : ReturnFacts T a b) (hd : domain T a b = univ)
    (hx : AtOrder T a b x m) (hy : AtOrder T a b y n)
    (hxy : x < y) (hn : ∀ t ∈ Ioo x y, t ∉ closed T a b) :
    leadingSign T a b y n = leadingSign T a b x m * (-1)^n := by
  have ha : Continuous (displacement T a b) :=
    continuous_iff_continuousAt.mpr fun t => (hf.analytical t (by rw [hd]; trivial)).continuousAt
  obtain ⟨u,hu,h₁,h₂⟩ := ((show ∀ᶠ u in 𝓝[>] x, x < u from self_mem_nhdsWithin).and
    (((signs hf hx).and (gt_mem_nhds hxy)).filter_mono nhdsWithin_le_nhds)).exists
  have h₂ : u < y := h₂
  obtain ⟨v,hv,h₃,h₄⟩ := ((show ∀ᶠ v in 𝓝[<] y, v < y from self_mem_nhdsWithin).and
    (((signs hf hy).and (lt_mem_nhds h₂)).filter_mono nhdsWithin_le_nhds)).exists
  have h₄ : u < v := h₄
  have he := sign_interval ha (fun t h => mt hf.noExtraFixed.mp (hn t h))
    ⟨hu,h₂⟩ ⟨hu.trans h₄,hv⟩ h₄
  rw [h₁,h₃,Real.sign_of_pos (sub_pos.mpr hu),Real.sign_of_neg (sub_neg.mpr hv),
    one_pow,one_mul] at he
  rw [he,mul_comm _ (leadingSign _ _ _ _ _),mul_assoc,← mul_pow]
  simp

theorem sequence_signs (hf : ReturnFacts T a b) (hd : domain T a b = univ)
    (hz : AtOrder T a b 0 2) (hs : leadingSign T a b 0 2 = 1)
    {r : ℕ → ℝ} {k : ℕ → ℕ} (hr : StrictMono r) (hp : ∀ i, 0 < r i)
    (hc : closed T a b = insert 0 (range r)) (ho : ∀ i, AtOrder T a b (r i) (k i)) (i : ℕ) :
    leadingSign T a b (r i) (k i) = (-1:ℝ) ^ (∑ j ∈ Finset.range (i+1), k j) := by
  induction i with
  | zero =>
    have hn : ∀ t ∈ Ioo 0 (r 0), t ∉ closed T a b := by
      intro t ht
      rw [hc]
      rintro (h|⟨i,rfl⟩)
      · exact ht.1.ne' h
      · exact (hr.monotone (Nat.zero_le i)).not_gt ht.2
    simpa [hs] using consecutive hf hd hz (ho 0) (hp 0) hn
  | succ i ih =>
    have hn : ∀ t ∈ Ioo (r i) (r (i+1)), t ∉ closed T a b := by
      intro t ht
      rw [hc]
      rintro (h|⟨j,rfl⟩)
      · exact ((hp i).trans ht.1).ne' h
      · have h₁ := hr.lt_iff_lt.mp ht.1
        have h₂ := hr.lt_iff_lt.mp ht.2
        omega
    rw [consecutive hf hd (ho i) (ho (i+1)) (hr (Nat.lt_succ_self i)) hn,ih,
      Finset.sum_range_succ _ (i+1),pow_add]

end AbelChebyshev.Inward
end
