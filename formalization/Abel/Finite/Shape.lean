module

public import Abel.Finite.Generator

/-!
# Nondegenerate geometry for the finite prescription

In the limit, the auxiliary Wronskian has a triple zero at the midpoint.
A sign identity for its derivative at a perturbed zero handles precisely
that case.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace AbelChebyshev.Finite

theorem simple_turn_test {w c a b d : ℝ} (hc : c ≠ 0)
    (h : w * (3*w^2 + 1 + c*b) - (w^3 + w + c*a) = 0)
    (hp : 0 < (a-w*b) * (3*(a-w*b) + w^2*d)) :
    0 < w * (6*w + c*d) := by
  have h₁ : 2*w^3 = c*(a-w*b) := by linear_combination h
  have h₂ : w^2*(6*w + c*d) = c*(3*(a-w*b) + w^2*d) := by
    linear_combination 3 * h₁
  have he : 2*w^4 * (w * (6*w + c*d)) = c^2 * ((a-w*b) * (3*(a-w*b) + w^2*d)) := by
    calc
      _ = (2*w^3) * (w^2*(6*w+c*d)) := by ring
      _ = _ := by rw [h₁,h₂]; ring
  exact pos_of_mul_pos_right (he.trans_gt (mul_pos (sq_pos_of_ne_zero hc) hp)) (by positivity)

theorem simple_cross_test {T w : ℝ} (ht : 0 < T)
    (h : w^3 + w - offset T * w = 0) : 3*w^2 + 1 - offset T ≠ 0 := by
  unfold offset at *
  have hp := pow_pos ht 2
  have he : w*(w^2-(T/4)^2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp he with h0 | h0
  · rw [h0]; nlinarith
  · nlinarith

namespace Scale
variable {T : ℝ} (C : Scale T) {n : ℕ} (z : Param n)

theorem turn_near (hn : (density z).eval C.peak ≠ 0)
    (t : ℝ) : ∀ᶠ v : Settings n × ℝ in 𝓝 (init z,t), v.1.1 ≠ 0 →
      turn T (C.disp v.1) (C.F v.1) v.2 = 0 →
      0 < C.L v.1 v.2 * iteratedDeriv 2 (C.F v.1) v.2 := by
  have hl := (C.L_regular (n:=n)).continuous.continuousAt (x := (init z,t))
  by_cases he : u T t = 0
  · have hq := (C.Q_regular (n:=n)).contDiffAt (x := (init z,t))
    have hR := hq.continuousAt.sub (hl.mul (joint_deriv hq).continuousAt)
    have hE := (continuousAt_const (y := (3:ℝ))).mul hR
    have hc := hR.mul (hE.add ((hl.pow 2).mul (joint_iteratedDeriv hq 2).continuousAt))
    have ht : t = T/2 := sub_eq_zero.mp he
    have hQ : C.Q (init z) t = (density z).eval C.peak := by
      simp [Q,init,shift,even,ht]
    have hp : 0 < (C.Q (init z) t - C.L (init z) t * deriv (C.Q (init z)) t) *
        (3 * (C.Q (init z) t - C.L (init z) t * deriv (C.Q (init z)) t) +
          C.L (init z) t ^ 2 * iteratedDeriv 2 (C.Q (init z)) t) := by
      rw [L_init,he,hQ]
      nlinarith [sq_pos_of_ne_zero hn]
    filter_upwards [hc.eventually (lt_mem_nhds hp)] with v hv hcv htv
    change C.L v.1 v.2 * deriv (C.F v.1) v.2 - C.F v.1 v.2 = 0 at htv
    rw [F_deriv,F_expansion] at htv
    rw [F_deriv₂]
    exact simple_turn_test hcv htv hv
  · have hf := (C.F_regular (n:=n)).contDiffAt (x := (init z,t))
    have hc := (hl.mul (joint_deriv hf).continuousAt).sub hf.continuousAt
    have hn₁ : C.L (init z) t * deriv (C.F (init z)) t - C.F (init z) t ≠ 0 := by
      rw [L_init,F'_init,F_init]
      convert! mul_ne_zero (two_ne_zero : (2:ℝ) ≠ 0) (pow_ne_zero 3 he) using 1
      ring
    filter_upwards [hc.eventually_ne hn₁] with v hv _ htv
    exact (hv htv).elim

theorem cross_near (t : ℝ) : ∀ᶠ v : Settings n × ℝ in 𝓝 (init z,t),
    cross T (C.disp v.1) (C.F v.1) v.2 = 0 → deriv (C.F v.1) v.2 - offset T ≠ 0 := by
  have hl := (C.L_regular (n:=n)).continuous.continuousAt (x := (init z,t))
  have hf := (C.F_regular (n:=n)).contDiffAt (x := (init z,t))
  have hc := hf.continuousAt.sub ((continuousAt_const (y := offset T)).mul hl)
  by_cases he : C.F (init z) t - offset T * C.L (init z) t = 0
  · have hn : deriv (C.F (init z)) t - offset T ≠ 0 := by
      rw [F_init,L_init] at he
      rw [F'_init]
      exact simple_cross_test C.ht he
    filter_upwards [((joint_deriv hf).continuousAt.sub continuousAt_const).eventually_ne hn]
      with v hv _
    exact hv
  · filter_upwards [hc.eventually_ne he] with v hv htv
    exact (hv htv).elim

theorem shape_near (hn : (density z).eval C.peak ≠ 0) :
    ∀ᶠ q : Settings n in 𝓝 (init z), q.1 ≠ 0 → Shape T (C.disp q) (C.F q) := by
  have ht := C.ht
  have ht₃ := pow_pos ht 3
  have ht₂ := sq_pos_of_pos ht
  have hfl (t : ℝ) : ContinuousAt (fun q => C.L q t) (init z) :=
    C.L_regular.continuous.continuousAt.comp_of_eq
      (f := fun q => (q,t)) (by fun_prop) rfl
  have hff (t : ℝ) : ContinuousAt (fun q => C.F q t) (init z) :=
    C.F_regular.continuous.continuousAt.comp_of_eq
      (f := fun q => (q,t)) (by fun_prop) rfl
  have hft (t : ℝ) : ContinuousAt (fun q => C.L q t * deriv (C.F q) t - C.F q t) (init z) :=
    ((hfl t).mul ((joint_deriv (C.F_regular.contDiffAt (x := (init z,t)))).continuousAt.comp_of_eq
      (f := fun q => (q,t)) (by fun_prop) rfl)).sub (hff t)
  have hfc (t : ℝ) : ContinuousAt (fun q => C.F q t - offset T * C.L q t) (init z) :=
    (hff t).sub (continuousAt_const.mul (hfl t))
  have hu : ∀ᶠ q : Settings n in 𝓝 (init z), ∀ t ∈ Icc 0 T,
      0 < deriv (C.F q) t ∧ 0 < iteratedDeriv 3 (C.F q) t ∧
      (q.1 ≠ 0 → turn T (C.disp q) (C.F q) t = 0 →
        0 < C.L q t * iteratedDeriv 2 (C.F q) t) ∧
      (cross T (C.disp q) (C.F q) t = 0 → deriv (C.F q) t - offset T ≠ 0) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hf := C.F_regular.contDiffAt (x := (init z,t))
    have hp : 0 < deriv (C.F (init z)) t := by rw [F'_init]; positivity
    have h₃ : 0 < iteratedDeriv 3 (C.F (init z)) t := by rw [F'''_init]; norm_num
    exact ((joint_deriv hf).continuousAt.eventually (lt_mem_nhds hp)).and
      (((joint_iteratedDeriv hf 3).continuousAt.eventually (lt_mem_nhds h₃)).and
        ((C.turn_near z hn t).and (C.cross_near z t)))
  filter_upwards [hu,
    (hff 0).eventually (gt_mem_nhds (a:=0) (by simp only [F_init]; unfold u; linarith)),
    (hff T).eventually (lt_mem_nhds (a:=0) (by simp only [F_init]; unfold u; linarith)),
    (hfl (3*T/8)).eventually (gt_mem_nhds (a:=0) (by simp only [L_init]; unfold u; linarith)),
    (hfl (5*T/8)).eventually (lt_mem_nhds (a:=0) (by simp only [L_init]; unfold u; linarith)),
    (hft 0).eventually (gt_mem_nhds (a:=0)
      (by simp only [L_init,F'_init,F_init]; unfold u; linarith)),
    (hft T).eventually (lt_mem_nhds (a:=0)
      (by simp only [L_init,F'_init,F_init]; unfold u; linarith)),
    (hfc 0).eventually (gt_mem_nhds (a:=0)
      (by simp only [F_init,L_init]; unfold offset u; linarith)),
    (hfc (3*T/8)).eventually (lt_mem_nhds (a:=0)
      (by simp only [F_init,L_init]; unfold offset u; linarith)),
    (hfc (5*T/8)).eventually (gt_mem_nhds (a:=0)
      (by simp only [F_init,L_init]; unfold offset u; linarith)),
    (hfc T).eventually (lt_mem_nhds (a:=0)
      (by simp only [F_init,L_init]; unfold offset u; linarith))]
    with q hq f₀ f₁ l₀ l₁ t₀ t₁ c₀ c₁ c₂ c₃ hc
  exact ⟨C.gen_smooth _ _,fun t h => (hq t h).1,fun t h => (hq t h).2.1,
    f₀,f₁,l₀,l₁,t₀,t₁,fun t h => (hq t h).2.2.1 hc,c₀,c₁,c₂,c₃,
    fun t h => (hq t h).2.2.2⟩

theorem select_shape (hn : (density z).eval C.peak ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y : Variation n in 𝓝 (0,z),
      Shape T (C.disp (c,y)) (C.gen c y.2) := by
  have h := C.shape_near z hn
  rw [init,nhds_prod_eq] at h
  obtain ⟨c,hc,hc'⟩ := (Eventually.and
    (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))
    (h.curry.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨c,hc,hc'.mono (fun _ hy => hy (ne_of_gt hc))⟩

theorem gen_mid (c : ℝ) : C.gen c z (T/2) = c * (density z).eval C.peak := by
  simp [gen,u,even]

theorem gen_sum (c : ℝ) (t : ℝ) : C.gen c z t + C.gen c z (T-t) =
    2 * c * (density z).eval (C.s t) := by
  rw [gen,gen,even,even,reflect_u,s_reflect]
  ring

end Scale

theorem Shape.space {T d : ℝ} {f : ℝ → ℝ} (h : Shape T d f) (ht : 0 < T)
    (α β : ℝ) : FourSpace T f (coeffA α f) (coeffB T β d) := by
  have hf := h.smooth
  have hl := line_smooth T d
  refine ⟨hf.contDiffOn,(contDiff_const.mul hf).contDiffOn,
    (contDiff_const.mul hl).contDiffOn,ect_four ht hf.contDiffOn ?_,
    span_four.mpr ⟨0,0,0,α,fun t _ => by simp [coeffA]⟩,
    span_four.mpr ⟨β*(d-T/2),β,0,0,fun t _ => ?_⟩⟩
  · intro t ht'
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht)
      (hf.contDiffAt.of_le (by simp)) ht']
    exact (h.third t ht').ne'
  · unfold coeffB line u
    ring

end AbelChebyshev.Finite
end
