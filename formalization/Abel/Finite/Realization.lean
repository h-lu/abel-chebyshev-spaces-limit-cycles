module

public import Abel.Finite.Halves

/-!
# Simultaneous nonlinear realization, exact order and global exclusion
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology
namespace AbelChebyshev.Finite
open Arc

variable {T : ℝ} {C : Scale T} {n : ℕ} {ι : Type} [Fintype ι]

theorem Grid.solve (G : Grid C n ι) :
    ∃ (c : ℝ) (y : Variation n), 0 < y.1 ∧ Shape T (C.disp (c,y)) (C.gen c y.2) ∧
      (∀ i, ExistsOn C.ht (C.data c y (G.x i)) ∧
        analyticOrderAt (reduced C.ht (C.cubic c y) (C.affine c y)) (G.x i) = G.w i) ∧
      (∀ r x, IVP C.ht (C.cubic c y) (C.affine c y) r x → x (stop C.ht) = r →
        reduced C.ht (C.cubic c y) (C.affine c y) r = 0 → r ∈ range G.x) := by
  obtain ⟨z,hj,ho,he,h₀,h₁⟩ := G.interpolate
  obtain ⟨c,hc,hshape⟩ := C.select_shape z h₁
  have hs : C.gen c z 0 + C.gen c z T ≠ 0 := by
    have hg := C.gen_sum z c 0
    rw [sub_zero,Scale.s_zero] at hg
    rw [hg]
    exact mul_ne_zero (mul_pos two_pos hc).ne' h₀
  have hm : C.gen c z (T/2) ≠ 0 := by rw [C.gen_mid]; exact mul_ne_zero hc.ne' h₁
  obtain ⟨K,hk,hsub,hguard⟩ := Scale.compact_guard hshape.self_of_nhds.left hs hm
  obtain ⟨p,ha,hp,hj'⟩ := G.adjust hc.ne' hj
  have ht : Tendsto (fun ε => (ε,p ε)) (𝓝 0) (𝓝 ((0,z) : Variation n)) := by
    rw [← hp]
    exact tendsto_id.prodMk_nhds ha.continuousAt
  have h := hj'.and (ht.eventually (hshape.and (hguard.and
    ((G.nodes_stable hc.ne' ho).and (G.compact_exclusion hc.ne' ho he hk hsub)))))
  obtain ⟨ε,hε,hj,hshape,hguard,hn,hex⟩ := (Eventually.and
    (eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0))
    (h.filter_mono nhdsWithin_le_nhds)).exists
  let y : Variation n := (ε,p ε)
  have hne : y.1*c ≠ 0 := (mul_pos hε hc).ne'
  refine ⟨c,y,hε,hshape,?_,?_⟩
  · intro i
    obtain ⟨hd,hord⟩ := hn hj i
    refine ⟨hd,?_⟩
    have han := regular_slice (Scale.normalized_regular hd)
    rw [funext (C.reduced_normalized hc.ne' y),analyticOrderAt_fun_const_mul han,
      ite_eq_right hne,hord]
  · intro r x hx hr hz
    have hg := hguard hε r x hx hr
    rw [C.reduced_normalized hc.ne'] at hz
    exact hex r hg hj ((mul_eq_zero.mp hz).resolve_left hne)

theorem Scale.arc_cubic (C : Scale T) (c : ℝ) (y : Variation n)
    (ha : ContinuousOn (coeffA y.1 (C.gen c y.2)) (Icc 0 T)) :
    ofOn ha = C.cubic c y := by
  ext t
  simp only [ofOn_apply,cubic,ContinuousMap.smul_apply,smul_eq_mul,Scale.generator_apply]
  rfl

theorem Scale.arc_affine (C : Scale T) (c : ℝ) (y : Variation n)
    (hb : ContinuousOn (coeffB T C.δ (C.disp (c,y))) (Icc 0 T)) :
    ofOn hb = C.affine c y := by
  ext t
  simp only [ofOn_apply,affine,ContinuousMap.add_apply,scalar_apply,linear_apply,
    coeffB,line,disp,shift]
  have hp := C.pos
  field_simp

theorem Grid.realize (G : Grid C n ι) :
    ∃ (f : Polynomial ℝ) (A B : ℝ → ℝ),
      f.natDegree ≤ max 3 (2*n) ∧ FourSpace T (evalTime f) A B ∧
      Geometry T A B ∧ AffineOnTime T B ∧ SignChanges T A B ∧ ReturnFacts T A B ∧
      (∀ r ∈ closed T A B, r ≠ 0 → r ∈ range G.x) ∧
      (∀ i, G.x i = 0 → AtOrder T A B 0 (G.w i + 2)) ∧
      (∀ i, G.x i ≠ 0 → 0 < G.w i → Cycle T A B (G.x i) (G.w i)) := by
  obtain ⟨c,y,hε,hs,hn,he⟩ := G.solve
  have hf := hs.space C.ht y.1 C.δ
  have hA := hf.2.1.continuousOn
  have hB := hf.2.2.1.continuousOn
  have eA := C.arc_cubic c y hA
  have eB := C.arc_affine c y hB
  refine ⟨C.generatorPoly c y.2,_,_,C.generator_degree c y.2,?_,hs.geometry C.ht hε C.pos,
    affine_coeffB _ _ _,hs.signs C.ht hε C.pos,returnFacts C.ht hA hB,?_,?_,?_⟩
  · rw [C.gen_eval]
    exact hf
  · intro r hr hne
    have hz := ((closed_iff_reduced C.ht hA hB hne).mp hr).2
    obtain ⟨x,hx,hend⟩ := hr
    have hivp := of_solves C.ht hA hB hx
    rw [eA,eB] at hz hivp
    exact he r _ hivp hend hz
  · intro i hi
    apply atOrder_origin C.ht hA hB
    rw [eA,eB,← hi]
    exact (hn i).2
  · intro i hi hw
    apply cycle_of_reduced C.ht hA hB hi _ hw
    · rw [eA,eB]
      exact (hn i).2
    · rw [domain_iff C.ht hA hB,eA,eB]
      exact (hn i).1

end AbelChebyshev.Finite
end
