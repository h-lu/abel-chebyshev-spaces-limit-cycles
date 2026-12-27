module

public import Abel.Infinite.Measure

/-!
# Moving one contact into the ordinary return map

After a choice of positive z, the data at this point become permanent
ordinary observations. The high escape rows can be discarded.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc Smooth

def lastJet (l : ℕ) (s : ℝ) : Jets l := fun j => if j.val = l then s else 0

def Hit (F : ℝ → ℝ) (i : Bool) (l : ℕ) (s z : ℝ) (u : Arc 1) :=
  ∃ m, measure F i m l z u = lastJet l (z*s)

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {O : Arc 1 → Y} {S : Finset Row} {g : Profile}
  {i : Bool} {T : Branches} {F : ℝ → ℝ}
  {d ε r : ℝ} {m l k : ℕ} {G : Targets Y S × Jets l → Profile}

theorem Chart.move (h : Chart O S d T i m l G) (hs : ∀ n, (i,n) ∈ S ↔ n < m)
    (ha : Aim F T) (ho : Regular O) (k : ℕ) (hε : 0 < ε) :
    ∀ᶠ v : ℝ × Jets l in 𝓝 0, 0 < v.1 → ∃ g',
      Free (pairObs O (measure F i m l v.1)) S d g' ∧ Matches S d g' T ∧
      Near k ε g' (G 0) ∧ O (slice g') = O (slice (G 0)) ∧ measure F i m l v.1 (slice g') = v.2 := by
  obtain ⟨R,hc,h₀,hr⟩ := h.solve (ha.ends i)
  have ht : Tendsto R (𝓝 0) (𝓝 0) := h₀ ▸ hc.continuousAt.tendsto
  have he : ∀ᶠ v : ℝ × Jets l in 𝓝 0, 0 < v.1 →
      measure F i m l v.1 (slice (G (0,R v))) = v.2 := by
    filter_upwards [hr,((continuous_fst.tendsto (0:ℝ × Jets l)).prodMk_nhds
      ht).eventually (h.measure_eq hs ha)] with v hv he hz
    exact (he hz).trans hv
  have hu : Tendsto (fun v => ((0:Targets Y S),R v)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds ht
  filter_upwards [hu.eventually h.family.eventually_nhds,hu.eventually h.old.eventually_nhds,
    hu.eventually (h.family.at.1.close k hε),hc.eventually (by simp),
    he.eventually_nhds] with v hf ho' hn hc he hz
  let f := fun x : Targets Y S × Jets l => (x.1,R (v.1,v.2+x.2))
  have hf₀ : f 0 = (0,R v) := by simp [f]
  have ht : ContDiffAt ℝ 1 f 0 := by
    have e : (v.1,v.2+(0:Targets Y S × Jets l).2) = v := by simp
    exact contDiffAt_fst.prodMk ((e.symm ▸ hc : ContDiffAt ℝ 1 R (v.1,v.2+(0:Targets Y S × Jets l).2)).comp
      (f:=fun x : Targets Y S × Jets l => (v.1,v.2+x.2)) 0 (by fun_prop))
  have hb : bundle O S d (slice (G (0,R v))) = bundle O S d (slice (G 0)) := by
    simpa using ho'.self_of_nhds
  refine ⟨G (0,R v),?_,?_,hn,congrArg Prod.fst hb,he.self_of_nhds hz⟩
  · rw [← hf₀]
    apply free_pair (H:=fun x => G (f x)) (c:=bundle O S d (slice (G 0))) (w:=v.2)
      ho (ha.regular hz _ _ _) (Family.comp hf ht hf₀)
    · exact (show Tendsto f (𝓝 0) (𝓝 (0,R v)) from hf₀ ▸ ht.continuousAt.tendsto).eventually ho'
    · have hy : Tendsto (fun y => (v.1,v.2+y)) (𝓝 0) (𝓝 v) := by
        simpa using (show ContinuousAt (fun y => (v.1,v.2+y)) 0 by fun_prop).tendsto
      filter_upwards [hy.eventually he] with y hy
      exact hy hz
  · intro j hj
    exact (congrFun (congrArg Prod.snd hb) ⟨j,hj⟩).trans (h.low j hj)

/-- The distance to the end, the sign and order, and the perturbation
tolerance are independent choices. -/
theorem Free.contact (hf : Free O (cut k) d g) (hm : Matches (cut k) d g T)
    (ha : Aim F T) (ho : Regular O) (i : Bool) (l : ℕ) (s : ℝ)
    (hr : 0 < r) (hε : 0 < ε) :
    ∃ z d' g', ∃ U : Arc 1 → Jets l, z ∈ Ioo 0 r ∧ Regular U ∧
      Free (pairObs O U) (cut k) d' g' ∧ Matches (cut k) d' g' T ∧
      Near k ε g' g ∧ O (slice g') = O (slice g) ∧
      ∀ u, U u = U (slice g') → Hit F i l s z u := by
  obtain ⟨m,hs⟩ := first_missing k i
  have hsub : cut k ⊆ cut k ∪ above i m l := Finset.subset_union_left
  obtain ⟨d',g₀,hf₀,hm₀,hn₀,he⟩ := hf.enlarge ho hm hsub (half_pos hε)
  obtain ⟨G,rfl,hG⟩ := hf₀.chart hm₀ hs
  let v := fun z : ℝ => (z,lastJet l (z*s))
  have ht : Tendsto v (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt v 0 := by
      apply continuousAt_id.prodMk_nhds
      apply continuousAt_pi.mpr
      intro j
      unfold lastJet
      split <;> fun_prop
    have hz : v 0 = 0 := by ext <;> simp [v,lastJet]
    rw [← hz]
    exact hc.continuousWithinAt
  obtain ⟨z,⟨hz,hz'⟩,h⟩ := ((eventually_mem_nhdsWithin.and
    ((gt_mem_nhds hr : Iio r ∈ 𝓝 (0:ℝ)) |> Eventually.filter_mono nhdsWithin_le_nhds)).and
    (ht.eventually (hG.move hs ha ho k (half_pos hε)))).exists
  obtain ⟨g',hf',hm',hn',he',hu⟩ := h hz
  exact ⟨z,d',g',_,⟨hz,hz'⟩,ha.regular hz i m l,hf',hm',hn'.triangle hn₀,he'.trans he,
    fun u h => ⟨m,h.trans hu⟩⟩

end AbelChebyshev.Infinite
end
