module

public import Abel.Infinite.Observe

/-!
# A nonsingular limit for adjoining a higher escape jet

The actual powers of the dilation parameter are substituted only after
solving the system. As independent variables all coefficients extend
smoothly to zero. At that point the old block is unchanged and the new
row is affine with a nonzero slope.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc Smooth

def change (d : ℝ) (j : Row) (x : Arc 1) (a b w e : ℝ) :=
  reading d j x + w*e * effect (outer d j.1) (transition j.1) j.2 x a (b*e)

def gain (d : ℝ) (j : Row) (x : Arc 1) :=
  effect (outer d j.1) (transition j.1) j.2 x 0 0

variable {g : Profile} {d : ℝ}

theorem gain_ne (h : Entry d g) {j : Row} (hj : 0 < j.2) :
    gain d j (slice g) ≠ 0 := by
  rw [gain,effect_zero,outer_eq ⟨h.pos.le,h.lt.le⟩]
  apply mul_ne_zero (h.deriv_ne _)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [hn]
  exact transition_nonzero j.1 n

theorem change_regular (h : Entry d g) (j : Row) (w e : ℝ) :
    ContDiffAt ℝ 1 (fun v : Arc 1 × ℝ × ℝ × ℝ × ℝ =>
      change d j v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) (slice g,0,0,w,e) := by
  have he := effect_smooth ((outer_regular h j.1).of_le (by simp))
    ((transition_regular j.1).of_le (by simp)) j.2
  have hh : ContDiffAt ℝ 1 (fun v : Arc 1 × ℝ × ℝ =>
      effect (outer d j.1) (transition j.1) j.2 v.1 v.2.1 v.2.2)
      (slice g,0,0*e) := by simpa using he.of_le (m:=1) (by simp)
  exact (((reading_regular h j).of_le (m:=1) (by simp)).comp (f:=Prod.fst)
      (slice g,(0:ℝ),(0:ℝ),w,e) contDiffAt_fst).add
    ((show ContDiffAt ℝ 1 (fun v : Arc 1 × ℝ × ℝ × ℝ × ℝ => v.2.2.2.1*v.2.2.2.2)
      (slice g,0,0,w,e) by fun_prop).mul
        (hh.comp (f:=fun v : Arc 1 × ℝ × ℝ × ℝ × ℝ =>
          (v.1,v.2.1,v.2.2.1*v.2.2.2.2)) (slice g,0,0,w,e) (by fun_prop)))

abbrev External (S : Finset Row) := Arc 1 × ℝ × (Bool → ℝ) × Values S

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {S : Finset Row} {O : Arc 1 → Y} {G : Targets Y S → Profile}

def model (O : Arc 1 → Y) (S : Finset Row) (d : ℝ) (j : Row) (G : Targets Y S → Profile)
    (ξ : External S) (v : Targets Y S × ℝ) : Targets Y S × ℝ :=
  let x := slice (G v.1)
  ((O (x + v.2 • ξ.1), fun l => change d l.1 x (ξ.2.2.1 l.1.1) ξ.2.1 (ξ.2.2.2 l) v.2),
    change d j x (ξ.2.2.1 j.1) ξ.2.1 1 v.2)

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] in
theorem model_zero (O : Arc 1 → Y) (S : Finset Row) (d : ℝ) (j : Row)
    (G : Targets Y S → Profile) (v : Targets Y S × ℝ) :
    model O S d j G 0 v =
      (bundle O S d (slice (G v.1)),
        reading d j (slice (G v.1)) + v.2 * gain d j (slice (G v.1))) := by
  simp [model,bundle,change,gain]
  rfl

theorem model_regular (ho : Regular O) (hG : Family d G 0) (j : Row) (e : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry (model O S d j G)) (0,0,e) := by
  let p : External S × Targets Y S × ℝ := (0,0,e)
  have hx : ContDiffAt ℝ 1 (fun v : External S × Targets Y S × ℝ => slice (G v.2.1)) p :=
    hG.at.1.regular.comp (f:=fun v : External S × Targets Y S × ℝ => v.2.1) p (by fun_prop)
  have h := hG.at.2
  have hf : ContDiffAt ℝ 1 O (slice (G 0) + e • (0:Arc 1)) := by
    simpa using ho _ h.good
  unfold Function.uncurry model
  refine (ContDiffAt.prodMk ?_ ?_).prodMk ?_
  · exact hf.comp (f:=fun v : External S × Targets Y S × ℝ =>
      slice (G v.2.1) + v.2.2 • v.1.1) p (hx.add (by fun_prop))
  · apply contDiffAt_pi.mpr
    intro l
    exact (change_regular h l 0 e).comp (f:=fun v : External S × Targets Y S × ℝ =>
      (slice (G v.2.1),v.1.2.2.1 l.1.1,v.1.2.1,v.1.2.2.2 l,v.2.2)) p
        (hx.prodMk (by fun_prop))
  · exact (change_regular h j 1 e).comp (f:=fun v : External S × Targets Y S × ℝ =>
      (slice (G v.2.1),v.1.2.2.1 j.1,v.1.2.1,1,v.2.2)) p
        (hx.prodMk (by fun_prop))

theorem model_inverse (ho : Regular O) (hG : Family d G 0)
    (h : ∀ᶠ p in 𝓝 0, bundle O S d (slice (G p)) = bundle O S d (slice (G 0)) + p)
    (j : Row) (hj : 0 < j.2) (e : ℝ) :
    Function.Bijective (fderiv ℝ (model O S d j G 0) (0,e)) := by
  have hc := (model_regular ho hG j e).comp
    (f:=fun v : Targets Y S × ℝ => ((0:External S),v)) (0,e) (by fun_prop)
  apply triangular (f:=model O S d j G 0) (c:=bundle O S d (slice (G 0))) hc
  · filter_upwards [(continuous_fst.tendsto ((0:Targets Y S),e)).eventually h] with v hv
    rw [model_zero]; exact hv
  · have hd : HasDerivAt (fun q => (model O S d j G 0 (0,q)).2)
        (gain d j (slice (G 0))) e := by
      simp only [model_zero]
      simpa using! (((hasDerivAt_id' e).mul_const (gain d j (slice (G 0)))).const_add
        (reading d j (slice (G 0))))
    exact real_deriv_bijective hd (gain_ne hG.at.2 hj)

end AbelChebyshev.Infinite
end
