module

public import Abel.Infinite.Contact
public import Abel.Smooth.Limit

/-!
# Infinite prescription by finite stages

A stage packages the current observation space, which grows by two
factors each round. Its level set is closed relative to good profiles.
Only the regular observations have to survive passage to the limit.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace AbelChebyshev.Infinite
open Arc Smooth

theorem near_good {g : Profile} {ε : ℝ} (h : Compact g) (hn : Near 3 ε g 0) (hε : ε < a) :
    Good g := by
  have he : 0 < ε := (dist_nonneg.trans_lt (hn 0 (by decide)))
  refine ⟨a-ε,sub_pos.mpr hε,fun t ht => ?_⟩
  by_cases h₁ : 1 ≤ t
  · rw [h.small t (.inr h₁),add_zero]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ he.le) ht
  have hb : ∀ x ∈ Icc (0:ℝ) 1, ‖deriv g x‖ ≤ ε := by
    intro x hx
    simpa [Real.norm_eq_abs] using
      (hn.at h.smooth Compact.zero.smooth (j:=1) (by decide) hx).le
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => h.smooth.differentiable (by simp) x) hb ⟨le_rfl,zero_le_one⟩ ⟨ht,le_of_not_ge h₁⟩
  rw [h.small 0 (.inl le_rfl),sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht] at hh
  linarith [neg_le_abs (g t)]

structure Station (T : Branches) (k : ℕ) where
  g : Profile
  d : ℝ
  Y : Type
  [add : NormedAddCommGroup Y]
  [mod : NormedSpace ℝ Y]
  [complete : CompleteSpace Y]
  obs : Arc 1 → Y
  reg : Regular obs
  free : Free obs (cut k) d g
  low : Matches (cut k) d g T
  site : Bool → ℝ
  pos : ∀ i, 0 < site i

attribute [local instance] Station.add Station.mod Station.complete

variable {T : Branches} {F : ℝ → ℝ} {k j : ℕ} {ε : ℝ}

def Station.holds (p : Station T k) (u : Arc 1) := p.obs u = p.obs (slice p.g)

theorem Station.limit (p : Station T k) {g : Profile} (hg : Good g) {x : ℕ → Arc 1}
    (ht : Tendsto x atTop (𝓝 (slice g))) (he : ∀ᶠ n in atTop, p.holds (x n)) :
    p.holds (slice g) := by
  have h := (p.reg g hg).continuousAt.tendsto.comp ht
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (EventuallyEq.symm he))

def Advances (F : ℝ → ℝ) (l : Bool → ℕ) (s : Bool → ℝ) (ε : ℝ)
    (p : Station T k) (q : Station T j) :=
  Near k ε q.g p.g ∧ (∀ i, q.site i < p.site i / 2) ∧
    ∀ u, q.holds u → p.holds u ∧ ∀ i, Hit F i (l i) (s i) (q.site i) u

theorem Station.advance (p : Station T k) (ha : Aim F T)
    (l : Bool → ℕ) (s : Bool → ℝ) (hε : 0 < ε) :
    ∃ q : Station T (k+1), Advances F l s ε p q := by
  obtain ⟨z,d,g,U,hz,hu,hf,hm,hn,he,hz'⟩ :=
    p.free.contact p.low ha p.reg false (l false) (s false)
      (half_pos (p.pos false)) (half_pos hε)
  obtain ⟨w,e,f,V,hw,hv,hf',hm',hn',he',hw'⟩ :=
    hf.contact hm ha (p.reg.pair hu) true (l true) (s true)
      (half_pos (p.pos true)) (half_pos (half_pos hε))
  have hr := (p.reg.pair hu).pair hv
  obtain ⟨d',g',hf'',hm'',hn'',he''⟩ :=
    hf'.enlarge hr hm' (cut_mono (Nat.le_succ k)) (half_pos (half_pos hε))
  let q : Station T (k+1) :=
    ⟨g',d',_,_,hr,hf'',hm'',fun i => if i then w else z, by
      rintro (_|_); exact hz.1; exact hw.1⟩
  refine ⟨q,(hn''.triangle hn').triangle hn,?_,fun u h => ?_⟩
  · rintro (_|_)
    · exact hz.2
    · exact hw.2
  have h₂ := Eq.trans h he''
  have h₁ := (congrArg Prod.fst h₂).trans he'
  refine ⟨(congrArg Prod.fst h₁).trans he,?_⟩
  rintro (_|_)
  · exact hz' u (congrArg Prod.snd h₁)
  · exact hw' u (congrArg Prod.snd h₂)

end AbelChebyshev.Infinite
end
