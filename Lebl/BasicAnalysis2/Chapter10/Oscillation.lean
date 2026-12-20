import Lebl.BasicAnalysis2.Chapter10.Change
import Mathlib.Topology.Instances.Irrational

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open MeasureTheory Set Filter Function Metric
open scoped Topology Classical ENNReal NNReal

section Osc
variable {E : Type} [MetricSpace E] {s : Set E} {f : E → ℝ} {x : E}
def p117_l10 (s : Set E) (f : E → ℝ) (x : E) (r : ℝ) :=
  ediam (f '' (ball x r ∩ s))
abbrev Spread := @p117_l10 -- 117:8-24 The extended diameter is the supremum of pairwise differences, allowing infinity.
def p117_l26 (s : Set E) (f : E → ℝ) (x : E) :=
  ⨅ r : ℝ, ⨅ _ : 0 < r, Spread s f x r
abbrev Osc := @p117_l26 -- 117:25-29 Take the infimum over all positive radii.

theorem p117_l24 (s : Set E) (f : E → ℝ) (x : E) :
    Monotone (Spread s f x) ∧ Tendsto (Spread s f x) (𝓝[>] 0) (𝓝 (Osc s f x)) := by
  have m : Monotone (Spread s f x) := fun _ _ h =>
    ediam_mono (image_mono (inter_subset_inter (ball_subset_ball h) Subset.rfl))
  refine ⟨m,tendsto_order.mpr ⟨fun a h => ?_,fun b h => ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact h.trans_le (iInf_le_of_le r (iInf_le _ (show 0 < r from hr)))
  obtain ⟨r,d,k⟩ : ∃ r > 0, Spread s f x r < b := by
    simpa only [Osc,p117_l26,iInf_lt_iff,exists_prop] using! h
  filter_upwards [Ioo_mem_nhdsGT d] with y hy using (m hy.2.le).trans_lt k
abbrev SpreadLimit := @p117_l24 -- 117:24-29 Monotonicity in the radius gives the one-sided limit.

theorem p117_l23 : Osc univ (fun x : ℝ => 1/x) 0 = ∞ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro M
  refine le_iInf fun r => le_iInf fun h => ?_
  let y := min (r/2) (1/((M:ℝ)+1))
  have p : 0 < y := lt_min (half_pos h) (by positivity)
  have k : y ∈ ball (0:ℝ) r ∩ univ := by
    rw [mem_inter_iff,mem_ball,Real.dist_eq,sub_zero,abs_of_pos p]
    exact ⟨(min_le_left _ _).trans_lt (half_lt_self h),trivial⟩
  have u : (M:ℝ) ≤ 1/y := by
    apply le_trans (le_add_of_nonneg_right zero_le_one : (M:ℝ) ≤ M+1)
    rw [le_div_iff₀ p,mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (M:ℝ)+1)).mp (min_le_right _ _)
  have z : (0:ℝ) ∈ ball (0:ℝ) r ∩ univ := ⟨mem_ball_self h,trivial⟩
  have b := edist_le_ediam_of_mem (mem_image_of_mem (fun x : ℝ => 1/x) k)
    (mem_image_of_mem (fun x : ℝ => 1/x) z)
  rw [edist_dist,Real.dist_eq,div_zero,sub_zero,abs_of_pos (one_div_pos.mpr p)] at b
  rw [← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal u).trans b
abbrev InfiniteOscillation := p117_l23 -- 117:23-24 The reciprocal, set to zero at zero, has infinite oscillation there.

theorem proposition_10_4_1 (u : x ∈ s) : ContinuousWithinAt f s x ↔ Osc s f x = 0 := by
  constructor
  · intro c
    apply nonpos_iff_eq_zero.mp
    apply ENNReal.le_of_forall_pos_le_add
    intro ε h _
    rw [zero_add,← ENNReal.ofReal_coe_nnreal]
    obtain ⟨r,d,k⟩ := Metric.continuousWithinAt_iff.mp c _ (half_pos (NNReal.coe_pos.mpr h))
    apply iInf_le_of_le r
    apply iInf_le_of_le d
    apply ediam_image_le_iff.mpr
    intro y hy z hz
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    linarith [dist_triangle_right (f y) (f z) (f x),k hy.2 hy.1,k hz.2 hz.1]
  intro h
  apply Metric.continuousWithinAt_iff.mpr
  intro ε e
  have v : Osc s f x < ENNReal.ofReal ε := h.symm ▸ ENNReal.ofReal_pos.mpr e
  obtain ⟨r,d,k⟩ : ∃ r > 0, Spread s f x r < ENNReal.ofReal ε := by
    simpa only [Osc,p117_l26,iInf_lt_iff,exists_prop] using! v
  refine ⟨r,d,fun y hy l => ?_⟩
  have a := (ediam_image_le_iff.mp (show ediam (f '' (ball x r ∩ s)) ≤ Spread s f x r from le_rfl)
    y ⟨l,hy⟩ x ⟨mem_ball_self d,u⟩).trans_lt k
  rwa [edist_dist,ENNReal.ofReal_lt_ofReal_iff e] at a
abbrev OscillationCriterion := @proposition_10_4_1 -- 117:38-69 Zero oscillation characterizes continuity in the relative topology.

theorem p118_l09 (s : Set E) (f : E → ℝ) (ε : ℝ≥0∞) : IsOpen {x | Osc s f x < ε} := by
  apply Metric.isOpen_iff.mpr
  intro x hx
  obtain ⟨r,d,k⟩ : ∃ r > 0, Spread s f x r < ε := by
    simpa only [mem_setOf_eq,Osc,p117_l26,iInf_lt_iff,exists_prop] using! hx
  refine ⟨r/2,half_pos d,fun y hy => ?_⟩
  have m : ball y (r/2) ∩ s ⊆ ball x r ∩ s := by
    rintro z ⟨u,v⟩
    rw [mem_ball] at u hy
    exact ⟨show dist z x < r by linarith [dist_triangle z y x],v⟩
  exact lt_of_le_of_lt (iInf_le_of_le (r/2)
    (iInf_le_of_le (half_pos d) (ediam_mono (image_mono m)))) k
abbrev SmallOscillationOpen := @p118_l09 -- 118:9-27 A half-radius neighborhood retains the strict oscillation bound.
theorem proposition_10_4_2 (c : IsClosed s) (f : E → ℝ) (ε : ℝ≥0∞) :
    IsClosed {x ∈ s | ε ≤ Osc s f x} := by
  simpa [compl_setOf,not_lt,Set.inter_def] using c.inter (p118_l09 s f ε).isClosed_compl
abbrev LargeOscillationClosed := @proposition_10_4_2 -- 118:4-28 The high-oscillation subset of a closed domain is closed.

theorem p117_l31 (x : ℝ) :
    Osc univ ((range ((↑) : ℚ → ℝ)).indicator (fun _ => (1:ℝ))) x = 1 := by
  let f := (range ((↑) : ℚ → ℝ)).indicator (fun _ => (1:ℝ))
  apply le_antisymm
  · apply iInf_le_of_le (1:ℝ)
    apply iInf_le_of_le zero_lt_one
    apply ediam_image_le_iff.mpr
    intro y _ z _
    by_cases a : y ∈ range ((↑) : ℚ → ℝ) <;> by_cases b : z ∈ range ((↑) : ℚ → ℝ) <;>
      simp [a,b,edist_dist,Real.dist_eq]
  refine le_iInf fun r => le_iInf fun h => ?_
  obtain ⟨q,u,v⟩ := exists_rat_btwn (show x-r < x+r by linarith)
  obtain ⟨y,l,m⟩ := exists_irrational_btwn (show x-r < x+r by linarith)
  have a : (q:ℝ) ∈ ball x r ∩ univ := ⟨by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith,trivial⟩
  have b : y ∈ ball x r ∩ univ := ⟨by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith,trivial⟩
  have e := edist_le_ediam_of_mem (mem_image_of_mem f a) (mem_image_of_mem f b)
  have z : y ∉ range ((↑) : ℚ → ℝ) := l
  simpa [f,z,edist_dist,Real.dist_eq,Spread,p117_l10] using e
abbrev DirichletOscillation := p117_l31 -- 117:30-33 Every neighborhood contains both levels of the rational indicator.
end Osc

variable {ι : Type} [Fintype ι] {s t : Set (X ι)} {f g : X ι → ℝ}

theorem exercise_10_4_2 (r : Riemann s f) (q : Riemann s g) (a : ℝ) :
    Riemann s (fun x => a*f x) ∧ Riemann s (f+g) ∧ Riemann s (fun x => f x*g x) := by
  obtain ⟨l,d⟩ := proposition_10_1_10 r q a
  refine ⟨l.1,d.1,ofRegular r.1 (productLimit r.2.1 q.2.1) ?_⟩
  filter_upwards [regularOfRiemann r,regularOfRiemann q] with x u v hx using (u hx).mul (v hx)
abbrev RiemannAlgebra := @exercise_10_4_2 -- 121:36-38 Apply continuity outside the union of two exceptional sets.

theorem exercise_10_4_6 (r : Riemann s f) (q : Riemann s g) :
    Riemann s (fun x => max (f x) (g x)) ∧ Riemann s (fun x => min (f x) (g x)) := by
  obtain ⟨C,c,b⟩ := r.2.1
  obtain ⟨D,d,h⟩ := q.2.1
  constructor
  · refine ofRegular r.1 ⟨max C D,le_max_of_le_left c,fun x hx => ?_⟩ ?_
    · dsimp only; rcases max_choice (f x) (g x) with l|l <;> rw [l]
      · exact le_max_of_le_left (b x hx)
      exact le_max_of_le_right (h x hx)
    filter_upwards [regularOfRiemann r,regularOfRiemann q] with x u v hx using (u hx).sup (v hx)
  refine ofRegular r.1 ⟨max C D,le_max_of_le_left c,fun x hx => ?_⟩ ?_
  · dsimp only; rcases min_choice (f x) (g x) with l|l <;> rw [l]
    · exact le_max_of_le_left (b x hx)
    exact le_max_of_le_right (h x hx)
  filter_upwards [regularOfRiemann r,regularOfRiemann q] with x u v hx using (u hx).inf (v hx)
abbrev RiemannLattice := @exercise_10_4_6 -- 121:53-64 Both binary extrema remain integrable.

theorem p122_l04 (r : Riemann s f) :
    Riemann s (fun x => max (f x) 0) ∧ Riemann s (fun x => max (-f x) 0) ∧
    (∀ x, |f x| = max (f x) 0 + max (-f x) 0) ∧ (∀ x, f x = max (f x) 0 - max (-f x) 0) := by
  have h : Riemann s (fun x => -f x) := by simpa using (exercise_10_4_2 r r (-1)).1
  have z := (example_10_1_9 r.1 0).1
  refine ⟨(exercise_10_4_6 r z).1,(exercise_10_4_6 h z).1,?_,?_⟩ <;> intro x <;>
    rcases le_total (f x) 0 with v|v
  · rw [abs_of_nonpos v,max_eq_right v,max_eq_left (neg_nonneg.mpr v),zero_add]
  · rw [abs_of_nonneg v,max_eq_left v,max_eq_right (neg_nonpos.mpr v),add_zero]
  · rw [max_eq_right v,max_eq_left (neg_nonneg.mpr v),zero_sub,neg_neg]
  rw [max_eq_left v,max_eq_right (neg_nonpos.mpr v),sub_zero]
abbrev PositiveNegativeParts := @p122_l04 -- 122:4-13 Decompose both the absolute value and the original function.
theorem exercise_10_4_7 (r : Riemann s f) : Riemann s (fun x => |f x|) := by
  obtain ⟨a,b,e,_⟩ := p122_l04 r
  simp_rw [e]
  exact (exercise_10_4_2 a b 1).2.1
abbrev RiemannAbsolute := @exercise_10_4_7 -- 122:3-13 Add the integrable positive and negative parts.

theorem exercise_10_4_8_a {p q : X ι → X ι} {v : Set (X ι)} (hs : IsCompact s) (r : Riemann t f)
    (c : ContinuousOn p s) (m : MapsTo p s t) (k : t ⊆ v) (d : DifferentiableOn ℝ q v)
    (l : LeftInvOn q p s) : Riemann s (f ∘ p) := by
  obtain ⟨C,b,h⟩ := r.2.1
  have n := (theorem_10_4_3 r.1 r.2.1).mp r
  have z := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (d.mono (fun _ a => k a.1)) n
  apply ofRegular hs ⟨C,b,fun x hx => h _ (m hx)⟩
  filter_upwards [avoids z] with x u hx
  have w : ContinuousWithinAt f t (p x) := by
    by_contra bad; exact u ⟨p x,⟨m hx,bad⟩,l hx⟩
  exact w.comp (c x hx) m
abbrev RiemannComposition := @exercise_10_4_8_a -- 122:14-17 A differentiable left inverse sends the exceptional subset back to a null set.

theorem corollary_10_4_4 (r : Riemann s f) (q : Riemann s g) (a : ℝ) :
    (Riemann s (fun x => a*f x) ∧ Riemann s (f+g) ∧ Riemann s (fun x => f x*g x)) ∧
    (Riemann s (fun x => max (f x) (g x)) ∧ Riemann s (fun x => min (f x) (g x))) ∧
    Riemann s (fun x => |f x|) ∧
    (∀ (p q : X ι → X ι) (v : Set (X ι)), IsCompact t → ContinuousOn p t → MapsTo p t s →
      s ⊆ v → DifferentiableOn ℝ q v → LeftInvOn q p t → Riemann t (f ∘ p)) :=
  ⟨exercise_10_4_2 r q a,exercise_10_4_6 r q,exercise_10_4_7 r,
    fun _ _ _ k => exercise_10_4_8_a k r⟩
abbrev IntegrabilityRules := @corollary_10_4_4 -- 121:3-30 Algebra, lattice, absolute value and pullback by a diffeomorphism.

lemma compactChar (j : Jordan s) (c : IsCompact s) : OnRegion s f ↔ Riemann s f :=
  (regionChar j).trans ⟨fun h => ofRegular c h.1 h.2,fun h => ⟨h.2.1,regularOfRiemann h⟩⟩
theorem exercise_10_5_7 (j : Jordan s) (c : IsCompact s) (l : Jordan t) (k : IsCompact t)
    (r : OnRegion s f) (q : OnRegion s g) (a : ℝ) :
    (OnRegion s (fun x => a*f x) ∧ OnRegion s (f+g) ∧ OnRegion s (fun x => f x*g x)) ∧
    (OnRegion s (fun x => max (f x) (g x)) ∧ OnRegion s (fun x => min (f x) (g x))) ∧
    OnRegion s (fun x => |f x|) ∧
    (∀ (p q : X ι → X ι) (v : Set (X ι)), ContinuousOn p t → MapsTo p t s →
      s ⊆ v → DifferentiableOn ℝ q v → LeftInvOn q p t → OnRegion t (f ∘ p)) := by
  simp only [compactChar j c,compactChar l k] at r q ⊢
  obtain ⟨u,w,m,n⟩ := corollary_10_4_4 (t := t) r q a
  exact ⟨u,w,m,fun p b v => n p b v k⟩
abbrev CompactJordanRules := @exercise_10_5_7 -- 127:51-53 On compact Jordan domains the relative criterion transports all four rules.

theorem exercise_10_4_4 (r : Riemann s f) (q : Riemann s g) (n : volume t = 0)
    (e : EqOn f g (s \ t)) : RInt s f = RInt s g := by
  rw [bridge r,bridge q]; apply integral_congr_ae
  filter_upwards [ae_restrict_mem r.1.measurableSet,ae_restrict_of_ae (avoids n)]
    with x hx z using e ⟨hx,z⟩
abbrev IgnoreNullValues := @exercise_10_4_4 -- 121:43-48 With both integrals known to exist even a nonclosed null exception suffices.
theorem exercise_10_4_5_a (hs : IsCompact s) (b : Limited s f) (h : IsClosed t)
    (n : volume t = 0) (c : ContinuousOn f (s \ t)) : Riemann s f := by
  apply ofRegular hs b
  filter_upwards [avoids n] with x hx v
  exact (c x ⟨v,hx⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (h.isOpen_compl.mem_nhds hx)))
abbrev ClosedExceptionalSet := @exercise_10_4_5_a -- 121:49-50 Removing a closed null subset before testing continuity suffices.
theorem exercise_10_4_1 (c : IsCompact s) (n : volume (frontier s) = 0)
    (b : Limited s f) (h : Limited s g) (k : ContinuousOn f (interior s))
    (e : EqOn g f (interior s)) : Riemann s f ∧ Riemann s g ∧ RInt s f = RInt s g := by
  have a := exercise_10_4_5_a c b isClosed_frontier n (by rw [self_sdiff_frontier]; exact k)
  have d := exercise_10_4_5_a c h isClosed_frontier n
    (by rw [self_sdiff_frontier]; exact k.congr e)
  exact ⟨a,d,exercise_10_4_4 a d n (by rw [self_sdiff_frontier]; exact e.symm)⟩
abbrev BoundaryArbitrary := @exercise_10_4_1 -- 121:33-35 Any two bounded boundary prescriptions give the same integral on boxes and all compact null-frontier sets.

theorem exercise_10_4_13 (r : Riemann s f) (h : ∀ x ∈ s, 0 ≤ f x) (z : RInt s f = 0) :
    ∃ t ⊆ s, volume t = 0 ∧ ∀ x ∈ s \ t, f x = 0 := by
  have k : 0 ≤ᵐ[volume.restrict s] f := (ae_restrict_iff' r.1.measurableSet).mpr (Eventually.of_forall h)
  rw [bridge r] at z
  have e := (integral_eq_zero_iff_of_nonneg_ae k (integrable r)).mp z
  have v : ∀ᵐ x, x ∈ s → f x = 0 := (ae_restrict_iff' r.1.measurableSet).mp e
  exact ⟨{x ∈ s | f x ≠ 0},fun _ hx => hx.1,by simpa [ae_iff] using v,
    fun _ hx => by by_contra u; exact hx.2 ⟨hx.1,u⟩⟩
abbrev ZeroIntegralNonnegative := @exercise_10_4_13 -- 122:66-70 Nonnegative functions of integral zero vanish off a null subset.
theorem p122_l71_corrected (r : Riemann s f) (p : ∀ x ∈ s, 0 < f x) (m : volume s ≠ 0) :
    0 < RInt s f := by
  have h : 0 ≤ RInt s f := by rw [bridge r]; exact setIntegral_nonneg r.1.measurableSet fun x hx => (p x hx).le
  refine h.lt_of_ne fun z => ?_
  obtain ⟨_,_,n,e⟩ := exercise_10_4_13 r (fun x hx => (p x hx).le) z.symm
  exact m (measure_mono_null (fun x hx => by by_contra u; exact (p x hx).ne' (e x ⟨hx,u⟩)) n)
abbrev StrictOnPositiveVolume := @p122_l71_corrected -- 122:70-73 Require positive volume for the strict assertion.
theorem p122_l71_counterexample :
    (∀ _x ∈ Icc (0:X (Fin 1)) 0, (0:ℝ) < 1) ∧
    Riemann (Icc (0:X (Fin 1)) 0) (fun _ => 1) ∧ RInt (Icc (0:X (Fin 1)) 0) (fun _ => 1) = 0 :=
  ⟨fun _ _ => zero_lt_one,exercise_10_1_3 0 rfl ⟨1,zero_le_one,fun _ _ => by simp⟩⟩
abbrev PositiveOnPoint := p122_l71_counterexample -- 122:70-73 The constant one integrates to zero on a singleton box.

end Lebl.BasicAnalysis2.Chapter10
