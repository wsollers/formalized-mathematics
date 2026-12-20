import Lebl.BasicAnalysis1.Chapter03.Continuity
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Set Filter Real
open scoped Topology
variable {f g : ℝ → ℝ} {S A : Set ℝ} {c a b : ℝ}

theorem exercise_3_2_1 : Continuous (fun x : ℝ => x^2) := by
  refine continuous_iff_continuousAt.mpr fun c => Metric.continuousAt_iff.mpr fun ε e =>
    ⟨min 1 (ε/(2*|c|+1)),by positivity,fun x h => ?_⟩
  rw [Real.dist_eq] at h ⊢
  exact (p115_l07 e h).2
abbrev DirectSquareContinuity := exercise_3_2_1
theorem exercise_3_2_2 : ContinuousOn (fun x : ℝ => 1/x) (Ioi 0) := by
  intro c m
  have u : 0 < c := m
  refine (definition_3_2_1 m).mpr fun ε e =>
    ⟨min (c/2) (ε*(c/2*c)),by positivity,fun x mx h => ?_⟩
  have v : 0 < x := mx
  obtain ⟨l,r⟩ := lt_min_iff.mp h
  have k : c/2 < x := by linarith [(abs_lt.mp l).1]
  rw [show 1/x - 1/c = (c-x)/(x*c) by field_simp,abs_div,abs_sub_comm,abs_of_pos (mul_pos v u)]
  exact (div_lt_iff₀ (mul_pos v u)).mpr (r.trans (by gcongr))
abbrev DirectReciprocalContinuity := exercise_3_2_2

open Classical in
def splitSquare (x : ℝ) := if x ∈ rationals then x else x^2
theorem exercise_3_2_3 : ContinuousAt splitSquare 1 ∧ ¬ContinuousAt splitSquare 2 := by
  classical
  constructor
  · refine Metric.continuousAt_iff.mpr fun ε e =>
      ⟨min ε (min 1 (ε / (2*|(1:ℝ)|+1))),by positivity,fun x h => ?_⟩
    rw [Real.dist_eq] at h ⊢
    have q : splitSquare 1 = 1 := by unfold splitSquare; split <;> norm_num
    rw [q,splitSquare]
    split
    · exact (lt_min_iff.mp h).1
    · simpa using (p115_l07 e (lt_min_iff.mp h).2).2
  · intro h
    obtain ⟨δ,d,k⟩ := Metric.continuousAt_iff.mp h 1 zero_lt_one
    obtain ⟨x,i,l,r⟩ := exists_irrational_btwn (lt_add_of_pos_right 2 d)
    have z := k (show dist x 2 < δ by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
    have a : (2 : ℝ) ∈ rationals := ⟨2,by norm_num⟩
    rw [Real.dist_eq,splitSquare,if_neg (show x ∉ rationals from i),splitSquare,if_pos a] at z
    nlinarith [(abs_lt.mp z).2]
abbrev DirectRationalSplit := exercise_3_2_3

theorem waveAt (e : c ≠ 0) : ContinuousAt wave c :=
  continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id e)
theorem exercise_3_2_4 : wave 0 = 0 ∧ ¬Continuous wave ∧ ∀ x, ContinuousAt wave x ↔ x ≠ 0 := by
  have bad : ¬ContinuousAt wave 0 := fun h => example_3_1_8.1 ⟨_,h.continuousWithinAt⟩
  exact ⟨by simp [wave],fun h => bad h.continuousAt,fun _ =>
    ⟨fun h e => bad (e ▸ h),waveAt⟩⟩
abbrev SineWithOriginValue := exercise_3_2_4
theorem exercise_3_2_5 : Continuous (fun x => x * wave x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    apply (continuousWithinAt_univ _ _).mp
    rw [punctContinuous,zero_mul]
    exact example_3_1_8.2
  exact continuousAt_id.mul (waveAt h)
abbrev DampedSineContinuous := exercise_3_2_5
abbrev exercise_3_2_6 := @proposition_3_2_5
abbrev ArithmeticContinuityProof := @exercise_3_2_6
theorem p122_l31 (s : A ⊆ S) (h : AmbientOn f S A) : ContinuousOn f A :=
  fun x m => (h x m).mono s
abbrev RestrictAmbientContinuity := @p122_l31
theorem exercise_3_2_7 (s : A ⊆ S) (h : ContinuousOn f S) : ContinuousOn f A := h.mono s
abbrev RestrictContinuousFunction := @exercise_3_2_7
theorem exercise_3_2_8 (e : 0 < a) (_ : Ioo (c-a) (c+a) ⊆ S)
    (h : ContinuousWithinAt f (Ioo (c-a) (c+a)) c) : ContinuousWithinAt f S c :=
  (h.continuousAt (Ioo_mem_nhds (sub_lt_self _ e) (lt_add_of_pos_right _ e))).continuousWithinAt
abbrev LiftLocalContinuity := @exercise_3_2_8
theorem exercise_3_2_9 : ∃ f g : ℝ → ℝ, Continuous (f+g) ∧
    (∀ x, ¬ContinuousAt f x) ∧ ∀ x, ¬ContinuousAt g x := by
  refine ⟨dirichlet,-dirichlet,by rw [add_neg_cancel]; exact continuous_const,
    example_3_2_11,fun x h => example_3_2_11 x ?_⟩
  simpa using h.neg
abbrev CancelNowhereContinuous := exercise_3_2_9
theorem exercise_3_2_10 (u : Continuous f) (v : Continuous g) (q : ∀ r : ℚ, f r = g r) :
    ∀ x, f x = g x := by
  intro x
  obtain ⟨w,m,t⟩ := p126_l24_corrected x
  exact tendsto_nhds_unique (u.continuousAt.tendsto.comp t)
    ((v.continuousAt.tendsto.comp t).congr' (Eventually.of_forall fun n => by
      obtain ⟨r,e⟩ := m n
      simp only [Function.comp_apply,← e,q]))
abbrev RationalAgreement := @exercise_3_2_10
theorem exercise_3_2_11 (u : Continuous f) (p : 0 < f c) :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Ioo (c-a) (c+a), 0 < f x := by
  obtain ⟨a,e,k⟩ := Metric.mem_nhds_iff.mp (u.continuousAt.preimage_mem_nhds (Ioi_mem_nhds p))
  exact ⟨a,e,fun x hx => k (show x ∈ Metric.ball c a by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hx.1,hx.2])⟩
abbrev PositiveNeighborhood := @exercise_3_2_11
theorem exercise_3_2_12 (f : ℤ → ℝ) : Continuous f := continuous_of_discreteTopology
abbrev ContinuousIntegerFunctions := exercise_3_2_12
theorem exercise_3_2_13 (m : c ∈ S) (h : ∀ u : ℕ → ℝ, (∀ n, u n ∈ S) →
    Tendsto u atTop (𝓝 c) → ∃ L, Tendsto (f ∘ u) atTop (𝓝 L)) : ContinuousWithinAt f S c := by
  refine (proposition_3_2_2 m).2.2.mpr fun u hu t => ?_
  have w : Tendsto (weave u (fun _ => c)) atTop (𝓝 c) := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    obtain ⟨N,k⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp t ε e)
    refine eventually_atTop.mpr ⟨2*N,fun n hn => ?_⟩
    unfold weave; split
    · exact k _ (by omega)
    simpa using e
  obtain ⟨L,l⟩ := h _ (fun n => by unfold weave; split; exact hu _; exact m) w
  obtain ⟨r,s⟩ := weaveTraces l
  have eq : L = f c := tendsto_nhds_unique s tendsto_const_nhds
  rwa [← eq]
abbrev ImageConvergenceCriterion := @exercise_3_2_13

theorem exercise_3_2_14 (u : ContinuousOn f (Icc (-1) 0)) (v : ContinuousOn g (Icc 0 1))
    (q : f 0 = g 0) : ContinuousOn (fun x => if x ≤ 0 then f x else g x) (Icc (-1) 1) := by
  let h := fun x => if x ≤ 0 then f x else g x
  have l : ContinuousOn h (Icc (-1) 0) := u.congr fun _ hx => if_pos hx.2
  have r : ContinuousOn h (Icc 0 1) := by
    apply v.congr
    intro x hx
    rcases hx.1.eq_or_lt with e|e
    · subst x; simpa [h] using q
    exact if_neg e.not_ge
  apply (l.union_of_isClosed r isClosed_Icc isClosed_Icc).mono
  exact fun x hx => (le_total x 0).imp (fun k => ⟨hx.1,k⟩) (fun k => ⟨k,hx.2⟩)
abbrev GlueAtZero := @exercise_3_2_14
theorem exercise_3_2_15 (v : Continuous g) (z : g 0 = 0)
    (b : ∀ x y, |f x-f y| ≤ g (x-y)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun c => Metric.continuousAt_iff.mpr fun ε e => ?_
  obtain ⟨δ,d,k⟩ := Metric.continuousAt_iff.mp (v.continuousAt (x := 0)) ε e
  refine ⟨δ,d,fun x h => ?_⟩
  rw [Real.dist_eq] at h ⊢
  have w := k (show dist (x-c) 0 < δ by simpa [Real.dist_eq] using h)
  rw [Real.dist_eq,z,sub_zero] at w
  exact (b x c).trans_lt ((le_abs_self _).trans_lt w)
abbrev ContinuousModulus := @exercise_3_2_15

theorem p128_l51 (u : ContinuousAt f 0) (h : ∀ x y, f (x+y) = f x + f y) :
    (∀ n : ℕ, ∀ x, f (n*x) = n*f x) ∧ Continuous f ∧
    ∀ r : ℚ, r ≠ 0 → f r / r = f 1 := by
  have z : f 0 = 0 := by simpa using (h 0 0).symm
  let F : ℝ →+ ℝ := ⟨⟨f,z⟩,h⟩
  refine ⟨fun n x => ?_,?_,fun r hr => ?_⟩
  · simpa [nsmul_eq_mul] using! map_nsmul F n x
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    have t : Tendsto (fun y : ℝ => y-x) (𝓝 x) (𝓝 0) := by
      simpa using (show Tendsto (fun y => y) (𝓝 x) (𝓝 x) from Filter.tendsto_id).sub_const x
    have v := (u.tendsto.comp t).add_const (f x)
    simpa [Function.comp_def,z,← h] using! v
  · rw [div_eq_iff (by exact_mod_cast hr : (r : ℝ) ≠ 0),mul_comm]
    simpa [smul_eq_mul] using! map_ratCast_smul F ℝ ℝ r (1:ℝ)
abbrev AdditiveHint := @p128_l51
theorem exercise_3_2_16 (u : ContinuousAt f 0) (h : ∀ x y, f (x+y) = f x + f y) :
    ∃ a, ∀ x, f x = a*x := by
  obtain ⟨_,v,k⟩ := p128_l51 u h
  refine ⟨f 1,exercise_3_2_10 v (continuous_const.mul continuous_id) fun q => ?_⟩
  by_cases e : q = 0
  · subst q
    have z := h 0 0
    simp only [add_zero] at z
    simp only [Rat.cast_zero,mul_zero]
    linarith
  exact (div_eq_iff (by exact_mod_cast e : (q : ℝ) ≠ 0)).mp (k q e)
abbrev AdditiveContinuousLinear := @exercise_3_2_16
theorem exercise_3_2_17 (u : ContinuousOn f S) (v : ContinuousOn g S) :
    ContinuousOn (fun x => max (f x) (g x)) S ∧ ContinuousOn (fun x => min (f x) (g x)) S :=
  ⟨u.sup v,u.inf v⟩
abbrev ContinuousLatticeOperations := @exercise_3_2_17

theorem exercise_3_2_18 (u : AmbientOn f (Icc (-1) 1) (Icc (-1) 1 \ {0}))
    (e : 0 < a) (_ : a < 1) : ∃ g, ContinuousOn g (Icc (-1) 1) ∧
    EqOn f g (Icc (-1) (-a) ∪ Icc a 1) ∧ ∀ x ∈ Icc (-1) 1, |g x| ≤ |f x| := by
  let w := fun x : ℝ => min 1 (max 0 ((|x|-a/2)/(a/2)))
  have v : Continuous w :=
    continuous_const.min (continuous_const.max ((continuous_id.abs.sub continuous_const).div_const _))
  refine ⟨fun x => w x * f x,?_,?_,?_⟩
  · intro x hx
    by_cases h : x = 0
    · subst x
      have z : (fun x => w x * f x) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0:ℝ) (half_pos e)] with x k
        rw [Metric.mem_ball,Real.dist_eq,sub_zero] at k
        simp [w,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr k.le) (half_pos e).le)]
      exact (continuousAt_const.congr_of_eventuallyEq z).continuousWithinAt
    exact v.continuousWithinAt.mul (u x ⟨hx,h⟩)
  · intro x hx
    have d : a ≤ |x| := by
      rcases hx with h|h
      · linarith [h.2,neg_le_abs x]
      exact h.1.trans (le_abs_self _)
    have k : 1 ≤ max 0 ((|x|-a/2)/(a/2)) :=
      le_max_of_le_right ((le_div_iff₀ (half_pos e)).mpr (by linarith))
    simp [w,min_eq_left k]
  · intro x _
    rw [abs_mul,abs_of_nonneg (show 0 ≤ w x from le_min zero_le_one (le_max_left ..))]
    exact mul_le_of_le_one_left (abs_nonneg _) (min_le_left ..)
abbrev ContinuousMinorantCutoff := @exercise_3_2_18

theorem p129_l18_counterexample (a : ℝ) : a ∈ Icc a a ∧ a-a = 0 ∧
    ∃ f : ℝ → ℝ, ConvexOn ℝ univ f ∧
      ¬ f a ≤ f a*((a-a)/(a-a)) + f a*((a-a)/(a-a)) :=
  ⟨⟨le_rfl,le_rfl⟩,sub_self _,fun _ => 1,convexOn_const _ convex_univ,by simp⟩
abbrev DegenerateChord := p129_l18_counterexample
theorem p129_l18_corrected (hs : Convex ℝ S) : ConvexOn ℝ S f ↔
    ∀ a ∈ S, ∀ b ∈ S, a < b → ∀ x ∈ Icc a b,
      f x ≤ f a*((b-x)/(b-a)) + f b*((x-a)/(b-a)) := by
  rw [convexOn_iff_slope_mono_adjacent]
  constructor
  · rintro ⟨_,h⟩ a m b n e x ⟨l,r⟩
    have p := sub_pos.mpr e
    rcases l.eq_or_lt with q|q
    · subst x; simp [p.ne']
    rcases r.eq_or_lt with w|w
    · subst x; simp [p.ne']
    have k := (div_le_div_iff₀ (sub_pos.mpr q) (sub_pos.mpr w)).mp (h m n q w)
    field_simp
    nlinarith
  · refine fun h => ⟨hs,fun a x b m n q w => ?_⟩
    have k := h a m b n (q.trans w) x ⟨q.le,w.le⟩
    have p := sub_pos.mpr (q.trans w)
    field_simp at k
    apply (div_le_div_iff₀ (sub_pos.mpr q) (sub_pos.mpr w)).mpr
    nlinarith
abbrev NondegenerateChordCriterion := @p129_l18_corrected
theorem exercise_3_2_19_a (h : ConvexOn ℝ (Ioo a b) f) : ContinuousOn f (Ioo a b) :=
  h.continuousOn isOpen_Ioo
abbrev ConvexOpenContinuity := @exercise_3_2_19_a
theorem exercise_3_2_19_b : ConvexOn ℝ (Icc 0 1) spike ∧ ¬ContinuousOn spike (Icc 0 1) := by
  constructor
  · refine (p129_l18_corrected (convex_Icc 0 1)).mpr fun a ha b hb e x hx => ?_
    by_cases z : x = 0
    · subst x
      have h := le_antisymm hx.1 ha.1
      subst a; simp [spike,e.ne']
    rw [spike,if_neg z]
    have k (y) : 0 ≤ spike y := by unfold spike; split <;> norm_num
    exact add_nonneg (mul_nonneg (k a) (div_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr e.le)))
      (mul_nonneg (k b) (div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr e.le)))
  · intro h
    have a := h 0 (left_mem_Icc.mpr zero_le_one)
    have t : Limit (Icc 0 1) spike 0 0 := exercise_3_1_6 (subset_univ _)
      exercise_3_1_7.1 (clusterReal _) spikeLimit
    have := proposition_3_1_4 exercise_3_1_7.1 (punctContinuous.mp a) t
    simp [spike] at this
abbrev ConvexEndpointException := exercise_3_2_19_b

end Lebl.BasicAnalysis1.Chapter03
