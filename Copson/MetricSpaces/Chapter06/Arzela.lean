import Copson.MetricSpaces.Chapter06.Nets
import Copson.MetricSpaces.Chapter04.UniformFunctions
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

noncomputable section
open Set Metric Filter Topology
namespace Copson.MetricSpaces.Chapter06
variable {a b ε : ℝ} {family : Set C(Icc a b, ℝ)}

abbrev p086_l31 := @Chapter01.p007_l14
abbrev ContinuousIntervalSupDistance := @p086_l31

theorem p087_l02 (a b : ℝ) : CompleteSpace C(Icc a b, ℝ) :=
  (Chapter04.p063_l21 a b).1
abbrev CompleteUniformFunctionSpace := p087_l02

theorem p087_l03 (ordered : a ≤ b) (bound : ℝ) :
    ∃ f : C(Icc a b, ℝ), bound < dist f 0 := by
  let f := ContinuousMap.const (Icc a b) (|bound| + 1)
  have estimate := ContinuousMap.dist_apply_le_dist (f := f) (g := 0)
    (⟨a, left_mem_Icc.mpr ordered⟩ : Icc a b)
  change dist (|bound| + 1) (0 : ℝ) ≤ dist f 0 at estimate
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at estimate
  exact ⟨f, by linarith [le_abs_self bound]⟩
abbrev NoUniformBoundOnAllFunctions := @p087_l03

theorem p087_l02_b (ordered : a ≤ b) :
    ¬ Bornology.IsBounded (univ : Set C(Icc a b, ℝ)) ∧ ¬ CompactSpace C(Icc a b, ℝ) := by
  have unbounded : ¬ Bornology.IsBounded (univ : Set C(Icc a b, ℝ)) := by
    intro bounded
    obtain ⟨bound, inside⟩ := bounded.subset_closedBall 0
    obtain ⟨f, large⟩ := p087_l03 ordered bound
    exact large.not_ge (mem_closedBall.mp (inside (mem_univ f)))
  exact ⟨unbounded, fun compact => unbounded compact.isCompact_univ.isBounded⟩
abbrev FullFunctionSpaceUnboundedAndNoncompact := @p087_l02_b

abbrev p087_l07 (family : Set C(Icc a b, ℝ)) :=
  UniformEquicontinuous (fun f : family => fun x => f.val x)
abbrev EquicontinuousFamily (family : Set C(Icc a b, ℝ)) := p087_l07 family

theorem p087_l08 : EquicontinuousFamily family ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x y : Icc a b, |x.val - y.val| < δ →
      ∀ f ∈ family, |f x - f y| < ε := by
  rw [EquicontinuousFamily, p087_l07, Metric.uniformEquicontinuous_iff]
  simp only [Subtype.dist_eq, Real.dist_eq, Subtype.forall]
abbrev CommonModulusForAllFunctions := @p087_l08

theorem p087_l13 (compact : IsCompact family) :
    CompleteSpace family ∧ TotallyBounded family ∧ Bornology.IsBounded family ∧
      ∀ ε > 0, ∃ centers ⊆ family, centers.Finite ∧ family ⊆ ⋃ f ∈ centers, ball f ε := by
  letI : CompactSpace family := isCompact_iff_compactSpace.mp compact
  exact ⟨inferInstance, compact.totallyBounded, compact.isBounded,
    finite_approx_of_totallyBounded compact.totallyBounded⟩
abbrev CompactFamilyHasInternalNets := @p087_l13

theorem p087_l17 {centers : Set C(Icc a b, ℝ)} (net : family ⊆ ⋃ f ∈ centers, ball f ε)
    {g : C(Icc a b, ℝ)} (member : g ∈ family) :
    ∃ f ∈ centers, (⨆ t, |g t - f t|) < ε := by
  obtain ⟨f, selected, close⟩ := mem_iUnion₂.mp (net member)
  exact ⟨f, selected, by rw [← Chapter01.p007_l14]; exact mem_ball.mp close⟩
abbrev NetApproximatesInSupremum := @p087_l17

theorem p087_l21 (f : C(Icc a b, ℝ)) : UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous f.continuous
abbrev CenterUniformlyContinuous := @p087_l21

theorem p087_l24 {centers : Set C(Icc a b, ℝ)} (finite : centers.Finite) (positive : 0 < ε) :
    ∃ δ > 0, ∀ f ∈ centers, ∀ x y, dist x y < δ → dist (f x) (f y) < ε := by
  classical
  rcases centers.eq_empty_or_nonempty with empty | inhabited
  · exact ⟨1, one_pos, by simp [empty]⟩
  have modulus (f : C(Icc a b, ℝ)) :
      ∃ r > 0, ∀ x y, dist x y < r → dist (f x) (f y) < ε := by
    obtain ⟨r, large, works⟩ := Metric.uniformContinuous_iff.mp (p087_l21 f) ε positive
    exact ⟨r, large, fun _ _ close => works close⟩
  choose radius large works using modulus
  obtain ⟨center, _, least⟩ := finite.toFinset.exists_min_image radius
    (finite.toFinset_nonempty.mpr inhabited)
  exact ⟨radius center, large center, fun f member x y close =>
    works f x y (close.trans_le (least f (finite.mem_toFinset.mpr member)))⟩
abbrev MinimumRadiusForFiniteFamily := @p087_l24

theorem p087_l25 {f g : C(Icc a b, ℝ)} {x y : Icc a b} (near : dist f g < ε)
    (oscillation : dist (g x) (g y) < ε) : dist (f x) (f y) < 3 * ε := by
  have left := (ContinuousMap.dist_apply_le_dist (f := f) (g := g) x).trans_lt near
  have right := (ContinuousMap.dist_apply_le_dist (f := f) (g := g) y).trans_lt near
  rw [dist_comm (f y)] at right
  linarith [dist_triangle (f x) (g x) (f y), dist_triangle (g x) (g y) (f y)]
abbrev ThreeTermOscillationEstimate := @p087_l25

theorem p087_l28 (total : TotallyBounded family) : EquicontinuousFamily family := by
  apply Metric.uniformEquicontinuous_iff.mpr
  intro ε positive
  have third : 0 < ε / 3 := by positivity
  obtain ⟨centers, _, finite, covers⟩ := finite_approx_of_totallyBounded total _ third
  obtain ⟨δ, large, small⟩ := p087_l24 finite third
  refine ⟨δ, large, fun x y close f => ?_⟩
  obtain ⟨center, member, near⟩ := mem_iUnion₂.mp (covers f.property)
  have estimate := p087_l25 (mem_ball.mp near) (small center member x y close)
  exact estimate.trans_le (by linarith)
abbrev TotalBoundednessYieldsCommonModulus := @p087_l28

theorem p087_l29 (bounded : Bornology.IsBounded family) :
    ∃ bound : ℝ, ∀ f ∈ family, (⨆ t, |f t|) ≤ bound ∧ ∀ t, |f t| ≤ bound := by
  obtain ⟨bound, controls⟩ := isBounded_iff_forall_norm_le.mp bounded
  refine ⟨bound, fun f member => ⟨?_, fun t => ?_⟩⟩
  · simpa only [← dist_zero_right, Chapter01.p007_l14, ContinuousMap.zero_apply, sub_zero]
      using controls f member
  · simpa only [Real.norm_eq_abs] using (f.norm_coe_le_norm t).trans (controls f member)
abbrev UniformBoundFromMetricBound := @p087_l29

theorem p087_l05 : IsCompact family ↔
    IsClosed family ∧ Bornology.IsBounded family ∧ EquicontinuousFamily family := by
  constructor
  · exact fun compact => ⟨compact.isClosed, compact.isBounded, p087_l28 compact.totallyBounded⟩
  · rintro ⟨closed, bounded, common⟩
    obtain ⟨bound, controls⟩ := p087_l29 bounded
    let identify := (ContinuousMap.isometryEquivBoundedOfCompact (Icc a b) ℝ).toHomeomorph
    apply identify.isCompact_image.mp
    refine BoundedContinuousFunction.arzela_ascoli₂ (Icc (-bound) bound) isCompact_Icc _
      (identify.isClosed_image.mpr closed) ?_ ?_
    · rintro _ x ⟨f, member, rfl⟩
      exact abs_le.mp ((controls f member).2 x)
    · apply UniformEquicontinuous.equicontinuous
      apply Metric.uniformEquicontinuous_iff.mpr
      intro ε positive
      obtain ⟨δ, large, works⟩ := Metric.uniformEquicontinuous_iff.mp common ε positive
      refine ⟨δ, large, ?_⟩
      rintro x y close ⟨_, f, member, rfl⟩
      exact works x y close ⟨f, member⟩
abbrev ArzelaCompactnessCriterion := @p087_l05

theorem p088_l05 (terms : ℕ → C(Icc a b, ℝ)) (limit : C(Icc a b, ℝ)) :
    Tendsto terms atTop (𝓝 limit) ↔ TendstoUniformly (fun n t => terms n t) limit atTop :=
  ContinuousMap.tendsto_iff_tendstoUniformly
abbrev FunctionSpaceConvergenceIsUniform := @p088_l05

theorem p088_l02 (closed : IsClosed family) (bounded : Bornology.IsBounded family)
    (common : EquicontinuousFamily family) {terms : ℕ → C(Icc a b, ℝ)}
    (inside : ∀ n, terms n ∈ family) :
    ∃ limit ∈ family, ∃ indices : ℕ → ℕ, StrictMono indices ∧
      TendstoUniformly (fun n t => terms (indices n) t) limit atTop := by
  obtain ⟨limit, member, indices, increasing, converges⟩ :=
    (p087_l05.mpr ⟨closed, bounded, common⟩).tendsto_subseq inside
  exact ⟨limit, member, indices, increasing, (p088_l05 _ _).mp converges⟩
abbrev UniformSelectionInClosedBoundedEquicontinuousFamily := @p088_l02

end Copson.MetricSpaces.Chapter06
