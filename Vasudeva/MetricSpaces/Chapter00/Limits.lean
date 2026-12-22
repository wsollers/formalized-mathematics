import Vasudeva.MetricSpaces.Chapter00.Sequences
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.NormNum

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter00
open Set Filter Topology

variable {S : Set ℝ} {f : ℝ → ℝ} {a b limit : ℝ}

abbrev p015_l08 (S : Set ℝ) (a : ℝ) := AccPt a (𝓟 S)
abbrev LimitPoint := p015_l08

theorem p015_l09 (S : Set ℝ) (a : ℝ) : LimitPoint S a ↔
    ∀ ε > 0, ∃ x ∈ Ioo (a - ε) (a + ε), x ∈ S ∧ x ≠ a := by
  rw [LimitPoint, p015_l08, accPt_iff_nhds]
  constructor
  · intro point ε positive
    obtain ⟨x, ⟨nearby, member⟩, distinct⟩ := point _ (Metric.ball_mem_nhds a positive)
    exact ⟨x, Real.ball_eq_Ioo a ε ▸ nearby, member, distinct⟩
  · intro point neighborhood large
    obtain ⟨ε, positive, inside⟩ := Metric.mem_nhds_iff.mp large
    rw [Real.ball_eq_Ioo] at inside
    obtain ⟨x, nearby, member, distinct⟩ := point ε positive
    exact ⟨x, ⟨inside nearby, member⟩, distinct⟩
abbrev LimitPointByIntervals := p015_l09

theorem p015_l10 (f : ℝ → ℝ) (S : Set ℝ) (a limit : ℝ) :
    Tendsto f (𝓝[S \ {a}] a) (𝓝 limit) ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, 0 < |x - a| → |x - a| < δ → |f x - limit| < ε := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [Real.dist_eq, Set.mem_sdiff, mem_singleton_iff, abs_pos, sub_ne_zero, and_imp]
abbrev DeletedLimitCriterion := p015_l10

theorem p015_l19 {g : ℝ → ℝ} (agree : EqOn f g (S \ {a})) :
    Tendsto f (𝓝[S \ {a}] a) (𝓝 limit) ↔ Tendsto g (𝓝[S \ {a}] a) (𝓝 limit) :=
  tendsto_congr' (eventually_mem_nhdsWithin.mono fun _ member => agree member)
abbrev CentreValueIrrelevant := @p015_l19

theorem p015_l20 {other : ℝ} (point : LimitPoint S a)
    (first : Tendsto f (𝓝[S \ {a}] a) (𝓝 limit))
    (second : Tendsto f (𝓝[S \ {a}] a) (𝓝 other)) : limit = other := by
  haveI := accPt_principal_iff_nhdsWithin.mp point
  exact tendsto_nhds_unique first second
abbrev UniqueDeletedLimit := @p015_l20

private theorem withinBySequences (f : ℝ → ℝ) (S : Set ℝ) (a limit : ℝ) :
    Tendsto f (𝓝[S] a) (𝓝 limit) ↔
    ∀ x : RealSequence, (∀ n, x n ∈ S) → Tendsto x atTop (𝓝 a) →
      Tendsto (f ∘ x) atTop (𝓝 limit) := by
  constructor
  · intro tends x inside converges
    exact tends.comp (tendsto_nhdsWithin_iff.mpr ⟨converges, Eventually.of_forall inside⟩)
  · intro test
    apply tendsto_iff_seq_tendsto.mpr
    intro x tends
    obtain ⟨converges, inside⟩ := tendsto_nhdsWithin_iff.mp tends
    obtain ⟨start, tail⟩ := eventually_atTop.mp inside
    apply (tendsto_add_atTop_iff_nat start).mp
    exact test (fun n => x (n + start)) (fun n => tail _ (Nat.le_add_left _ _))
      (converges.comp (tendsto_add_atTop_nat start))

theorem proposition_0_5_1 (f : ℝ → ℝ) (point : LimitPoint S a) (limit : ℝ) :
    Tendsto f (𝓝[S \ {a}] a) (𝓝 limit) ↔ ∀ x : RealSequence,
      (∀ n, x n ∈ S ∧ x n ≠ a) → Tendsto x atTop (𝓝 a) →
      Tendsto (f ∘ x) atTop (𝓝 limit) :=
  withinBySequences f (S \ {a}) a limit
abbrev SequentialLimitTest := @proposition_0_5_1

theorem p015_l26 (f : ℝ → ℝ) (S : Set ℝ) :
    ContinuousOn f S ↔ ∀ a ∈ S, ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ S, |x - a| < δ → |f x - f a| < ε := by
  simp only [ContinuousOn, ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds, Real.dist_eq]
abbrev ContinuityOnDomain := p015_l26

theorem p015_l32 (f : ℝ → ℝ) (member : a ∈ S) (point : LimitPoint S a) :
    ContinuousWithinAt f S a ↔ Tendsto f (𝓝[S \ {a}] a) (𝓝 (f a)) :=
  continuousWithinAt_sdiff_self.symm
abbrev ContinuityByDeletedLimit := @p015_l32

theorem proposition_0_5_2 (f : ℝ → ℝ) (member : a ∈ S) (point : LimitPoint S a) :
    ContinuousWithinAt f S a ↔ ∀ x : RealSequence, (∀ n, x n ∈ S ∧ x n ≠ a) →
      Tendsto x atTop (𝓝 a) → Tendsto (f ∘ x) atTop (𝓝 (f a)) :=
  (p015_l32 f member point).trans (proposition_0_5_1 f point (f a))
abbrev SequentialContinuityTest := @proposition_0_5_2

theorem p015_l39 (f : ℝ → ℝ) (S : Set ℝ) :
    (ContinuousOn f S ↔ ∀ a ∈ S, ∀ x : RealSequence, (∀ n, x n ∈ S) →
      Tendsto x atTop (𝓝 a) → Tendsto (f ∘ x) atTop (𝓝 (f a))) ∧
    (ContinuousOn f S ↔ ∀ a ∈ S, ∀ x : RealSequence, (∀ n, x n ∈ S) →
      Tendsto x atTop (𝓝 a) → Converges (f ∘ x)) := by
  have preserves : ContinuousOn f S ↔ ∀ a ∈ S, ∀ x : RealSequence, (∀ n, x n ∈ S) →
      Tendsto x atTop (𝓝 a) → Tendsto (f ∘ x) atTop (𝓝 (f a)) :=
    forall_congr' fun a => forall_congr' fun _ => withinBySequences f S a (f a)
  refine ⟨preserves, fun continuous a member x inside tends =>
    ⟨f a, preserves.mp continuous a member x inside tends⟩, ?_⟩
  intro mapsConvergent
  apply preserves.mpr
  intro a member x inside tends
  let alternating := fun n : ℕ => if n % 2 = 0 then x (n / 2) else a
  have contained (n : ℕ) : alternating n ∈ S := by
    unfold alternating
    split
    · exact inside _
    · exact member
  have approaches : Tendsto alternating atTop (𝓝 a) := by
    apply (p013_l36 _ _).mpr
    intro ε positive
    obtain ⟨start, close⟩ := (p013_l36 _ _).mp tends ε positive
    refine ⟨2 * start, fun n later => ?_⟩
    unfold alternating
    split
    · exact close _ (by omega)
    · simpa using positive
  have cauchy := (proposition_0_4_3 _).mp (mapsConvergent a member alternating contained approaches)
  apply (p013_l36 _ _).mpr
  intro ε positive
  obtain ⟨start, close⟩ := (p014_l22 _).mp cauchy ε positive
  refine ⟨start, fun n later => ?_⟩
  have paired := close (2*n) (by omega) (2*n+1) (by omega)
  have evenTerm : alternating (2*n) = x n := by
    unfold alternating
    rw [if_pos (by omega), show 2*n / 2 = n by omega]
  have oddTerm : alternating (2*n+1) = a := if_neg (by omega)
  simpa only [Function.comp_apply, evenTerm, oddTerm] using paired
abbrev PreservesDomainLimits := p015_l39

theorem proposition_0_5_3 (interval : OrdConnected S) (continuous : ContinuousOn f S)
    (left : a ∈ S) (right : b ∈ S)
    (between : limit ∈ Ioo (f a) (f b) ∨ limit ∈ Ioo (f b) (f a)) :
    ∃ c ∈ S, (c ∈ Ioo a b ∨ c ∈ Ioo b a) ∧ f c = limit := by
  rcases le_total a b with increasing | decreasing
  · have inside := interval.out left right
    obtain ⟨c, interior, value⟩ := between.elim
      (fun member => intermediate_value_Ioo increasing (continuous.mono inside) member)
      (fun member => intermediate_value_Ioo' increasing (continuous.mono inside) member)
    exact ⟨c, inside (Ioo_subset_Icc_self interior), Or.inl interior, value⟩
  · have inside := interval.out right left
    obtain ⟨c, interior, value⟩ := between.elim
      (fun member => intermediate_value_Ioo' decreasing (continuous.mono inside) member)
      (fun member => intermediate_value_Ioo decreasing (continuous.mono inside) member)
    exact ⟨c, inside (Ioo_subset_Icc_self interior), Or.inr interior, value⟩
abbrev IntermediateValueEitherOrientation := @proposition_0_5_3

def p016_l08 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (S : Set ℝ) :=
  ∀ x ∈ S, Tendsto (fun n => F n x) atTop (𝓝 (f x))
abbrev PointwiseLimit := p016_l08

theorem p016_l14 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (S : Set ℝ) :
    PointwiseLimit F f S ↔
      ∀ x ∈ S, ∀ ε > 0, ∃ start, ∀ n ≥ start, |f x - F n x| < ε := by
  unfold PointwiseLimit p016_l08
  exact forall_congr' fun x => forall_congr' fun _ => by
    simpa only [abs_sub_comm (f x)] using p013_l36 (fun n => F n x) (f x)
abbrev PointDependentThreshold := p016_l14

def p016_l18 (terms : RealSequence) (value : ℝ) :=
  Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), terms k) atTop (𝓝 value)
abbrev OrderedSeriesSum := p016_l18

def p016_l23 (terms : ℕ → ℝ → ℝ) (sum : ℝ → ℝ) (S : Set ℝ) :=
  ∀ x ∈ S, OrderedSeriesSum (fun k => terms k x) (sum x)
abbrev PointwiseSeriesSum := p016_l23

theorem p016_l29 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (S : Set ℝ) :
    TendstoUniformlyOn F f atTop S ↔
      ∀ ε > 0, ∃ start, ∀ n ≥ start, ∀ x ∈ S, |f x - F n x| < ε := by
  simp only [Metric.tendstoUniformlyOn_iff, eventually_atTop, Real.dist_eq]
abbrev CommonThreshold := p016_l29

theorem p016_l36 {F : ℕ → ℝ → ℝ} (uniform : TendstoUniformlyOn F f atTop S) :
    PointwiseLimit F f S := fun _ member => uniform.tendsto_at member
abbrev UniformImpliesPointwise := @p016_l36

theorem p016_l37 :
    let spikes := fun (n : ℕ) (x : ℝ) => if x = (n : ℝ) + 1 then (1 : ℝ) else 0
    PointwiseLimit spikes (fun _ => 0) univ ∧
    ¬ TendstoUniformlyOn spikes (fun _ => 0) atTop univ := by
  intro spikes
  constructor
  · intro x _
    obtain ⟨start, large⟩ := exists_nat_gt x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop start] with n later
    have greater := large.trans_le (Nat.cast_le.mpr later)
    exact (if_neg (show x ≠ (n : ℝ) + 1 by linarith)).symm
  · intro uniform
    obtain ⟨start, close⟩ := (p016_l29 _ _ _).mp uniform 1 zero_lt_one
    have contradiction := close start le_rfl ((start : ℝ) + 1) (mem_univ _)
    norm_num [spikes] at contradiction
abbrev MovingSpikes := p016_l37

def p016_l38 (terms : ℕ → ℝ → ℝ) (sum : ℝ → ℝ) (S : Set ℝ) :=
  TendstoUniformlyOn (fun n x => ∑ k ∈ Finset.range (n + 1), terms k x) sum atTop S
abbrev UniformSeriesSum := p016_l38

theorem proposition_0_6_1 (F : ℕ → ℝ → ℝ) (S : Set ℝ) :
    (∃ f, TendstoUniformlyOn F f atTop S) ↔
    ∀ ε > 0, ∃ start, ∀ m ≥ start, ∀ n ≥ start, ∀ x ∈ S, |F m x - F n x| < ε := by
  classical
  constructor
  · rintro ⟨_, uniform⟩
    simpa only [Real.dist_eq] using Metric.uniformCauchySeqOn_iff.mp uniform.uniformCauchySeqOn
  · intro test
    have cauchy : UniformCauchySeqOn F atTop S :=
      Metric.uniformCauchySeqOn_iff.mpr (by simpa only [Real.dist_eq] using test)
    have existsLimit (x : ℝ) : ∃ value, x ∈ S → Tendsto (fun n => F n x) atTop (𝓝 value) := by
      by_cases inside : x ∈ S
      · have converges : CauchySeq (fun n => F n x) := by
          apply (p014_l22 _).mpr
          intro ε positive
          obtain ⟨start, close⟩ := test ε positive
          exact ⟨start, fun m first n second => close m first n second x inside⟩
        obtain ⟨value, tends⟩ := cauchySeq_tendsto_of_complete converges
        exact ⟨value, fun _ => tends⟩
      · exact ⟨0, fun member => (inside member).elim⟩
    choose limit tends using existsLimit
    exact ⟨limit, cauchy.tendstoUniformlyOn_of_tendsto tends⟩
abbrev UniformCauchyCriterion := proposition_0_6_1

theorem proposition_0_6_2 {F : ℕ → ℝ → ℝ} (continuous : ∀ n, ContinuousOn (F n) S)
    (uniform : TendstoUniformlyOn F f atTop S) : ContinuousOn f S :=
  uniform.continuousOn (Eventually.of_forall continuous).frequently
abbrev ContinuousUniformLimit := @proposition_0_6_2

theorem p017_l14 (S : Set ℝ) :
    IsOpen S ↔ ∀ x ∈ S, ∃ ε > 0, Ioo (x - ε) (x + ε) ⊆ S := by
  simp only [Metric.isOpen_iff, Real.ball_eq_Ioo]
abbrev OpenIntervalCriterion := p017_l14

def p017_l16 {ι : Type*} (S : Set ℝ) (cover : ι → Set ℝ) :=
  (∀ i, IsOpen (cover i)) ∧ S ⊆ ⋃ i, cover i
abbrev OpenCover := @p017_l16

def p017_l22 {ι : Type*} (S : Set ℝ) (cover : ι → Set ℝ) (chosen : Set ι) :=
  S ⊆ ⋃ i ∈ chosen, cover i
abbrev Subcover := @p017_l22

theorem p017_l25 (S : Set ℝ) : IsCompact S ↔
    ∀ {ι : Type} (cover : ι → Set ℝ), OpenCover S cover →
      ∃ chosen : Finset ι, Subcover S cover chosen := by
  constructor
  · rintro compact ι cover ⟨opened, covers⟩
    exact compact.elim_finite_subcover cover opened covers
  · intro extract
    exact isCompact_iff_finite_subcover.mpr fun {ι} cover opened covers =>
      extract cover ⟨opened, covers⟩
abbrev FiniteSubcoverCriterion := p017_l25

theorem proposition_0_7_1 (S : Set ℝ) :
    (IsClosed S ∧ Bornology.IsBounded S ↔ IsCompact S) ∧
    (IsCompact S ↔ ∀ A ⊆ S, A.Infinite → ∃ x ∈ S, LimitPoint A x) := by
  refine ⟨Metric.isCompact_iff_isClosed_bounded.symm, ?_⟩
  exact (show IsCompact S ↔ IsCountablyCompact S from
    ⟨fun compact => compact.isCountablyCompact, fun countable => countable.isCompact⟩).trans
    isCountablyCompact_iff_infinite_subset_has_accPt
abbrev HeineBorelThreeCriteria := proposition_0_7_1

theorem proposition_0_7_2 (order : a ≤ b) (continuous : ContinuousOn f (Icc a b)) :
    ∃ low ∈ Icc a b, ∃ high ∈ Icc a b, ∀ x ∈ Icc a b, f low ≤ f x ∧ f x ≤ f high := by
  obtain ⟨low, first, minimum⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr order) continuous
  obtain ⟨high, last, maximum⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr order) continuous
  exact ⟨low, first, high, last, fun _ member => ⟨minimum member, maximum member⟩⟩
abbrev AttainedIntervalBounds := @proposition_0_7_2

theorem p017_l36 (f : ℝ → ℝ) (S : Set ℝ) : UniformContinuousOn f S ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, |x - y| < δ → |f x - f y| < ε := by
  simp only [Metric.uniformContinuousOn_iff, Real.dist_eq]
abbrev UniformContinuityTest := p017_l36

theorem proposition_0_7_3 (continuous : ContinuousOn f (Icc a b)) :
    UniformContinuousOn f (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous continuous
abbrev IntervalUniformContinuity := @proposition_0_7_3

theorem p017_l11 (continuous : ContinuousOn f (Icc 0 1)) :
    Bornology.IsBounded (f '' Icc 0 1) ∧ UniformContinuousOn f (Icc 0 1) :=
  ⟨(isCompact_Icc.image_of_continuousOn continuous).isBounded, proposition_0_7_3 continuous⟩
abbrev UnitIntervalConsequences := @p017_l11

end Vasudeva.MetricSpaces.Chapter00
