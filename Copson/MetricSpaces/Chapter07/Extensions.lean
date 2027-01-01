import Copson.MetricSpaces.Chapter07.CompactImages
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Category.LightProfinite.Sequence
import Mathlib.Topology.UniformSpace.UniformEmbedding

noncomputable section
open Set Filter Function Metric Topology
namespace Copson.MetricSpaces.Chapter07

variable {X Y : Type*} {A : Set X}

def p103_l24 (_proper : A ⊂ univ) (f : A → Y) (g : X → Y) :=
  ∀ x : A, g x = f x
abbrev ExtendsRestriction := @p103_l24

variable [MetricSpace X] [MetricSpace Y] {f g : X → Y} {a : X}

theorem p103_l28 (first : Continuous f) (second : Continuous g) :
    IsClosed {x | f x = g x} := isClosed_eq first second
abbrev ClosedEqualizer := @p103_l28

theorem p103_l31 (first : Continuous f) (second : Continuous g) (a : X) {ε : ℝ}
    (positive : 0 < ε) : ∃ δ > 0, ∀ x ∈ ball a δ,
      dist (f x) (f a) < ε ∧ dist (g x) (g a) < ε ∧
      dist (f a) (g a) < dist (f x) (g x) + 2 * ε := by
  obtain ⟨r, valid, closeF⟩ := Metric.continuousAt_iff.mp (first.continuousAt (x := a)) ε positive
  obtain ⟨s, good, closeG⟩ := Metric.continuousAt_iff.mp (second.continuousAt (x := a)) ε positive
  refine ⟨min r s, lt_min valid good, fun x inside => ?_⟩
  obtain ⟨nearF, nearG⟩ := lt_min_iff.mp (mem_ball.mp inside)
  exact ⟨closeF nearF, closeG nearG, by
    linarith [closeF nearF, closeG nearG, dist_comm (f x) (f a),
      dist_triangle4 (f a) (f x) (g x) (g a)]⟩
abbrev SimultaneousContinuityEstimate := @p103_l31

theorem p104_l05 (first : Continuous f) (second : Continuous g) (different : f a ≠ g a) :
    ∃ δ > 0, ∀ x ∈ ball a δ, dist (f a) (g a) / 3 < dist (f x) (g x) := by
  obtain ⟨δ, positive, control⟩ := p103_l31 first second a
    (div_pos (dist_pos.mpr different) (by norm_num : (0 : ℝ) < 3))
  exact ⟨δ, positive, fun x near => by linarith [(control x near).2.2]⟩
abbrev PositiveGapPersists := @p104_l05

theorem p104_l08 (dense : Dense A) (first : Continuous f) (second : Continuous g)
    (agree : EqOn f g A) : f = g := funext fun x => agree.closure first second (dense x)
abbrev DenseAgreement := @p104_l08

theorem p104_l23 (_member : a ∈ A) :
    ContinuousWithinAt f A a ↔ Tendsto f (𝓝[A \ {a}] a) (𝓝 (f a)) := by
  refine ⟨fun regular => regular.mono sdiff_subset, fun punctured => ?_⟩
  apply Metric.continuousWithinAt_iff.mpr
  intro ε positive
  obtain ⟨δ, valid, control⟩ := Metric.tendsto_nhdsWithin_nhds.mp punctured ε positive
  refine ⟨δ, valid, fun x member near => ?_⟩
  by_cases same : x = a
  · simpa [same] using positive
  · exact control ⟨member, same⟩ near
abbrev RelativeContinuityByPuncturedLimit := @p104_l23

theorem p104_l24_counterexample :
    ∃ (A : Set ℝ) (value : ℝ → ℝ), Dense A ∧ A ⊂ univ ∧
      (∀ x, Tendsto value (𝓝[A \ {x}] x) (𝓝 0)) ∧
      ¬ ∃ g : ℝ → ℝ, Continuous g ∧ EqOn g value A := by
  let value := fun x : ℝ => if x = 0 then (1 : ℝ) else 0
  let A := ({1} : Set ℝ)ᶜ
  refine ⟨A, value, dense_compl_singleton _, ⟨subset_univ _, fun full => full (mem_univ 1) rfl⟩,
    fun x => tendsto_const_nhds.congr' ?_, ?_⟩
  · by_cases zero : x = 0
    · subst x
      filter_upwards [self_mem_nhdsWithin] with y member
      simp [value, show y ≠ 0 from member.2]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds
        (isOpen_compl_singleton.mem_nhds zero)] with y different
      simp [value, show y ≠ 0 from different]
  · rintro ⟨g, regular, agree⟩
    have dense : Dense (({0, 1} : Set ℝ)ᶜ) := by
      apply ((dense_compl_singleton (1 : ℝ)).sdiff_singleton 0).mono
      intro x outside
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff]
      exact not_or.mpr ⟨outside.2, outside.1⟩
    have same : g = fun _ => 0 := p104_l08 dense regular continuous_const (by
      intro x outside
      simp at outside
      rw [agree (show x ∈ A from outside.2)]
      simp [value, outside.1])
    have atZero := agree (show (0 : ℝ) ∈ A by norm_num [A])
    simp [same, value] at atZero
abbrev PuncturedLimitsMissPointDefects := p104_l24_counterexample

theorem p104_l32 (regular : Continuous g) (agree : EqOn g f A) (a : X) :
    Tendsto f (𝓝[A \ {a}] a) (𝓝 (g a)) :=
  ((regular.tendsto a).mono_left nhdsWithin_le_nhds).congr'
    (eventually_mem_nhdsWithin.mono fun _ member => agree member.1)
abbrev ExtensionGivesPuncturedLimits := @p104_l32

-- The limit includes the point itself because of Errata Copson-030.
theorem p104_l24_corrected (dense : Dense A) (value : A → Y) :
    (∃! g : X → Y, Continuous g ∧ ∀ x : A, g x = value x) ↔
      ∀ a : X, ∃ b, Tendsto value (comap (Subtype.val : A → X) (𝓝 a)) (𝓝 b) := by
  constructor
  · rintro ⟨g, ⟨regular, agrees⟩, _⟩ a
    exact ⟨g a, ((regular.tendsto a).comp tendsto_comap).congr'
      (Eventually.of_forall agrees)⟩
  · intro limits
    have regular : Continuous value := by
      apply continuous_iff_continuousAt.mpr
      rintro ⟨point, member⟩
      let x : A := ⟨point, member⟩
      obtain ⟨b, approach⟩ := limits point
      have converges : Tendsto value (𝓝 x) (𝓝 b) := by
        unfold x
        rw [nhds_subtype_eq_comap]
        exact approach
      have equal := tendsto_nhds_unique (converges.mono_left (pure_le_nhds x))
        (tendsto_pure_nhds value x)
      change Tendsto value (𝓝 x) (𝓝 (value x))
      rwa [← equal]
    exact ⟨dense.extend value, ⟨dense.continuous_extend limits, dense.extend_eq regular⟩,
      fun _ other => (dense.extend_unique other.2 other.1).symm⟩
abbrev CompatibleLimitsGiveUniqueExtension := @p104_l24_corrected

open scoped OnePoint in
theorem p105_l05_counterexample :
    TopologicalSpace.MetrizableSpace (OnePoint ℕ) ∧
    ∃ (domain : Set (OnePoint ℕ)) (g : OnePoint ℕ → ℝ), Dense domain ∧ domain ⊂ univ ∧
      (∀ x, Tendsto (fun _ => (0 : ℝ)) (𝓝[domain \ {x}] x) (𝓝 (g x))) ∧ ¬ Continuous g := by
  let domain := range ((↑) : ℕ → OnePoint ℕ)
  let g := fun x : OnePoint ℕ => x.elim (0 : ℝ) (fun _ => 1)
  refine ⟨inferInstance, domain, g, OnePoint.denseRange_coe, ⟨subset_univ _,
    fun all => OnePoint.infty_notMem_range_coe (all (mem_univ ∞))⟩, ?_, ?_⟩
  · rintro (_ | n)
    · exact tendsto_const_nhds
    · have isolated : IsOpen ({(n : OnePoint ℕ)} : Set (OnePoint ℕ)) :=
        (OnePoint.isOpen_iff_of_notMem (OnePoint.infty_ne_coe n)).mpr (isOpen_discrete _)
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (isolated.mem_nhds (mem_singleton _))] with y outside inside
      exact (outside.2 inside).elim
  · intro regular
    have limit : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) :=
      (OnePoint.continuous_iff_from_nat g).mp regular
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds limit)
abbrev ArbitraryPuncturedLimitsCanBeDiscontinuous := p105_l05_counterexample

-- `limits` include the point itself because of Errata Copson-030.
theorem p105_l05_corrected (dense : Dense A) {value : A → Y} (g : X → Y)
    (limits : ∀ a, Tendsto value (comap (Subtype.val : A → X) (𝓝 a)) (𝓝 (g a))) :
    Continuous g ∧ ∀ x : A, g x = value x := by
  obtain ⟨extension, ⟨regular, agrees⟩, _⟩ :=
    (p104_l24_corrected dense value).mpr (fun a => ⟨_, limits a⟩)
  have same : extension = g := (dense.extend_unique agrees regular).symm.trans
    (funext fun x => dense.extend_eq_of_tendsto (limits x))
  exact same ▸ And.intro regular agrees
abbrev ExtensionByTakingLimits := @p105_l05_corrected

theorem p105_l13 (dense : Dense A) (regular : Continuous g) {U : Set X} (opened : IsOpen U)
    {b : X} (inside : b ∈ U) {ε : ℝ} (positive : 0 < ε)
    (small : MapsTo g (A ∩ U) (ball (g a) (ε/2))) :
    g b ∈ closure (g '' (A ∩ U)) ∧ closure (g '' (A ∩ U)) ⊆ ball (g a) ε := by
  have adherent : b ∈ closure (A ∩ U) := by
    apply _root_.mem_closure_iff.mpr
    intro V openV member
    obtain ⟨x, ⟨first, second⟩, inA⟩ := _root_.mem_closure_iff.mp (dense b)
      _ (openV.inter opened) ⟨member, inside⟩
    exact ⟨x, first, inA, second⟩
  exact ⟨mem_closure_image regular.continuousAt adherent,
    (closure_mono small.image_subset).trans (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (half_lt_self positive)))⟩
abbrev LocalHalfBallClosureControl := @p105_l13

theorem p105_l15_counterexample :
    let center : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
    ¬ closure (ball center (3 / 2)) ⊂ ball center 3 := by
  intro center proper
  apply proper.2
  intro x _
  apply subset_closure
  change dist x.val (0 : ℝ) < 3 / 2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg x.property.1]
  linarith [x.property.2]
abbrev StrictHalfBallInclusionDependsOnSpace := p105_l15_counterexample

-- `⊆` instead of `⊂` because of Errata Copson-003.
theorem p105_l15_corrected {ε : ℝ} (positive : 0 < ε) (b : Y) :
    closure (ball b (ε/2)) ⊆ ball b ε :=
  closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self positive))
abbrev HalfBallClosureIncluded := @p105_l15_corrected

theorem p105_l17_counterexample :
    ∃ (A : Set ℝ) (value : ℝ → ℝ), Dense A ∧ A ⊂ univ ∧
      (∀ x, Tendsto value (𝓝[A \ {x}] x) (𝓝 0)) ∧ ¬ EqOn (fun _ => 0) value A := by
  obtain ⟨A, value, dense, proper, limits, impossible⟩ := p104_l24_counterexample
  exact ⟨A, value, dense, proper, limits, fun agrees => impossible ⟨_, continuous_const, agrees⟩⟩
abbrev PuncturedLimitFunctionMayDisagree := p105_l17_counterexample

-- `limit` includes the point itself because of Errata Copson-030.
theorem p105_l17_corrected {value : A → Y} {b : Y} (member : a ∈ A)
    (limit : Tendsto value (comap (Subtype.val : A → X) (𝓝 a)) (𝓝 b)) :
    value ⟨a, member⟩ = b := by
  let x : A := ⟨a, member⟩
  have converges : Tendsto value (𝓝 x) (𝓝 b) := by
    rw [nhds_subtype_eq_comap]
    exact limit
  exact tendsto_nhds_unique (tendsto_pure_nhds value x)
    (converges.mono_left (pure_le_nhds x))
abbrev AgreementAtIncludedPoint := @p105_l17_corrected

theorem p105_l27 [CompleteSpace Y] (dense : Dense A) {value : A → Y}
    (uniform : UniformContinuous value) :
    ∃ g : X → Y, UniformContinuous g ∧ (∀ x : A, g x = value x) ∧
      ∀ h : X → Y, Continuous h → (∀ x : A, h x = value x) → h = g :=
  ⟨dense.extend value, dense.uniformContinuous_extend uniform, dense.extend_eq uniform.continuous,
    fun _ regular agrees => (dense.extend_unique agrees regular).symm⟩
abbrev UniqueUniformExtension := @p105_l27

theorem p106_l05 [CompleteSpace Y] {value : A → Y} (uniform : UniformContinuous value)
    {terms : ℕ → A} (limit : Tendsto (Subtype.val ∘ terms) atTop (𝓝 a)) :
    CauchySeq (value ∘ terms) ∧ ∃ b, Tendsto (value ∘ terms) atTop (𝓝 b) := by
  have cauchy := (Chapter04.isometryCauchy isometry_subtype_coe terms).mp limit.cauchySeq
  have images : CauchySeq (value ∘ terms) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε positive
    obtain ⟨δ, valid, control⟩ := Metric.uniformContinuous_iff.mp uniform ε positive
    obtain ⟨start, tail⟩ := Metric.cauchySeq_iff.mp cauchy δ valid
    exact ⟨start, fun m left n right => control (tail m left n right)⟩
  exact ⟨images, cauchySeq_tendsto_of_complete images⟩
abbrev ImageLimitsAlongDenseApproximations := @p106_l05

theorem p106_l15 {value : A → Y} {terms : ℕ → A} {b : Y} {ε δ : ℝ}
    (control : ∀ x y : A, dist x y < δ → dist (value x) (value y) < ε)
    (approach : Tendsto (Subtype.val ∘ terms) atTop (𝓝 a))
    (images : Tendsto (value ∘ terms) atTop (𝓝 b)) (x : A) (near : dist x.val a < δ / 2)
    (positive : 0 < δ) : dist (value x) b ≤ ε := by
  apply le_of_tendsto (tendsto_const_nhds.dist images)
  filter_upwards [Metric.tendsto_nhds.mp approach _ (half_pos positive)] with n short
  apply (control x (terms n) ?_).le
  exact (dist_triangle x.val a (terms n).val).trans_lt (by
    rw [dist_comm a]
    change dist (terms n).val a < δ / 2 at short
    linarith)
abbrev HalfRadiusLimitBound := @p106_l15

theorem p106_l21 {value : A → Y} {terms : ℕ → A} {b : Y}
    (uniform : UniformContinuous value)
    (approach : Tendsto (Subtype.val ∘ terms) atTop (𝓝 a))
    (images : Tendsto (value ∘ terms) atTop (𝓝 b)) :
    Tendsto value (comap (Subtype.val : A → X) (𝓝 a)) (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  obtain ⟨δ, valid, control⟩ := Metric.uniformContinuous_iff.mp uniform _ (half_pos positive)
  have near : ∀ᶠ x : A in comap (Subtype.val : A → X) (𝓝 a), dist x.val a < δ / 2 :=
    Metric.tendsto_nhds.mp tendsto_comap _ (half_pos valid)
  exact near.mono fun x close =>
    (p106_l15 (value := value) (ε := ε / 2) (δ := δ) (fun _ _ short => control short)
      approach images x close valid).trans_lt (half_lt_self positive)
abbrev UniformApproximationDeterminesLimit := @p106_l21

theorem p106_l23 {value : A → Y} {left right : ℕ → A} {a' : X} {b b' : Y} {ε δ : ℝ}
    (control : ∀ x y : A, dist x y < δ → dist (value x) (value y) < ε)
    (first : Tendsto (Subtype.val ∘ left) atTop (𝓝 a))
    (second : Tendsto (Subtype.val ∘ right) atTop (𝓝 a'))
    (firstImages : Tendsto (value ∘ left) atTop (𝓝 b))
    (secondImages : Tendsto (value ∘ right) atTop (𝓝 b'))
    (near : dist a a' < δ / 3) : dist b b' ≤ ε := by
  apply le_of_tendsto (firstImages.dist secondImages)
  filter_upwards [(first.dist second).eventually (gt_mem_nhds
    (show dist a a' < δ by linarith [dist_nonneg (x := a) (y := a')]))] with n short
  exact (control (left n) (right n) short).le
abbrev TwoApproximationsTransferModulus := @p106_l23

def p106_l36 := {x : ℝ | 0 < |x| ∧ |x| ≤ 1}
abbrev PuncturedSegment := p106_l36

theorem p106_l36_b : closure PuncturedSegment = Icc (-1 : ℝ) 1 := by
  refine Subset.antisymm (closure_minimal (fun _ member => abs_le.mp member.2) isClosed_Icc) ?_
  intro x member
  by_cases zero : x = 0
  · subst x
    apply Metric.mem_closure_iff.mpr
    intro ε positive
    let t := min (ε / 2) 1
    have good : 0 < t := lt_min (half_pos positive) one_pos
    exact ⟨t, ⟨by rwa [abs_of_pos good], by rw [abs_of_pos good]; exact min_le_right _ _⟩,
      by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos good]
         exact (min_le_left _ _).trans_lt (half_lt_self positive)⟩
  · exact subset_closure ⟨abs_pos.mpr zero, abs_le.mpr member⟩
abbrev PuncturedSegmentDense := p106_l36_b

def p106_l37 (x : ℝ) := Real.cos (Real.pi / x)
abbrev Oscillation := p106_l37

theorem p106_l37_b : ContinuousOn Oscillation PuncturedSegment := by
  have quotient : ContinuousOn ((fun _ : ℝ => Real.pi) / id) PuncturedSegment :=
    continuousOn_const.div continuousOn_id (fun _ member => abs_pos.mp member.1)
  exact Real.continuous_cos.comp_continuousOn quotient
abbrev OscillationContinuousOffZero := p106_l37_b

private def reciprocal (n : ℕ) := 1 / (n : ℝ)

private lemma reciprocalValues (n : ℕ) (positive : 0 < n) :
    reciprocal n ∈ PuncturedSegment ∧ Oscillation (reciprocal n) = (-1 : ℝ) ^ n := by
  have large : (1 : ℝ) ≤ n := by exact_mod_cast positive
  have valid : 0 < reciprocal n := by unfold reciprocal; positivity
  refine ⟨⟨by rwa [abs_of_pos valid], ?_⟩, ?_⟩
  · rw [abs_of_pos valid]
    exact div_le_one_of_le₀ large (by positivity)
  · rw [Oscillation, p106_l37, reciprocal, one_div, div_inv_eq_mul, mul_comm, Real.cos_nat_mul_pi]

theorem p107_l02 (n : ℕ) (positive : 0 < n) :
    reciprocal (2*n) ∈ PuncturedSegment ∧ reciprocal (2*n+1) ∈ PuncturedSegment ∧
      Oscillation (reciprocal (2*n)) - Oscillation (reciprocal (2*n+1)) = 2 := by
  obtain ⟨left, even⟩ := reciprocalValues (2*n) (by omega)
  obtain ⟨right, odd⟩ := reciprocalValues (2*n+1) (by omega)
  exact ⟨left, right, by rw [even, odd, pow_succ, pow_mul]; norm_num⟩
abbrev OscillatingReciprocalPairs := p107_l02

theorem p106_l38 : ¬ UniformContinuousOn Oscillation PuncturedSegment := by
  intro uniform
  obtain ⟨δ, positive, control⟩ := Metric.uniformContinuousOn_iff.mp uniform 1 one_pos
  have vanishes : Tendsto reciprocal atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have even := vanishes.comp (show StrictMono (fun n : ℕ => 2*n) from
    fun _ _ less => by dsimp; omega).tendsto_atTop
  have odd := vanishes.comp (show StrictMono (fun n : ℕ => 2*n+1) from
    fun _ _ less => by dsimp; omega).tendsto_atTop
  obtain ⟨n, late, near⟩ := ((eventually_gt_atTop 0).and
    ((even.dist odd).eventually (gt_mem_nhds (by simpa using positive :
      dist (0 : ℝ) 0 < δ)))).exists
  obtain ⟨left, right, gap⟩ := p107_l02 n late
  have impossible := control _ left _ right near
  rw [Real.dist_eq, gap] at impossible
  norm_num at impossible
abbrev OscillationNotUniform := p106_l38

theorem p107_l03 : ¬ ∃ g : ℝ → ℝ, ContinuousOn g (Icc (-1) 1) ∧ EqOn g Oscillation PuncturedSegment := by
  rintro ⟨g, regular, agrees⟩
  apply p106_l38
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε positive
  obtain ⟨δ, valid, control⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous regular) ε positive
  refine ⟨δ, valid, fun x left y right near => ?_⟩
  rw [← agrees left, ← agrees right]
  exact control _ (abs_le.mp left.2) _ (abs_le.mp right.2) near
abbrev NoContinuousOscillationExtension := p107_l03

end Copson.MetricSpaces.Chapter07
