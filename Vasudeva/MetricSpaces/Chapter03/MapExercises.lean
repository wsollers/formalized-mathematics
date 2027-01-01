import Vasudeva.MetricSpaces.Chapter03.Homeomorphisms
import Vasudeva.MetricSpaces.Chapter02.Bases
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Function Filter Topology TopologicalSpace Chapter01
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

-- 150:25-35 The diagonal has constant nonzero value off the origin.
theorem exercise_3_8_1 :
    ¬ContinuousAt (fun p : ℝ × ℝ => p.1*p.2 / (p.1^2+p.2^2)) (0,0) := by
  intro regular
  have diagonal : Tendsto (fun t : ℝ => (t,t)) (𝓝[≠] 0) (𝓝 (0,0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.prodMk continuous_id).continuousAt
  have other : Tendsto (fun t : ℝ => t*t/(t^2+t^2)) (𝓝[≠] 0) (𝓝 (1/2)) := by
    refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t nonzero => ?_)
    have positive : 0 < t^2 := sq_pos_of_ne_zero nonzero
    exact (eq_div_iff (by positivity : t^2+t^2 ≠ 0)).mpr (by ring)
  have impossible := tendsto_nhds_unique (regular.tendsto.comp diagonal) other
  norm_num at impossible
abbrev DiagonalDiscontinuity := exercise_3_8_1

-- 150:47-72 The mixed quadratic term has absolute size at most half the squared radius.
theorem p150_l47 (x y : ℝ) :
    |x*y/(x^2+y^2)| ≤ 1/2 ∧ |(x^3-y^3)/(x^2+y^2)| ≤ 3/2*|x-y| ∧
    |(x^3-y^3)/(x^2+y^2)| ≤ 3/2*(|x|+|y|) := by
  have control : |x*y/(x^2+y^2)| ≤ 1/2 := by
    rcases (show 0 ≤ x^2+y^2 by positivity).eq_or_lt with zero | positive
    · simp [← zero]
    rw [abs_div, abs_of_pos positive, div_le_iff₀ positive, abs_le]
    constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg (x-y)]
  have estimate : |(x^3-y^3)/(x^2+y^2)| ≤ 3/2*|x-y| := by
    by_cases zero : x^2+y^2 = 0
    · simp only [zero, div_zero, abs_zero]; positivity
    have identity : (x^3-y^3)/(x^2+y^2) = (x-y)*(1+x*y/(x^2+y^2)) := by
      field_simp; ring
    rw [identity, abs_mul, mul_comm (3/2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [abs_add_le (1:ℝ) (x*y/(x^2+y^2)), abs_one (α := ℝ)])
      (abs_nonneg _)
  exact ⟨control, estimate, estimate.trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num))⟩
abbrev CubicQuotientEstimate := p150_l47

-- 150:36-72 A cubic numerator over the squared radius tends to zero.
theorem exercise_3_8_2 :
    ContinuousAt (fun p : ℝ × ℝ => (p.1^3-p.2^3)/(p.1^2+p.2^2)) (0,0) := by
  apply Metric.continuousAt_iff.mpr
  intro ε positive
  refine ⟨ε/3, by positivity, ?_⟩
  rintro ⟨x,y⟩ small
  simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff] at small
  have estimate : 3/2*(|x|+|y|) < ε := by linarith [small.1, small.2]
  have origin : ((0 : ℝ)^3 - 0^3)/(0^2 + 0^2) = 0 := by norm_num
  change dist ((x^3-y^3)/(x^2+y^2)) (((0 : ℝ)^3 - 0^3)/(0^2 + 0^2)) < ε
  rw [origin, Real.dist_eq, sub_zero]
  exact (p150_l47 x y).2.2.trans_lt estimate
abbrev CubicAtOrigin := exercise_3_8_2

-- 151:1-27 Inverse images preserve the interior inclusion precisely for continuous maps.
theorem exercise_3_8_3 (f : X → Y) :
    Continuous f ↔ ∀ s, f ⁻¹' interior s ⊆ interior (f ⁻¹' s) := by
  refine ⟨fun regular s => interior_maximal (preimage_mono interior_subset)
    (isOpen_interior.preimage regular), fun test => continuous_def.mpr fun s openSet => ?_⟩
  have includes := test s
  rw [openSet.interior_eq] at includes
  exact interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset includes)
abbrev InteriorPreimageTest := @exercise_3_8_3

-- 151:28-43 Arbitrary complementary pieces need not paste continuously.
theorem exercise_3_8_4_example :
    ∃ A B : Set ℝ, A ∪ B = univ ∧ ContinuousOn rationalIndicator A ∧
      ContinuousOn rationalIndicator B ∧ ¬Continuous rationalIndicator := by
  refine ⟨{x | Irrational x}, {x | Irrational x}ᶜ, union_compl_self _,
    (continuousOn_const (c := (0:ℝ))).congr (fun x hx => if_pos hx),
    (continuousOn_const (c := (1:ℝ))).congr (fun x hx => if_neg hx),
    fun regular => (example_3_3_3_ii 0).2 regular.continuousAt⟩
abbrev DiscontinuousPasting := exercise_3_8_4_example

-- 151:32-48 Pasting on two open pieces.
theorem exercise_3_8_4_open {A B : Set X} {h : X → Y} (cover : A ∪ B = univ)
    (left : ContinuousOn h A) (right : ContinuousOn h B) (first : IsOpen A) (second : IsOpen B) :
    Continuous h := continuousOn_univ.mp (cover ▸ left.union_of_isOpen right first second)
abbrev OpenPasting := @exercise_3_8_4_open

-- 151:32-33 Pasting on two closed pieces.
theorem exercise_3_8_4_closed {A B : Set X} {h : X → Y} (cover : A ∪ B = univ)
    (left : ContinuousOn h A) (right : ContinuousOn h B) (first : IsClosed A) (second : IsClosed B) :
    Continuous h := continuousOn_univ.mp (cover ▸ left.union_of_isClosed right first second)
abbrev ClosedPasting := @exercise_3_8_4_closed

-- 151:49-59 Vanishing at both ends of the real line ensures uniform continuity.
theorem exercise_3_8_5 {f : ℝ → ℝ} (regular : Continuous f)
    (right : Tendsto f atTop (𝓝 0)) (left : Tendsto f atBot (𝓝 0)) :
    UniformContinuous f := regular.uniformContinuous_of_tendsto_cocompact (x := 0)
      (by rw [cocompact_eq_atBot_atTop]; exact left.sup right)
abbrev VanishingAtBothEnds := @exercise_3_8_5

-- 151:60-74 Continuous images preserve separability.
theorem exercise_3_8_6 [SeparableSpace X] {f : X → Y} (regular : Continuous f) :
    IsSeparable (range f) := isSeparable_range regular
abbrev SeparableImage := @exercise_3_8_6

abbrev OpenUnit := Ioo (-1:ℝ) 1
def compressLine (x : ℝ) : OpenUnit :=
  ⟨x/(1+|x|), abs_lt.mp (by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1+|x|), div_lt_one (by positivity)]
    linarith)⟩
def expandLine (y : OpenUnit) : ℝ := y.val/(1-|y.val|)
lemma expansionPositive (y : OpenUnit) : 0 < 1-|y.val| := sub_pos.mpr (abs_lt.mpr y.property)

-- 151:75-152:43 The rational compression and its explicit inverse.
def exercise_3_8_7_homeomorph : ℝ ≃ₜ OpenUnit where
  toFun := compressLine
  invFun := expandLine
  left_inv x := by
    change x/(1+|x|)/(1-|x/(1+|x|)|) = x
    have positive : 0 < 1+|x| := by positivity
    rw [abs_div, abs_of_pos positive, show 1-|x|/(1+|x|) = 1/(1+|x|) by
      field_simp; ring]
    field_simp
  right_inv y := by
    apply Subtype.ext
    have positive := expansionPositive y
    change y.val/(1-|y.val|)/(1+|y.val/(1-|y.val|)|) = y.val
    rw [abs_div, abs_of_pos positive, show 1+|y.val|/(1-|y.val|) = 1/(1-|y.val|) by
      field_simp; ring]
    field_simp
  continuous_toFun := (continuous_id.div (continuous_const.add continuous_id.abs)
    (fun x => by dsimp; positivity)).subtype_mk _
  continuous_invFun := continuous_subtype_val.div (continuous_const.sub continuous_subtype_val.abs)
    (fun y => (expansionPositive y).ne')
abbrev CompressionHomeomorphism := exercise_3_8_7_homeomorph

-- 152:46-47 The inverse formula also cancels in the opposite order.
theorem p152_l46 (y : OpenUnit) : compressLine (expandLine y) = y :=
  exercise_3_8_7_homeomorph.apply_symm_apply y
abbrev CompressAfterExpansion := p152_l46

-- 152:48-56 A same-sign pair can have zero distance.
theorem p152_l48_counterexample :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ¬dist (compressLine x) (compressLine y) < dist x y :=
  ⟨1, 1, one_pos, one_pos, by simp⟩
abbrev EqualCompressionInputs := p152_l48_counterexample

-- 152:48-56 For distinct inputs of the same sign the exact quotient gives strict decrease.
-- `different` added because of Errata Vasudeva-029.
theorem p152_l48_corrected {x y : ℝ} (sameSign : 0 < x*y) (different : x ≠ y) :
    dist (compressLine x) (compressLine y) = |x-y| / ((1+|x|)*(1+|y|)) ∧
    dist (compressLine x) (compressLine y) < dist x y := by
  have magnitude : 0 < |x| := abs_pos.mpr fun zero => by simp [zero] at sameSign
  have identity : x*(1+|y|) - (1+|x|)*y = x-y := by
    rcases mul_pos_iff.mp sameSign with ⟨left, right⟩ | ⟨left, right⟩
    · rw [abs_of_pos left, abs_of_pos right]; ring
    · rw [abs_of_neg left, abs_of_neg right]; ring
  change dist (x/(1+|x|)) (y/(1+|y|)) = _ ∧ dist (x/(1+|x|)) (y/(1+|y|)) < _
  rw [Real.dist_eq, Real.dist_eq, div_sub_div _ _ (by positivity) (by positivity),
    abs_div, abs_of_pos (by positivity : 0 < (1+|x|)*(1+|y|)), identity]
  exact ⟨rfl, div_lt_self (abs_pos.mpr (sub_ne_zero.mpr different))
    (one_lt_mul_of_lt_of_le (by linarith) (le_add_of_nonneg_right (abs_nonneg _)))⟩
abbrev StrictSameSignCompression := @p152_l48_corrected

-- 152:1-69 The compression is nonexpansive, including at zero.
theorem exercise_3_8_7_uniform : LipschitzWith 1 compressLine ∧ UniformContinuous compressLine := by
  suffices estimate : LipschitzWith 1 compressLine from ⟨estimate, estimate.uniformContinuous⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  by_cases equal : x = y
  · simp [equal]
  by_cases sameSign : 0 < x*y
  · exact (p152_l48_corrected sameSign equal).2.le
  have magnitude (t : ℝ) : |t/(1+|t|)| ≤ |t| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 1+|t|)]
    exact div_le_self (abs_nonneg t) (le_add_of_nonneg_right (abs_nonneg t))
  have opposite : |x|+|y| = |x-y| := by
    rcases mul_nonpos_iff.mp (le_of_not_gt sameSign) with ⟨left,right⟩ | ⟨left,right⟩
    · rw [abs_of_nonneg left, abs_of_nonpos right, abs_of_nonneg (by linarith : 0 ≤ x-y)]; ring
    · rw [abs_of_nonpos left, abs_of_nonneg right, abs_of_nonpos (by linarith : x-y ≤ 0)]; ring
  change dist (x/(1+|x|)) (y/(1+|y|)) ≤ dist x y
  rw [Real.dist_eq, Real.dist_eq, ← opposite]
  exact (abs_sub _ _).trans (add_le_add (magnitude x) (magnitude y))
abbrev UniformCompression := exercise_3_8_7_uniform

-- 152:69-69 The estimate with one zero argument holds in both orders.
theorem p152_l69 (x : ℝ) :
    dist (compressLine x) (compressLine 0) ≤ |x| ∧ dist (compressLine 0) (compressLine x) ≤ |x| := by
  have bound : dist (compressLine x) (compressLine 0) ≤ |x| := by
    simpa [Real.dist_eq] using exercise_3_8_7_uniform.1.dist_le_mul x 0
  exact ⟨bound, (dist_comm _ _).trans_le bound⟩
abbrev CompressionAtZero := p152_l69

lemma openUnitIncomplete : ¬CompleteSpace OpenUnit := by
  intro complete
  have closed : IsClosed OpenUnit := (completeSpace_coe_iff_isComplete.mp complete).isClosed
  have edge : (1:ℝ) ∈ closure OpenUnit := by
    rw [closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]; norm_num
  rw [closed.closure_eq] at edge
  exact lt_irrefl _ edge.2

-- 152:70-71 Completeness is not a topological invariant.
theorem exercise_3_8_8_a : CompleteSpace ℝ ∧ Nonempty (ℝ ≃ₜ OpenUnit) ∧ ¬CompleteSpace OpenUnit :=
  ⟨inferInstance, ⟨exercise_3_8_7_homeomorph⟩, openUnitIncomplete⟩
abbrev IncompleteHomeomorphicImage := exercise_3_8_8_a

-- 152:72-75 A uniformly continuous injection can also have incomplete image.
theorem exercise_3_8_8_b : CompleteSpace ℝ ∧ Bijective compressLine ∧ UniformContinuous compressLine ∧
    ¬CompleteSpace OpenUnit :=
  ⟨inferInstance, exercise_3_8_7_homeomorph.bijective, exercise_3_8_7_uniform.2, openUnitIncomplete⟩
abbrev IncompleteUniformImage := exercise_3_8_8_b

open Real in
-- 152:76-79 The two endpoints of the printed closed interval have equal exponential.
theorem exercise_3_8_9_counterexample :
    ¬Injective (fun t : Icc 0 (2*π) => Circle.exp t) := by
  intro injective
  have eq := injective (a₁ := ⟨0, by exact ⟨le_rfl, by positivity⟩⟩)
    (a₂ := ⟨2*π, by constructor <;> first | positivity | exact le_rfl⟩) (by simp)
  exact (by positivity : 0 < 2*π).ne (congrArg Subtype.val eq)
abbrev ClosedAngleCollision := exercise_3_8_9_counterexample

open Real in
-- 152:76-153:8 The half-open turn parametrizes the circle but cannot be homeomorphic to it.
-- Half-open interval because of Errata Vasudeva-031.
theorem exercise_3_8_9_corrected :
    let turn := fun t : Ico 0 (2*π) => Circle.exp t
    Continuous turn ∧ Bijective turn ∧ ¬IsHomeomorph turn := by
  intro turn
  have positive : 0 < 2*π := by positivity
  refine ⟨by unfold turn; fun_prop, ⟨fun y x eq => Subtype.ext
    (Circle.exp_injOn_Ico (by simp : 2*π-0 ≤ 2*π) y.property x.property eq),
    fun z => ?_⟩, ?_⟩
  · obtain ⟨t, member, image⟩ := Circle.surjOn_exp_neg_pi_pi (mem_univ z)
    by_cases sign : 0 ≤ t
    · exact ⟨⟨t, sign, by linarith [member.2, pi_pos]⟩, image⟩
    · exact ⟨⟨t+2*π, by constructor <;> linarith [member.1, pi_pos]⟩,
        (Circle.exp_add_two_pi t).trans image⟩
  · intro homeomorphic
    obtain ⟨e, _⟩ := isHomeomorph_iff_exists_homeomorph.mp homeomorphic
    letI := e.symm.compactSpace
    have closed := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (Ico 0 (2*π)))).isClosed
    have edge : 2*π ∈ closure (Ico 0 (2*π)) := by rw [closure_Ico positive.ne]; simp [positive.le]
    rw [closed.closure_eq] at edge
    exact lt_irrefl _ edge.2
abbrev HalfOpenCircleParametrization := exercise_3_8_9_corrected

open Real in
-- 153:3-8 Approaching the cut from below makes any half-open angle inverse discontinuous at one.
theorem p153_l03 (angle : Circle → ℝ)
    (inverse : ∀ t ∈ Ico 0 (2*π), angle (Circle.exp t) = t) :
    ¬ContinuousAt angle 1 := by
  let t := fun n : ℕ => 2*π - 1/(n+1:ℝ)
  have limit : Tendsto t atTop (𝓝 (2*π)) := by
    simpa [t] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (2*π)
  have circle : Tendsto (fun n => Circle.exp (t n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (isLocalHomeomorph_circleExp.continuous.tendsto _).comp limit
  have back : Tendsto (fun n => angle (Circle.exp (t n))) atTop (𝓝 (2*π)) := by
    apply limit.congr'
    filter_upwards [limit.eventually (lt_mem_nhds (by positivity : 0 < 2*π))] with n positive
    exact (inverse _ ⟨positive.le, sub_lt_self _ (by positivity)⟩).symm
  intro regular
  have zero : angle 1 = 0 := by simpa using inverse 0 ⟨le_rfl, by positivity⟩
  exact (by positivity : 0 < 2*π).ne
    (zero.symm.trans (tendsto_nhds_unique (regular.tendsto.comp circle) back))
abbrev AngleInverseAtCut := p153_l03

abbrev PuncturedSphere := {p : ThreeSpace // ‖p‖ ^ 2 = (1:ℝ) ∧ p ≠ stereo none}
lemma chartWitness (p : PuncturedSphere) : ∃ z, stereo (some z) = p.val := by
  have member : p.val ∈ range stereo := by rw [p040_l44]; exact p.property.1
  obtain ⟨(_ | z), hit⟩ := member
  · exact (p.property.2 hit.symm).elim
  · exact ⟨z, hit⟩

-- 153:9-43 The inverse stereographic chart identifies the punctured sphere with the plane.
def exercise_3_8_10 : PuncturedSphere ≃ₜ ℂ where
  toFun p := ⟨p.val.fst.re/(1-p.val.snd), p.val.fst.im/(1-p.val.snd)⟩
  invFun z := ⟨stereo (some z), p041_l01.2 _, fun eq =>
    Option.some_ne_none z (p041_l01.1.injective eq)⟩
  left_inv p := by
    obtain ⟨z, hit⟩ := chartWitness p
    have back := p041_l01.1 (some z)
    rw [hit, fromSphere] at back
    split at back
    · contradiction
    · apply Subtype.ext
      exact (congrArg stereo back).trans hit
  right_inv z := by
    have back := p041_l01.1 (some z)
    rw [fromSphere] at back
    split at back
    · contradiction
    · exact Option.some.inj back
  continuous_toFun := by
    have nonzero (p : PuncturedSphere) : 1-p.val.snd ≠ 0 := by
      obtain ⟨z, hit⟩ := chartWitness p
      have back := p041_l01.1 (some z)
      intro eq
      simp [hit, fromSphere, (sub_eq_zero.mp eq).symm] at back
    have first : Continuous (fun p : PuncturedSphere => p.val.fst) :=
      (WithLp.continuous_fst 2 ℂ ℝ).comp continuous_subtype_val
    have denominator : Continuous (fun p : PuncturedSphere => 1-p.val.snd) :=
      continuous_const.sub ((WithLp.continuous_snd 2 ℂ ℝ).comp continuous_subtype_val)
    exact continuousPair ((Complex.continuous_re.comp first).div denominator nonzero)
      ((Complex.continuous_im.comp first).div denominator nonzero)
  continuous_invFun := example_3_1_13_iv.1.subtype_mk _
abbrev SphereMinusNorthPole := exercise_3_8_10

-- 153:44-46 Open and closed maps use forward images.
theorem p153_l44 (f : X → Y) :
    (IsOpenMap f ↔ ∀ s, IsOpen s → IsOpen (f '' s)) ∧
    (IsClosedMap f ↔ ∀ s, IsClosed s → IsClosed (f '' s)) := ⟨Iff.rfl, Iff.rfl⟩
abbrev OpenAndClosedMaps := @p153_l44

-- 153:46-48 An open inclusion disproves the test for arbitrary injections.
theorem exercise_3_8_11_counterexample :
    let f := (Subtype.val : Ioi (0:ℝ) → ℝ)
    Injective f ∧ Continuous f ∧ IsOpenMap f ∧ ¬IsHomeomorph f :=
  ⟨Subtype.val_injective, continuous_subtype_val, isOpen_Ioi.isOpenMap_subtype_val,
    fun homeo => p127_l23_counterexample.2 homeo.bijective.2⟩
abbrev OpenInjectionNotOnto := exercise_3_8_11_counterexample

-- 153:46-55 For a bijection either forward-image test characterizes homeomorphisms.
-- `Bijective` replaces one-to-one because of Errata Vasudeva-032.
theorem exercise_3_8_11_corrected {f : X → Y} (bijective : Bijective f) :
    IsHomeomorph f ↔ Continuous f ∧ (IsOpenMap f ∨ IsClosedMap f) := by
  refine ⟨fun homeo => ⟨homeo.continuous, Or.inl homeo.isOpenMap⟩, ?_⟩
  rintro ⟨regular, openMap | closedMap⟩
  · exact ⟨regular, openMap, bijective⟩
  · exact isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨regular, closedMap, bijective⟩
abbrev BijectiveHomeomorphismTest := @exercise_3_8_11_corrected

-- 153:53-55 The closed-image version alone suffices for a bijection.
theorem p153_l53 {f : X → Y} (bijective : Bijective f) :
    IsHomeomorph f ↔ Continuous f ∧ IsClosedMap f :=
  ⟨fun homeo => ⟨homeo.continuous, homeo.isClosedMap⟩, fun pair =>
    (exercise_3_8_11_corrected bijective).mpr ⟨pair.1, Or.inr pair.2⟩⟩
abbrev ClosedBijectionCriterion := @p153_l53

-- 153:56-57 Continuous and open but not a homeomorphism.
theorem exercise_3_8_12_a :
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ IsOpenMap f ∧ ¬IsHomeomorph f :=
  ⟨Prod.fst, continuous_fst, isOpenMap_fst, fun homeo =>
    absurd (homeo.bijective.1 (show Prod.fst ((0,0) : ℝ × ℝ) = Prod.fst (0,1) by rfl))
      (by norm_num)⟩
abbrev OpenProjectionNotHomeomorphic := exercise_3_8_12_a

open Real in
-- 153:65-154:5 The periodic unit-speed-in-turns cover is open but identifies zero and one.
theorem p153_l68 :
    let wrap := fun t : ℝ => Circle.exp (2*π*t)
    Continuous wrap ∧ IsOpenMap wrap ∧ ¬Injective wrap := by
  intro wrap
  let scale := Homeomorph.mulLeft₀ (2*π) (by positivity)
  exact ⟨isLocalHomeomorph_circleExp.continuous.comp scale.continuous,
    isLocalHomeomorph_circleExp.isOpenMap.comp scale.isOpenMap,
    fun inj => zero_ne_one (inj (show wrap 0 = wrap 1 by simp [wrap]))⟩
abbrev OpenPeriodicCircleCover := p153_l68

-- 153:58-59 Continuous and closed but not a homeomorphism.
theorem exercise_3_8_12_b :
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ IsClosedMap f ∧ ¬IsHomeomorph f := by
  refine ⟨fun _ => 0, continuous_const, isClosedMap_const, fun homeo => ?_⟩
  obtain ⟨_, impossible⟩ := homeo.bijective.2 1
  norm_num at impossible
abbrev ClosedConstantNotHomeomorphic := exercise_3_8_12_b

-- 153:60-61 Continuous and closed but not open.
theorem exercise_3_8_12_c :
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ IsClosedMap f ∧ ¬IsOpenMap f := by
  refine ⟨fun _ => 0, continuous_const, isClosedMap_const, fun openMap => ?_⟩
  exact not_isOpen_singleton (0:ℝ) (by simpa using openMap univ isOpen_univ)
abbrev ClosedConstantNotOpen := exercise_3_8_12_c

-- 153:62-154:11 Continuous and open but not closed.
theorem exercise_3_8_12_d :
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ IsOpenMap f ∧ ¬IsClosedMap f := by
  refine ⟨Prod.fst, continuous_fst, isOpenMap_fst, fun closed => ?_⟩
  let curve := {p : ℝ × ℝ | p.1*p.2 = 1}
  have projected : Prod.fst '' curve = ({0} : Set ℝ)ᶜ := by
    ext x
    constructor
    · rintro ⟨⟨x,y⟩, hx, rfl⟩
      change x*y = 1 at hx
      exact left_ne_zero_of_mul_eq_one hx
    · exact fun nonzero => ⟨(x,x⁻¹), mul_inv_cancel₀ nonzero, rfl⟩
  have result := closed curve (isClosed_eq (continuous_fst.mul continuous_snd) continuous_const)
  rw [projected, isClosed_compl_iff] at result
  exact not_isOpen_singleton 0 result
abbrev ProjectionNotClosed := exercise_3_8_12_d

-- 161:69-71 It suffices to test inverse images of basis elements.
theorem exercise_3_8_29 {B : Set (Set Y)} (base : Chapter02.definition_2_3_4 B) (f : X → Y) :
    Continuous f ↔ ∀ s ∈ B, IsOpen (f ⁻¹' s) := base.2.continuous_iff
abbrev BasisPreimageTest := @exercise_3_8_29

end Vasudeva.MetricSpaces.Chapter03
