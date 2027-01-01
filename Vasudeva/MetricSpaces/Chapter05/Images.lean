import Vasudeva.MetricSpaces.Chapter05.Criteria
import Vasudeva.MetricSpaces.Chapter03.MapExercises

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Set Filter Metric Bornology Topology Function Chapter02
open scoped Real
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem theorem_5_3_1 [CompactSpace X] {f : X → Y} (regular : Continuous f) :
    IsCompact (range f) := isCompact_range regular
abbrev CompactContinuousRange := @theorem_5_3_1

theorem corollary_5_3_2 (e : X ≃ₜ Y) : CompactSpace X ↔ CompactSpace Y := by
  constructor
  · intro compact
    exact isCompact_univ_iff.mp (e.surjective.range_eq ▸ theorem_5_3_1 e.continuous)
  · intro compact
    exact isCompact_univ_iff.mp (e.symm.surjective.range_eq ▸ theorem_5_3_1 e.symm.continuous)
abbrev CompactnessHomeomorphismInvariant := @corollary_5_3_2

theorem corollary_5_3_3 [CompactSpace X] {f : X → Y} (regular : Continuous f) :
    IsBounded (range f) ∧ IsClosed (range f) :=
  (theorem_5_1_5 (theorem_5_3_1 regular)).symm
abbrev ClosedBoundedContinuousRange := @corollary_5_3_3

theorem p190_l06 {a b : ℝ} {f : ℝ → ℝ} (regular : ContinuousOn f (Icc a b)) :
    IsBounded (f '' Icc a b) := (isCompact_Icc.image_of_continuousOn regular).isBounded
abbrev BoundedOnClosedInterval := @p190_l06

theorem proposition_5_3_4_counterexample :
    IsClosed (∅ : Set ℝ) ∧ IsBounded (∅ : Set ℝ) ∧ sSup (∅ : Set ℝ) ∉ (∅ : Set ℝ) := by
  simp
abbrev EmptyCompactSetHasNoExtremes := proposition_5_3_4_counterexample

-- `inhabited` added because of Errata Vasudeva-040.
theorem proposition_5_3_4_corrected {K : Set ℝ} (inhabited : K.Nonempty) (closed : IsClosed K)
    (bounded : IsBounded K) : sSup K ∈ K ∧ sInf K ∈ K :=
  ⟨closed.csSup_mem inhabited bounded.bddAbove, closed.csInf_mem inhabited bounded.bddBelow⟩
abbrev ClosedBoundedSetContainsExtremes := @proposition_5_3_4_corrected

theorem theorem_5_3_5 [Nonempty X] [CompactSpace X] {f : X → ℝ} (regular : Continuous f) :
    IsBounded (range f) ∧ ∃ x y, f x = sSup (range f) ∧ f y = sInf (range f) := by
  obtain ⟨bounded, closed⟩ := corollary_5_3_3 regular
  obtain ⟨⟨x, first⟩, ⟨y, last⟩⟩ := proposition_5_3_4_corrected (range_nonempty f) closed bounded
  exact ⟨bounded, x, y, first, last⟩
abbrev CompactExtremeValueTheorem := @theorem_5_3_5

theorem remark_5_3_6_i :
    ContinuousOn (fun x : ℝ => 1/x) (Ioo 0 1) ∧
    ¬IsBounded ((fun x : ℝ => 1/x) '' Ioo 0 1) ∧ ¬IsCompact (Ioo (0 : ℝ) 1) := by
  refine ⟨continuousOn_const.div continuousOn_id (fun _ inside => inside.1.ne'),
    fun bounded => ?_, example_5_1_2_i.2⟩
  obtain ⟨M, bound⟩ := bounded.bddAbove
  let y := max M 1 + 1
  have large : 1 < y := by unfold y; linarith [le_max_right M 1]
  have inside : 1/y ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_iff₀ (by linarith : 0 < y)).mpr (by linarith)⟩
  have le : y ≤ M := by simpa using bound (mem_image_of_mem (fun x : ℝ => 1/x) inside)
  unfold y at le
  linarith [le_max_left M 1]
abbrev UnboundedReciprocal := remark_5_3_6_i

theorem remark_5_3_6_ii :
    let f := fun x : ℝ => (x-1)/x
    ContinuousOn f (Ioi 1) ∧ IsBounded (f '' Ioi 1) ∧
      IsGLB (f '' Ioi 1) 0 ∧ IsLUB (f '' Ioi 1) 1 ∧
      0 ∉ f '' Ioi 1 ∧ 1 ∉ f '' Ioi 1 ∧ ¬IsCompact (Ioi (1 : ℝ)) := by
  intro f
  have regular : ContinuousOn f (Ioi 1) :=
    (continuousOn_id.sub continuousOn_const).div continuousOn_id
      fun _ inside => (one_pos.trans inside).ne'
  have image : f '' Ioi 1 = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨x, member, rfl⟩
      have large : 1 < x := member
      have positive : 0 < x := by linarith
      exact ⟨div_pos (sub_pos.mpr large) positive, (div_lt_iff₀ positive).mpr (by linarith)⟩
    · rintro ⟨lower, upper⟩
      have positive := sub_pos.mpr upper
      refine ⟨1/(1-y), (lt_div_iff₀ positive).mpr (by linarith), ?_⟩
      unfold f
      field_simp
      ring
  have fails : ¬IsCompact (Ioi (1 : ℝ)) := fun compact =>
    example_5_1_2_i.2 (image ▸ compact.image_of_continuousOn regular)
  rw [image]
  exact ⟨regular, isBounded_Ioo _ _, isGLB_Ioo zero_lt_one, isLUB_Ioo zero_lt_one,
    by simp, by simp, fails⟩
abbrev BothBoundsUnattained := remark_5_3_6_ii

theorem corollary_5_3_7 {a b : ℝ} (ordered : a ≤ b) {f : ℝ → ℝ}
    (regular : ContinuousOn f (Icc a b)) :
    IsBounded (f '' Icc a b) ∧ (∃ x ∈ Icc a b, IsMaxOn f (Icc a b) x) ∧
      ∃ y ∈ Icc a b, IsMinOn f (Icc a b) y :=
  ⟨p190_l06 regular, isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ordered) regular,
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ordered) regular⟩
abbrev IntervalExtremeValueTheorem := @corollary_5_3_7

theorem theorem_5_3_8 [CompactSpace X] {f : X → Y} (regular : Continuous f)
    (bijective : Bijective f) : IsHomeomorph f :=
  isHomeomorph_iff_continuous_bijective.mpr ⟨regular, bijective⟩
abbrev ContinuousCompactBijection := @theorem_5_3_8

def wrap (x : Ico (0 : ℝ) 1) := Circle.exp (2*π*x.val)
def approachingCut (n : ℕ) : Ico (0 : ℝ) 1 :=
  ⟨1 - stepRadius n, sub_nonneg.mpr (p177_l07.1 n).2, sub_lt_self _ (radiusPositive n)⟩

theorem p191_l13_angle (n : ℕ) :
    wrap (approachingCut n) = Circle.exp (-2 * π / ((n : ℝ) + 1)) := by
  change Circle.exp (2*π*(1 - stepRadius n)) = _
  rw [← Circle.exp_sub_two_pi (2*π*(1 - stepRadius n))]
  congr 1
  unfold stepRadius
  ring
abbrev CutAnglesModuloOneTurn := p191_l13_angle

theorem p191_l13 :
    Tendsto (wrap ∘ approachingCut) atTop (𝓝 1) ∧
      ∀ x, ¬Tendsto approachingCut atTop (𝓝 x) := by
  have limit : Tendsto (fun n => (approachingCut n).val) atTop (𝓝 1) := by
    simpa [approachingCut] using radiusLimit.const_sub 1
  constructor
  · simpa [wrap, Function.comp_def] using
      (isLocalHomeomorph_circleExp.continuous.tendsto _).comp (limit.const_mul (2*π))
  · intro x convergence
    exact x.property.2.ne (tendsto_nhds_unique
      ((continuous_subtype_val.tendsto x).comp convergence) limit)
abbrev TurnCutSequence := p191_l13

theorem remark_5_3_9 : Continuous wrap ∧ Bijective wrap ∧
    ∀ g, LeftInverse g wrap → ¬ContinuousAt g 1 := by
  have positive : 0 < 2*π := by positivity
  have scaled (x : Ico (0 : ℝ) 1) : 2*π*x.val ∈ Ico 0 (2*π) :=
    ⟨mul_nonneg positive.le x.property.1, by simpa using mul_lt_mul_of_pos_left x.property.2 positive⟩
  obtain ⟨_, bijective, _⟩ := Chapter03.exercise_3_8_9_corrected
  refine ⟨isLocalHomeomorph_circleExp.continuous.comp (by fun_prop), ⟨?_, ?_⟩, ?_⟩
  · intro x y same
    exact Subtype.ext (mul_left_cancel₀ positive.ne'
      (Circle.exp_injOn_Ico (by simp : 2*π-0 ≤ 2*π) (scaled x) (scaled y) same))
  · intro z
    obtain ⟨t, image⟩ := bijective.2 z
    refine ⟨⟨t.val/(2*π), div_nonneg t.property.1 positive.le,
      (div_lt_iff₀ positive).mpr (by simpa using t.property.2)⟩, ?_⟩
    change Circle.exp (2*π*(t.val/(2*π))) = z
    rw [mul_div_cancel₀ _ positive.ne']
    exact image
  · intro g inverse regular
    exact p191_l13.2 (g 1) (by
      simpa [Function.comp_def, inverse _] using regular.tendsto.comp p191_l13.1)
abbrev DiscontinuousInverseOfOneTurn := remark_5_3_9

theorem theorem_5_3_10 [CompactSpace X] {f : X → Y} (regular : Continuous f) :
    UniformContinuous f ∧ ∀ ε > 0, ∃ δ > 0, ∀ x, f '' ball x δ ⊆ ball (f x) ε := by
  refine ⟨CompactSpace.uniformContinuous_of_continuous regular, fun ε positive => ?_⟩
  obtain ⟨δ, small, controls⟩ := theorem_5_2_10 (fun y => f ⁻¹' ball y (ε/2))
    (fun _ => isOpen_ball.preimage regular)
    (fun x _ => mem_iUnion.mpr ⟨f x, mem_ball_self (half_pos positive)⟩)
  refine ⟨δ, small, fun x => ?_⟩
  obtain ⟨y, sameBall⟩ := controls x
  rintro _ ⟨z, inside, rfl⟩
  have first : dist (f x) y < ε/2 := sameBall (mem_ball_self small)
  have second : dist (f z) y < ε/2 := sameBall inside
  exact mem_ball.mpr (by linarith [dist_triangle (f z) y (f x), dist_comm (f x) y])
abbrev UniformContinuityOnCompactSpaces := @theorem_5_3_10

theorem corollary_5_3_11 {a b : ℝ} {f : ℝ → ℝ} (regular : ContinuousOn f (Icc a b)) :
    UniformContinuousOn f (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous regular
abbrev UniformContinuityOnInterval := @corollary_5_3_11

end Vasudeva.MetricSpaces.Chapter05
