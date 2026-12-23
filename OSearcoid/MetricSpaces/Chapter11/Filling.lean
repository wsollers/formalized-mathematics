import OSearcoid.MetricSpaces.Chapter11.Gaps
import OSearcoid.MetricSpaces.Chapter11.Paths
import OSearcoid.MetricSpaces.Chapter10.Extensions
import Mathlib.Topology.TietzeExtension

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter11

open Set Function Filter Metric Chapter02 Chapter03 Chapter06 Chapter10
open scoped Topology

variable {X : Type*} [MetricSpace X]

theorem p217_l28 (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    ∃ f : cantorSet → X, Continuous f ∧ Surjective f := by
  obtain ⟨f, uniform, onto⟩ := example_10_9_7 X
  exact ⟨f, uniform.continuous, onto⟩
abbrev CompactTargetsAdmitContinuousCantorSurjections := p217_l28

def leftEnd (gap : Deletion) : cantorSet := ⟨gap.val.1, (deletedGap gap.property).1⟩
def rightEnd (gap : Deletion) : cantorSet := ⟨gap.val.2, (deletedGap gap.property).2.1⟩
def cantorTime (x : cantorSet) : unitInterval := ⟨x.val, cantorSet_subset_unitInterval x.property⟩

def p217_l34 (joined : PathwiseConnected X) (f : cantorSet → X) (gap : Deletion) :
    Path (f (leftEnd gap)) (f (rightEnd gap)) := (joined _ _).somePath
abbrev ChooseOneJoiningPathForEachDeletedInterval := @p217_l34

def chosenGap (t : unitInterval) (outside : t.val ∉ cantorSet) : Deletion := by
  let removed := p217_l31 (x := t.val) ⟨t.property, outside⟩
  exact ⟨(removed.choose, removed.choose_spec.choose), removed.choose_spec.choose_spec.1⟩

theorem chosenGapContains (t : unitInterval) (outside : t.val ∉ cantorSet) :
    t.val ∈ Ioo (chosenGap t outside).val.1 (chosenGap t outside).val.2 := by
  let removed := p217_l31 (x := t.val) ⟨t.property, outside⟩
  exact removed.choose_spec.choose_spec.2 ▸
    mem_connectedComponentIn (show t.val ∈ Icc 0 1 \ cantorSet from ⟨t.property, outside⟩)

open Classical in
def p217_l37 (joined : PathwiseConnected X) (f : cantorSet → X) (t : unitInterval) : X :=
  if member : t.val ∈ cantorSet then f ⟨t.val, member⟩
  else
    let gap := chosenGap t member
    (p217_l34 joined f gap).extend ((t.val-gap.val.1)/(gap.val.2-gap.val.1))
abbrev FillEachDeletedThirdByRescalingItsChosenPath := @p217_l37

theorem p217_l37_parameter (t : unitInterval) (outside : t.val ∉ cantorSet) :
    let gap := chosenGap t outside
    (t.val-gap.val.1)/(gap.val.2-gap.val.1) ∈ Ioo (0 : ℝ) 1 := by
  have between := chosenGapContains t outside
  have width := sub_pos.mpr (between.1.trans between.2)
  exact ⟨div_pos (sub_pos.mpr between.1) width,
    (div_lt_one width).mpr (sub_lt_sub_right between.2 _)⟩
abbrev EveryRescaledParameterIsStrictlyInsideTheUnitInterval := @p217_l37_parameter

theorem p217_l37_interval (joined : PathwiseConnected X) (f : cantorSet → X) (gap : Deletion) :
    let times := {t : unitInterval | t.val ∈ Icc gap.val.1 gap.val.2}
    let track (t : unitInterval) :=
      (p217_l34 joined f gap).extend ((t.val - gap.val.1) / (gap.val.2 - gap.val.1))
    EqOn (p217_l37 joined f) track times ∧ ContinuousOn (p217_l37 joined f) times := by
  intro times track
  have ends := deletedGap gap.property
  have width := sub_pos.mpr ends.2.2.1
  have agrees : EqOn (p217_l37 joined f) track times := by
    intro t between
    rcases between.1.eq_or_lt with same | above
    · have member : t.val ∈ cantorSet := same ▸ ends.1
      have parameter : (t.val - gap.val.1) / (gap.val.2 - gap.val.1) = 0 := by
        rw [← same, sub_self, zero_div]
      unfold p217_l37 track
      rw [dif_pos member, parameter, Path.extend_zero]
      exact congrArg f (Subtype.ext same.symm)
    rcases between.2.eq_or_lt with same | below
    · have member : t.val ∈ cantorSet := same.symm ▸ ends.2.1
      have parameter : (t.val - gap.val.1) / (gap.val.2 - gap.val.1) = 1 := by
        rw [same, div_self width.ne']
      unfold p217_l37 track
      rw [dif_pos member, parameter, Path.extend_one]
      exact congrArg f (Subtype.ext same)
    have outside := ends.2.2.2 _ ⟨above, below⟩
    have chosen := deletedGap (chosenGap t outside).property
    have equal := (gapComponent cantorSet_subset_unitInterval chosen
      (chosenGapContains t outside)).symm.trans
        (gapComponent cantorSet_subset_unitInterval ends (x := t.val) ⟨above, below⟩)
    have unique : chosenGap t outside = gap := by
      apply Subtype.ext
      apply Prod.ext
      · simpa only [csInf_Ioo chosen.2.2.1, csInf_Ioo ends.2.2.1] using congrArg sInf equal
      simpa only [csSup_Ioo chosen.2.2.1, csSup_Ioo ends.2.2.1] using congrArg sSup equal
    unfold p217_l37
    rw [dif_neg outside]
    exact congrArg (fun interval : Deletion =>
      (p217_l34 joined f interval).extend
        ((t.val - interval.val.1) / (interval.val.2 - interval.val.1))) unique
  have regular : Continuous track := (p217_l34 joined f gap).continuous_extend.comp
    ((continuous_subtype_val.sub continuous_const).div_const _)
  exact ⟨agrees, regular.continuousOn.congr agrees⟩
abbrev EachFilledClosedGapIndividuallyCarriesAContinuousTrack := @p217_l37_interval

theorem p217_l40 (joined : PathwiseConnected X) {f : cantorSet → X} (onto : Surjective f) :
    (∀ x, p217_l37 joined f (cantorTime x) = f x) ∧ Surjective (p217_l37 joined f) := by
  have agrees (x : cantorSet) : p217_l37 joined f (cantorTime x) = f x := by
    simp [p217_l37, cantorTime, x.property]
  refine ⟨agrees, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := onto y
  exact ⟨cantorTime x, agrees x⟩
abbrev FillingTheGapsPreservesTheCantorValuesAndSurjectivity := @p217_l40

def comb : Set (ℝ × ℝ) := (teeth ×ˢ Icc 0 1) ∪ (Icc 0 1 ×ˢ {0})

theorem combCompact : IsCompact comb :=
  (example_6_1_7.isCompact_insert_range.prod isCompact_Icc).union
    (isCompact_Icc.prod isCompact_singleton)

private theorem combOrigin : ((0,0) : ℝ × ℝ) ∈ comb := Or.inr ⟨⟨le_rfl, zero_le_one⟩, rfl⟩

theorem combJoined : IsPathConnected comb := by
  have base : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) :=
    (convex_Icc _ _).prod (convex_singleton _)
  have originOnBase : ((0,0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) :=
    ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
  refine ⟨(0,0), combOrigin, ?_⟩
  rintro ⟨x,y⟩ (tooth | ground)
  · have column : x ∈ teeth := tooth.1
    have bounded : x ∈ Icc (0 : ℝ) 1 := by
      rcases column with equal | ⟨n, equal⟩
      · rw [show x = 0 from equal]; exact ⟨le_rfl, zero_le_one⟩
      rw [← equal]; exact ⟨(reciprocalBounds n).1.le, (reciprocalBounds n).2⟩
    have vertical : Convex ℝ ({x} ×ˢ Icc (0 : ℝ) 1) :=
      (convex_singleton _).prod (convex_Icc _ _)
    have toFoot : JoinedIn comb (0,0) (x,0) :=
      .of_segment_subset ((base.segment_subset (y := (x,0)) originOnBase ⟨bounded, rfl⟩).trans
        subset_union_right)
    refine toFoot.trans (.of_segment_subset ((vertical.segment_subset (x := (x,0)) (y := (x,y))
      ⟨rfl, le_rfl, zero_le_one⟩ ⟨rfl, tooth.2⟩).trans ?_))
    rintro ⟨u,v⟩ member
    exact .inl ⟨(show u = x from member.1).symm ▸ column, member.2⟩
  exact .of_segment_subset ((base.segment_subset originOnBase ground).trans subset_union_right)

private theorem noCombPath {f : unitInterval → comb} (continuous : Continuous f)
    (onto : Surjective f) : False := by
  let tip (n : ℕ) : comb := ⟨(reciprocal n, 1), .inl ⟨.inr ⟨n, rfl⟩, zero_le_one, le_rfl⟩⟩
  choose time reaches using fun n => onto (tip n)
  let path := definition_11_7_1 (⟨f, continuous⟩ : C(unitInterval, comb))
  let travel (t : ℝ) := (path.extend t).val
  have regular : Continuous travel := continuous_subtype_val.comp path.continuous_extend
  have hit (n : ℕ) : travel (time n).val = (reciprocal n, 1) := by
    unfold travel
    rw [path.extend_extends']
    exact congrArg Subtype.val (reaches n)
  obtain ⟨t, _, indices, increasing, approaches⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => (time n).val) (fun n => (time n).property)
  have tipLimit : Tendsto (travel ∘ ((fun n => (time n).val) ∘ indices)) atTop (𝓝 (0,1)) := by
    simp only [Function.comp_def, hit]
    exact (example_6_1_7.comp increasing.tendsto_atTop).prodMk_nhds tendsto_const_nhds
  have atLimit := tendsto_nhds_unique ((regular.tendsto t).comp approaches) tipLimit
  have high : IsOpen {s | 0 < (travel s).2} := isOpen_lt continuous_const regular.snd
  obtain ⟨r, positive, above⟩ := Metric.isOpen_iff.mp high t
    (by change 0 < (travel t).2; rw [atLimit]; norm_num)
  have small : ((fun s => (travel s).1) '' ball t r).Countable := by
    apply ((countable_range reciprocal).insert (0 : ℝ)).mono
    rintro _ ⟨s, near, rfl⟩
    rcases (path.extend s).property with column | ground
    · exact column.1
    exact (show 0 < (travel s).2 from above near).ne' (show (travel s).2 = 0 from ground.2) |>.elim
  have constant := (question_11_2_4 small).mp
    ((convex_ball t r).isPreconnected.image _ regular.fst.continuousOn)
  obtain ⟨n, near⟩ := (approaches.eventually (ball_mem_nhds t positive)).exists
  have equal : (travel (time (indices n)).val).1 = (travel t).1 :=
    constant (mem_image_of_mem _ near) (mem_image_of_mem _ (mem_ball_self positive))
  rw [hit, atLimit] at equal
  exact (reciprocalBounds (indices n)).1.ne' equal

theorem example_11_8_7_counterexample :
    comb.Nonempty ∧ IsCompact comb ∧ Pathwise comb ∧
      ¬∃ f : unitInterval → comb, Continuous f ∧ Surjective f :=
  ⟨⟨_, combOrigin⟩, combCompact, combJoined.joinedIn,
    fun ⟨_, continuous, onto⟩ => noCombPath continuous onto⟩
abbrev TheCompactPathConnectedCombIsNotAPathImage := example_11_8_7_counterexample

theorem p217_l39_counterexample :
    ∃ f : cantorSet → comb, Continuous f ∧ Surjective f ∧
      ¬∃ g : unitInterval → comb, Continuous g ∧ ∀ x, g (cantorTime x) = f x := by
  letI := isCompact_iff_compactSpace.mp combCompact
  letI : Nonempty comb := ⟨⟨_, combOrigin⟩⟩
  obtain ⟨f, continuous, onto⟩ := p217_l28 comb
  refine ⟨f, continuous, onto, ?_⟩
  rintro ⟨g, regular, agrees⟩
  apply noCombPath regular
  intro y
  obtain ⟨x, rfl⟩ := onto y
  exact ⟨cantorTime x, agrees x⟩
abbrev NoChoiceOfGapPathsCanContinuouslyExtendACombSurjection := p217_l39_counterexample

theorem p217_l23 : ∃ path : unitInterval → Plane, Continuous path ∧
    range path = {p | p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 1} := by
  obtain ⟨f, continuous, onto⟩ := p217_l28 (unitInterval × unitInterval)
  let coordinates : C(cantorSet, ℝ × ℝ) :=
    ⟨fun x => ((f x).1.val, (f x).2.val), by fun_prop⟩
  obtain ⟨g, agrees⟩ := ContinuousMap.exists_restrict_eq isClosed_cantorSet coordinates
  let clamp := projIcc (0 : ℝ) 1 zero_le_one
  have regular : Continuous clamp := continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))
  let path (t : unitInterval) : Plane :=
    !₂[(clamp (g t.val).1).val, (clamp (g t.val).2).val]
  refine ⟨path, planeMap (by fun_prop) (by fun_prop), ?_⟩
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(clamp (g t.val).1).property, (clamp (g t.val).2).property⟩
  rintro ⟨first, second⟩
  obtain ⟨x, hit⟩ := onto (⟨p 0, first⟩, ⟨p 1, second⟩)
  have values : g x.val = (p 0, p 1) := by
    have fixed : g x.val = ((f x).1.val, (f x).2.val) := DFunLike.congr_fun agrees x
    rw [fixed, hit]
  refine ⟨cantorTime x, ?_⟩
  dsimp only [path, cantorTime]
  rw [values]
  ext i
  fin_cases i <;> simp [clamp, projIcc_of_mem _ first, projIcc_of_mem _ second]
abbrev AContinuousPlanarPathFillsTheClosedUnitSquare := p217_l23

end OSearcoid.MetricSpaces.Chapter11
