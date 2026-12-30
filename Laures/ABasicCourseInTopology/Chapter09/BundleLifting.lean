import Laures.ABasicCourseInTopology.Chapter09.Fibrations
import Mathlib.Topology.PartitionOfUnity

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Bundle Set Topology Metric
open scoped unitInterval Classical

variable {X B F Z : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
  [MetricSpace Z] [CompactSpace Z] {p : X → B}

-- A front gives the current time separately for each parameter. Moving within
-- one chart keeps its fiber coordinate fixed, even on stationary trajectories.
def Reached (p : X → B) (motion : C(I × Z,B)) (initial : C(Z,X)) (front : C(Z,I)) :=
  ∃ lifted : C(Z,X), (∀ point, p (lifted point) = motion (front point,point)) ∧
    ∀ point, (∀ time, motion (time,point) = p (initial point)) → lifted point = initial point

lemma advance {motion : C(I × Z,B)} {initial : C(Z,X)} {front next : C(Z,I)}
    (reached : Reached p motion initial front) (chart : Trivialization F p)
    {region : Set Z} (openRegion : IsOpen region)
    (inside : ∀ point ∈ region, motion (front point,point) ∈ chart.baseSet ∧
      motion (next point,point) ∈ chart.baseSet)
    (unchanged : ∀ point ∉ region, ∀ᶠ nearby in 𝓝 point, next nearby = front nearby) :
    Reached p motion initial next := by
  obtain ⟨lifted,over,stationary⟩ := reached
  let update point := chart.toOpenPartialHomeomorph.symm
    (motion (next point,point),(chart (lifted point)).2)
  let patched point := if point ∈ region then update point else lifted point
  have inSource (point) (member : point ∈ region) : lifted point ∈ chart.source :=
    chart.mem_source.mpr ((over point).symm ▸ (inside point member).1)
  have noMove (point) (member : point ∈ region)
      (same : motion (next point,point) = p (lifted point)) : update point = lifted point := by
    unfold update
    rw [same,chart.symm_apply_mk_proj (inSource point member)]
  have continuousPatch : Continuous patched := by
    apply continuous_iff_continuousAt.mpr
    intro center
    by_cases member : center ∈ region
    · have read := (chart.toOpenPartialHomeomorph.continuousAt (inSource center member)).comp
        lifted.continuous.continuousAt
      have write : ContinuousAt update center :=
        (chart.toOpenPartialHomeomorph.symm.continuousAt
          (chart.mem_target.mpr (inside center member).2)).comp
            ((motion.continuous.comp (next.continuous.prodMk continuous_id)).continuousAt.prodMk read.snd)
      apply write.congr
      filter_upwards [openRegion.mem_nhds member] with point inRegion
      exact (if_pos inRegion).symm
    · apply lifted.continuous.continuousAt.congr
      filter_upwards [unchanged center member] with point same
      unfold patched
      split
      · rename_i inRegion
        exact (noMove point inRegion (by rw [same,over])).symm
      · rfl
  refine ⟨⟨patched,continuousPatch⟩,fun point => ?_,fun point constant => ?_⟩
  · change p (patched point) = _
    by_cases member : point ∈ region
    · rw [show patched point = update point from if_pos member]
      exact chart.proj_symm_apply' (inside point member).2
    · rw [show patched point = lifted point from if_neg member,over,
        (unchanged point member).self_of_nhds]
  · change patched point = _
    by_cases member : point ∈ region
    · rw [show patched point = update point from if_pos member,
        noMove point member (by rw [constant,stationary point constant]),stationary point constant]
    · exact (if_neg member).trans (stationary point constant)

lemma moveAcrossSlab {ready : C(Z,I) → Prop} {lower upper : I}
    (ordered : lower ≤ upper) (reached : ready (ContinuousMap.const Z lower))
    (patch : Z → Set Z) (openPatch : ∀ point, IsOpen (patch point))
    (contains : ∀ point, point ∈ patch point)
    (step : ∀ (center : Z) (front next : C(Z,I)), ready front →
      (∀ z, lower ≤ front z) → (∀ z, front z ≤ next z) → (∀ z, next z ≤ upper) →
      (∀ z ∉ patch center, ∀ᶠ nearby in 𝓝 z, next nearby = front nearby) → ready next) :
    ready (ContinuousMap.const Z upper) := by
  obtain ⟨bumps,subordinate⟩ := BumpCovering.exists_isSubordinate isClosed_univ patch openPatch
    (fun point _ => mem_iUnion.mpr ⟨point,contains point⟩)
  let plateau center := interior {point | bumps center point = 1}
  have cover : univ ⊆ ⋃ center, plateau center := by
    intro point _
    obtain ⟨center,locallyOne⟩ := bumps.eventuallyEq_one' point (mem_univ point)
    exact mem_iUnion.mpr ⟨center,mem_interior_iff_mem_nhds.mpr locallyOne⟩
  obtain ⟨centers,finiteCover⟩ := isCompact_univ.elim_finite_subcover plateau
    (fun _ => isOpen_interior) cover
  have process (batch : Finset Z) : ∃ front : C(Z,I), ready front ∧
      (∀ point, front point ∈ Icc lower upper) ∧
      ∀ center ∈ batch, ∀ point ∈ plateau center, front point = upper := by
    induction batch using Finset.induction_on with
    | empty => exact ⟨_,reached,fun _ => ⟨le_rfl,ordered⟩,by simp⟩
    | @insert center batch _ previous =>
      obtain ⟨front,atFront,bounds,completed⟩ := previous
      let height : C(Z,I) := ⟨fun point => ⟨bumps center point,bumps.nonneg _ _,bumps.le_one _ _⟩,
        (bumps center).continuous.subtype_mk _⟩
      let next : C(Z,I) := ⟨fun point => max (front point) (min upper (height point)),
        front.continuous.max (continuous_const.min height.continuous)⟩
      have nextBounds (point) : next point ∈ Icc lower upper :=
        ⟨(bounds point).1.trans (le_max_left _ _),max_le (bounds point).2 (min_le_left _ _)⟩
      refine ⟨next,step center front next atFront (fun z => (bounds z).1)
        (fun z => le_max_left _ _) (fun z => (nextBounds z).2) ?_,nextBounds,?_⟩
      · intro point outside
        have off : point ∉ tsupport (bumps center) := fun member => outside (subordinate center member)
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds off] with nearby away
        have zeroHeight : height nearby = 0 := Subtype.ext (not_not.mp
          (fun nonzero => away (subset_closure (show nearby ∈ Function.support (bumps center) from nonzero))))
        change max _ (min upper (height nearby)) = _
        rw [zeroHeight,min_eq_right (show (0 : I) ≤ upper from bot_le),
          max_eq_left (show (0 : I) ≤ front nearby from bot_le)]
      · intro index member point onPlateau
        change max (front point) (min upper (height point)) = upper
        rcases Finset.mem_insert.mp member with rfl|earlier
        · have atTop : point ∈ {z | bumps index z = 1} := interior_subset onPlateau
          have full : height point = 1 := Subtype.ext atTop
          rw [full,min_eq_left (show upper ≤ (1 : I) from le_top),max_eq_right (bounds point).2]
        · rw [completed index earlier point onPlateau,max_eq_left (min_le_left _ _)]
  obtain ⟨front,lift,_,completed⟩ := process centers
  have finished : front = ContinuousMap.const Z upper := by
    apply ContinuousMap.ext
    intro point
    obtain ⟨center,member,onPlateau⟩ := mem_iUnion₂.mp (finiteCover (mem_univ point))
    exact completed center member point onPlateau
  rwa [← finished]

-- The smaller open ball supports the advance. Its closed box is still
-- inside one member of the cover throughout the time slab.
lemma liftByFronts (motion : C(I × Z,B)) (region : B → Set B)
    (opened : ∀ b, IsOpen (region b)) (covers : ∀ b, b ∈ region b)
    (ready : C(Z,I) → Prop) (start : ready (ContinuousMap.const Z 0))
    (step : ∀ (center : Z) (r : ℝ), 0 < r → ∀ (b : B) (front next : C(Z,I)),
      ready front → (∀ z, front z ≤ next z) →
      (∀ z, dist z center ≤ r → ∀ t ∈ Icc (front z) (next z), motion (t,z) ∈ region b) →
      (∀ z ∉ ball center r, ∀ᶠ nearby in 𝓝 z, next nearby = front nearby) → ready next) :
    ready (ContinuousMap.const Z 1) := by
  obtain ⟨width,positive,small⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun center => (opened center).preimage motion.continuous)
    (fun point _ => mem_iUnion.mpr ⟨motion point,covers _⟩)
  obtain ⟨mesh,first,ordered,⟨last,ends⟩,subordinate⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (fun center => isOpen_ball (x := center) (ε := width))
      (fun time _ => mem_iUnion.mpr ⟨time,mem_ball_self positive⟩)
  have byStage (stage : ℕ) : ready (ContinuousMap.const Z (mesh stage)) := by
    induction stage with
    | zero => rw [first]; exact start
    | succ stage previous =>
      obtain ⟨time,withinWidth⟩ := subordinate stage
      choose center withinChart using fun point => small (time,point) (mem_univ _)
      refine moveAcrossSlab (ready := ready) (ordered (Nat.le_succ stage)) previous
        (fun point => ball point (width / 2)) (fun _ => isOpen_ball)
        (fun _ => mem_ball_self (half_pos positive)) ?_
      intro origin front next atFront lower increasing upper
      refine step origin _ (half_pos positive) (center origin) front next atFront increasing ?_
      intro point nearby t between
      apply withinChart origin
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      exact ⟨withinWidth ⟨(lower point).trans between.1,between.2.trans (upper point)⟩,
        nearby.trans_lt (half_lt_self positive)⟩
  simpa [ends last le_rfl] using byStage last

theorem p207_l14 (products : LocallyTrivial F p) (motion : C(I × Z,B)) (initial : C(Z,X))
    (start : ∀ point, motion (0,point) = p (initial point)) :
    Reached p motion initial (ContinuousMap.const Z 1) := by
  choose chart inPatch using products
  refine liftByFronts motion (fun b => (chart b).baseSet) (fun b => (chart b).open_baseSet)
    inPatch (Reached p motion initial) ⟨initial,fun point => (start point).symm,fun _ _ => rfl⟩ ?_
  intro center r _ b front next atFront increasing inside unchanged
  refine advance atFront (chart b) isOpen_ball ?_ unchanged
  intro z member
  have here := inside z (mem_ball.mp member).le
  exact ⟨here _ ⟨le_rfl,increasing z⟩,here _ ⟨increasing z,le_rfl⟩⟩
abbrev LiftByFiniteChartAdvances := @p207_l14

theorem theorem_9_5_4 (products : LocallyTrivial F p) : SerreFibration p := by
  refine ⟨locallyTrivialContinuous products,fun dimension initial motion start => ?_⟩
  let stretched : C(I × (I × Box dimension),B) :=
    ⟨fun pair => motion (pair.1 * pair.2.1,pair.2.2),by fun_prop⟩
  let seed : C(I × Box dimension,X) :=
    ⟨fun pair => initial pair.2,initial.continuous.comp continuous_snd⟩
  obtain ⟨lift,over,fixed⟩ := p207_l14 products stretched seed
    (fun pair => by simpa [stretched,seed] using start pair.2)
  exact ⟨lift,funext fun pair => by simpa [stretched] using over pair,
    fun point => fixed (0,point) (fun time => by simpa [stretched,seed] using start point)⟩
abbrev BundleIsSerreFibration := @theorem_9_5_4

end Laures.ABasicCourseInTopology.Chapter09
