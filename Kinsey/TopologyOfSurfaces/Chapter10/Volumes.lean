import Kinsey.TopologyOfSurfaces.Chapter10.Antipodes
import Kinsey.TopologyOfSurfaces.Chapter02.Areas

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter01 Set Filter Metric Bornology MeasureTheory
open scoped Topology RealInnerProductSpace
noncomputable section

abbrev Space := Chapter02.Point 3
abbrev Plane := Globe × ℝ
def normal (x : Globe) : Space := WithLp.toLp 2 ![x.val.1.re,x.val.1.im,x.val.2]

lemma normal_cont : Continuous normal := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma normal_unit (x : Globe) : ‖normal x‖ = 1 := by
  have h : Complex.normSq x.val.1 + x.val.2 ^ 2 = 1 := x.property
  rw [Complex.normSq_apply] at h
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  have e : (normal x 0)^2 + (normal x 1)^2 + (normal x 2)^2 = 1 := by
    simp [normal]
    nlinarith
  rw [e,Real.sqrt_one]

lemma normal_opposite (x : Globe) : normal (opposite x) = -normal x := by
  ext i
  fin_cases i <;> simp [normal,opposite]

def reversePlane (p : Plane) : Plane := (opposite p.1,-p.2)
lemma reverse_reverse (p : Plane) : reversePlane (reversePlane p) = p :=
  Prod.ext (Chapter07.anti_twice _) (neg_neg _)

def level (p : Plane) (z : Space) := ⟪normal p.1,z⟫ - p.2
def low (p : Plane) := {z | level p z < 0}
def piece (A : Set Space) (p : Plane) := (volume.restrict A).real (low p)
def delta (A : Set Space) (p : Plane) := piece A p - piece A (reversePlane p)
def halves (A : Set Space) (p : Plane) :=
  piece A p = volume.real A / 2 ∧ piece A (reversePlane p) = volume.real A / 2

theorem figure_10_8 (x : Globe) (R t : ℝ) (z : Space) :
    level (x,R-t) z = 0 ↔ ⟪normal x,z-R • normal x⟫ = -t := by
  simp only [level,inner_sub_right,real_inner_smul_self_right,normal_unit]
  constructor <;> intro h <;> linarith
abbrev PlaneAtSweepDistance := figure_10_8

theorem p213_l06 (A : Set Space) (p : Plane) :
    (∀ z, level (reversePlane p) z = -level p z) ∧
    delta A (reversePlane p) = -delta A p := by
  refine ⟨fun z => ?_,by rw [delta,reverse_reverse,delta,neg_sub]⟩
  simp [level,reversePlane,normal_opposite,inner_neg_left]
  <;> ring
abbrev OppositeHalfVolumes := p213_l06

private lemma measurable (p : Plane) : MeasurableSet (low p) :=
  (isOpen_lt (show Continuous (level p) by unfold level; fun_prop) continuous_const).measurableSet

private def carrier (p : Plane) : AffineSubspace ℝ Space where
  carrier := {z | level p z = 0}
  smul_vsub_vadd_mem' c := by
    intro a b d ha hb hd
    simp only [mem_setOf_eq,level,vsub_eq_sub,vadd_eq_add,inner_add_right,real_inner_smul_right,
      inner_sub_right] at *
    rw [sub_eq_zero.mp ha,sub_eq_zero.mp hb,sub_eq_zero.mp hd]
    ring

private lemma offPlane (A : Set Space) (p : Plane) :
    ∀ᵐ z ∂volume.restrict A, level p z ≠ 0 := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp only [ne_eq,not_not]
  apply Measure.addHaar_affineSubspace volume (carrier p)
  intro e
  have h : (p.2+1) • normal p.1 ∈ carrier p := by rw [e]; trivial
  change ⟪normal p.1,(p.2+1) • normal p.1⟫ - p.2 = 0 at h
  rw [real_inner_smul_self_right,normal_unit] at h
  linarith

variable {A : Set Space} {R : ℝ}

theorem p213_l05 (ha : IsBounded A) (p : Plane) :
    piece A p + piece A (reversePlane p) = volume.real A := by
  letI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr ha.measure_lt_top.ne
  have oppositeRegion : low (reversePlane p) =ᵐ[volume.restrict A]
      ((low p)ᶜ : Set Space) := by
    apply Filter.eventuallyEq_set.mpr
    filter_upwards [offPlane A p] with z hz
    change level (reversePlane p) z < 0 ↔ ¬ level p z < 0
    rw [(p213_l06 A p).1 z, neg_lt_zero, not_lt]
    exact ⟨le_of_lt, fun nonnegative => lt_of_le_of_ne nonnegative hz.symm⟩
  rw [piece, piece, measureReal_congr oppositeRegion]
  exact (measureReal_add_measureReal_compl (μ := volume.restrict A) (measurable p)).trans
    (measureReal_restrict_apply_univ (μ := volume) A)
abbrev VolumeSplitsAcrossPlane := @p213_l05

theorem p213_l11 (ha : IsBounded A) (p : Plane) : delta A p = 0 ↔ halves A p := by
  unfold delta halves
  have h := p213_l05 ha p
  constructor
  · intro e; constructor <;> linarith
  · rintro ⟨a,b⟩; linarith
abbrev BalanceMeansHalfOfEach := @p213_l11

theorem p213_l10 (ha : IsBounded A) : Continuous (piece A) ∧ Continuous (delta A) := by
  let μ := (volume : Measure Space).restrict A
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr ha.measure_lt_top.ne
  let F (p : Plane) := (low p).indicator (1 : Space → ℝ)
  have e : piece A = fun p => ∫ z, F p z ∂μ :=
    funext fun p => (integral_indicator_one (μ := μ) (measurable p)).symm
  have hc : Continuous (piece A) := by
    rw [e,continuous_iff_continuousAt]
    intro p
    refine continuousAt_of_dominated (μ := μ) (F := F) (bound := fun _ => 1)
      (Eventually.of_forall fun q => aestronglyMeasurable_const.indicator (measurable q))
      (Eventually.of_forall fun q => Eventually.of_forall fun z => ?_)
      (integrable_const _) ?_
    · by_cases h : z ∈ low q <;> simp [F,h]
    · filter_upwards [offPlane A p] with z hz
      have ht : Continuous fun q : Plane => level q z :=
        ((normal_cont.comp continuous_fst).inner continuous_const).sub continuous_snd
      rcases lt_or_gt_of_ne hz with h|h
      · apply (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq
        filter_upwards [ht.continuousAt.eventually (gt_mem_nhds h)] with q hq
        exact indicator_of_mem (show z ∈ low q from hq) _
      · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
        filter_upwards [ht.continuousAt.eventually (lt_mem_nhds h)] with q hq
        exact indicator_of_notMem (show z ∉ low q from not_lt.mpr (le_of_lt hq)) _
  exact ⟨hc,hc.sub (hc.comp ((Chapter07.anti_cont.comp continuous_fst).prodMk continuous_snd.neg))⟩
abbrev JointContinuityOfCutVolumes := @p213_l10

theorem p213_l08 (h : A ⊆ closedBall 0 R) (x : Globe) :
    piece A (x,-R) = 0 ∧ piece A (x,R) = volume.real A ∧
    delta A (x,-R) = -volume.real A ∧ delta A (x,R) = volume.real A := by
  have e (w : Globe) : piece A (w,-R) = 0 := by
    have empty : low (w,-R) ∩ A = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro z ⟨hz,ha⟩
      have hr : ‖z‖ ≤ R := by simpa [mem_closedBall] using h ha
      have hk := abs_real_inner_le_norm (normal w) z
      rw [normal_unit,one_mul] at hk
      change ⟪normal w,z⟫ - -R < 0 at hz
      linarith [(abs_le.mp hk).1]
    rw [piece,measureReal_restrict_apply (measurable _),empty,measureReal_empty]
  have ha := isBounded_closedBall.subset h
  have a := p213_l05 ha (x,-R)
  have b := p213_l05 ha (x,R)
  have he : piece A (reversePlane (x,R)) = 0 := e (opposite x)
  unfold delta
  refine ⟨e x,?_⟩
  refine ⟨by linarith,by linarith [e x],by linarith⟩
abbrev ExtremePlaneVolumes := @p213_l08

lemma increasing (h : IsBounded A) (x : Globe) : Monotone fun t => delta A (x,t) := by
  letI : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr h.measure_lt_top.ne
  intro s t hst
  have le : piece A (x,s) ≤ piece A (x,t) := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change ⟪normal x,z⟫ - s < 0 at hz
    change ⟪normal x,z⟫ - t < 0
    linarith
  dsimp only [delta]
  linarith [p213_l05 h (x,s),p213_l05 h (x,t)]

lemma shift (h : A ⊆ closedBall 0 R) (x y : Globe) (t : ℝ) :
    delta A (y,t) ≤ delta A (x,t + dist (normal x) (normal y) * R) := by
  let u := t + dist (normal x) (normal y) * R
  have ha := isBounded_closedBall.subset h
  have le : piece A (y,t) ≤ piece A (x,u) := by
    rw [piece,piece,measureReal_restrict_apply (measurable _),
      measureReal_restrict_apply (measurable _)]
    refine measureReal_mono ?_ (ha.subset inter_subset_right).measure_lt_top.ne
    rintro z ⟨hz,hzA⟩
    have hr : ‖z‖ ≤ R := by simpa [mem_closedBall] using h hzA
    have k := (abs_le.mp (abs_real_inner_le_norm (normal x - normal y) z)).2.trans
      (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
    rw [inner_sub_left,← dist_eq_norm] at k
    refine ⟨?_,hzA⟩
    change ⟪normal y,z⟫ - t < 0 at hz
    change ⟪normal x,z⟫ - u < 0
    unfold u
    linarith
  change delta A (y,t) ≤ delta A (x,u)
  unfold delta
  linarith [p213_l05 ha (y,t),p213_l05 ha (x,u)]

theorem p213_l16 (h : A ⊆ closedBall 0 R) (hr : 0 ≤ R) (x : Globe) :
    ∃ t ∈ Icc (-R) R, halves A (x,t) := by
  have ha := isBounded_closedBall.subset h
  have hc : Continuous fun t => delta A (x,t) :=
    (p213_l10 ha).2.comp (continuous_const.prodMk continuous_id)
  obtain ⟨_,_,el,er⟩ := p213_l08 h x
  obtain ⟨t,ht,e⟩ := intermediate_value_Icc (neg_le_self hr) hc.continuousOn
    (show (0:ℝ) ∈ Icc (delta A (x,-R)) (delta A (x,R)) by
      rw [el,er]; exact ⟨neg_nonpos.mpr measureReal_nonneg,measureReal_nonneg⟩)
  exact ⟨t,ht,(p213_l11 ha _).mp e⟩
abbrev PlaneBisectorForEachNormal := @p213_l16

end
end Kinsey.TopologyOfSurfaces.Chapter10
