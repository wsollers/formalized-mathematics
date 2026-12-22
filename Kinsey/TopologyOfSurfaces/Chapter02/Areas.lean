import Kinsey.TopologyOfSurfaces.Chapter02.FixedPoints
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set Filter Metric Bornology MeasureTheory
open scoped Topology RealInnerProductSpace
noncomputable section

abbrev CutLine := Circle × ℝ

def height (p : CutLine) (z : ℂ) := ⟪(p.1 : ℂ),z⟫ - p.2
def below (p : CutLine) := {z | height p z < 0}
def area (A : Set ℂ) (p : CutLine) := (volume.restrict A).real (below p)
def excess (A : Set ℂ) (p : CutLine) := area A p - area A (-p)
def bisects (A : Set ℂ) (p : CutLine) := area A p = area A (-p)

theorem figure_2_21 (u : Circle) (R t : ℝ) (z : ℂ) :
    height (u,R-t) z = 0 ↔ ⟪(u : ℂ),z - R • (u : ℂ)⟫ = -t := by
  simp only [height,inner_sub_right,inner_smul_right,real_inner_self_eq_norm_mul_norm,
    Circle.norm_coe]
  constructor <;> intro h <;> linarith
abbrev PerpendicularSweep := figure_2_21

lemma flipHeight (p : CutLine) (z : ℂ) : height (-p) z = -height p z := by
  simp [height,inner_neg_left,neg_sub]
  <;> ring

private lemma lowerMeasurable (p : CutLine) : MeasurableSet (below p) :=
  (isOpen_lt (show Continuous (height p) by unfold height; fun_prop) continuous_const).measurableSet

theorem p040_l10 (A : Set ℂ) (p : CutLine) :
    area A p = volume.real (below p ∩ A) ∧ area A (-p) = volume.real ({z | 0 < height p z} ∩ A) := by
  have he : below (-p) = {z | 0 < height p z} := by ext; simp [below,flipHeight]
  exact ⟨measureReal_restrict_apply (lowerMeasurable p),
    (measureReal_restrict_apply (μ := volume) (s := A) (lowerMeasurable (-p))).trans (by rw [he])⟩
abbrev AreasOfOppositePieces := p040_l10

private def carrierLine (p : CutLine) : AffineSubspace ℝ ℂ where
  carrier := {z | height p z = 0}
  smul_vsub_vadd_mem' c := by
    intro a b d ha hb hd
    simp only [mem_setOf_eq,height,vsub_eq_sub,vadd_eq_add,inner_add_right,inner_smul_right,
      inner_sub_right] at *
    rw [sub_eq_zero.mp ha,sub_eq_zero.mp hb,sub_eq_zero.mp hd]
    ring

private lemma offLine (A : Set ℂ) (p : CutLine) :
    ∀ᵐ z ∂volume.restrict A, height p z ≠ 0 := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp only [ne_eq,not_not]
  apply Measure.addHaar_affineSubspace volume (carrierLine p)
  intro he
  have hm : (p.2 + 1) • (p.1 : ℂ) ∈ carrierLine p := by rw [he]; trivial
  change ⟪(p.1 : ℂ),(p.2 + 1) • (p.1 : ℂ)⟫ - p.2 = 0 at hm
  rw [inner_smul_right,real_inner_self_eq_norm_mul_norm,Circle.norm_coe] at hm
  linarith

private lemma finiteArea {A : Set ℂ} (h : IsBounded A) :
    IsFiniteMeasure (volume.restrict A) :=
  isFiniteMeasure_restrict.mpr h.measure_lt_top.ne

theorem p040_l11 {A : Set ℂ} (h : IsBounded A) (p : CutLine) :
    area A p + area A (-p) = volume.real A := by
  letI := finiteArea h
  have he : below (-p) =ᵐ[volume.restrict A] ((below p)ᶜ : Set ℂ) := by
    filter_upwards [offLine A p] with z hz
    apply propext
    change height (-p) z < 0 ↔ ¬ height p z < 0
    rw [flipHeight, neg_lt_zero, not_lt]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h (Ne.symm hz)⟩
  rw [area, area, measureReal_congr he, measureReal_add_measureReal_compl (lowerMeasurable p),
    measureReal_restrict_apply_univ]
abbrev AreaDecomposition := @p040_l11

theorem p040_l13 {A : Set ℂ} (h : IsBounded A) : Continuous (area A) ∧ Continuous (excess A) := by
  let μ := (volume : Measure ℂ).restrict A
  letI : IsFiniteMeasure μ := finiteArea h
  let F (p : CutLine) := (below p).indicator (1 : ℂ → ℝ)
  have he : area A = fun p => ∫ z, F p z ∂μ :=
    funext fun p => (integral_indicator_one (μ := μ) (lowerMeasurable p)).symm
  have hc : Continuous (area A) := by
    rw [he,continuous_iff_continuousAt]
    intro p
    refine continuousAt_of_dominated (μ := μ) (F := F) (bound := fun _ => 1)
      (Eventually.of_forall fun q => aestronglyMeasurable_const.indicator (lowerMeasurable q))
      (Eventually.of_forall fun q => Eventually.of_forall fun z => ?_)
      (integrable_const _) ?_
    · by_cases hz : z ∈ below q <;> simp [F,hz]
    · filter_upwards [offLine A p] with z hz
      have ht : Continuous fun q : CutLine => height q z := by
        have hu : Continuous fun q : CutLine => (q.1 : ℂ) :=
          (show Continuous (fun u : Circle => (u : ℂ)) from continuous_subtype_val).comp continuous_fst
        exact (hu.inner continuous_const).sub continuous_snd
      rcases lt_or_gt_of_ne hz with hn | hn
      · apply (continuousAt_const (y := (1:ℝ))).congr_of_eventuallyEq
        filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hn)] with q hq
        exact indicator_of_mem (show z ∈ below q from hq) _
      · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
        filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hn)] with q hq
        exact indicator_of_notMem (show z ∉ below q from not_lt.mpr (le_of_lt hq)) _
  exact ⟨hc,hc.sub (hc.comp continuous_neg)⟩
abbrev JointContinuityOfCutAreas := @p040_l13

theorem p040_l18 {A : Set ℂ} {R : ℝ} (h : A ⊆ ball 0 R) (u : Circle) :
    excess A (u,-R) = -volume.real A ∧ excess A (u,R) = volume.real A := by
  have e (w : Circle) : area A (w,-R) = 0 := by
    have hs : below (w,-R) ∩ A = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro z ⟨hz,ha⟩
      have hr : ‖z‖ < R := by simpa [mem_ball] using h ha
      have hk := abs_real_inner_le_norm (w:ℂ) z
      rw [Circle.norm_coe,one_mul] at hk
      change ⟪(w:ℂ),z⟫ - -R < 0 at hz
      linarith [(abs_le.mp hk).1]
    rw [(p040_l10 _ _).1,hs,measureReal_empty]
  have ha := isBounded_ball.subset h
  have hl := p040_l11 ha (u,-R)
  have hr := p040_l11 ha (u,R)
  have he : area A (-(u,R)) = 0 := e (-u)
  unfold excess
  constructor <;> linarith [e u]
abbrev OppositeSweepEndpoints := @p040_l18

theorem p040_l24 : ¬ ∃ g : Segment01 → ℝ, Continuous g ∧ range g = {(-1:ℝ),1} := by
  letI := Subtype.preconnectedSpace theorem_2_28
  rintro ⟨g,hg,e⟩
  exact p038_l05 (e ▸ isPreconnected_range hg)
abbrev NoTwoSignIntervalSurjection := p040_l24

lemma increasingExcess {A : Set ℂ} (ha : IsBounded A) (u : Circle) :
    Monotone (fun t => excess A (u,t)) := by
  letI := finiteArea ha
  intro s t hst
  have h : area A (u,s) ≤ area A (u,t) := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro z hz
    change ⟪(u:ℂ),z⟫ - s < 0 at hz
    change ⟪(u:ℂ),z⟫ - t < 0
    linarith
  change area A (u,s) - area A (-(u,s)) ≤ area A (u,t) - area A (-(u,t))
  linarith [p040_l11 ha (u,s),p040_l11 ha (u,t)]

theorem p041_l02 {A : Set ℂ} {R : ℝ} (hr : 0 < R) (h : A ⊆ ball 0 R) (u : Circle) :
    ∃ t ∈ Icc (-R) R, bisects A (u,t) := by
  have hc := (p040_l13 (isBounded_ball.subset h)).2
  have hk : Continuous fun t => excess A (u,t) := hc.comp (continuous_const.prodMk continuous_id)
  have e := p040_l18 h u
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (neg_le_self hr.le) hk.continuousOn
    (show (0:ℝ) ∈ Icc (excess A (u,-R)) (excess A (u,R)) by
      rw [e.1,e.2]; exact ⟨neg_nonpos.mpr measureReal_nonneg,measureReal_nonneg⟩)
  exact ⟨t,ht,sub_eq_zero.mp he⟩
abbrev BisectorInEveryDirection := @p041_l02

end
end Kinsey.TopologyOfSurfaces.Chapter02
