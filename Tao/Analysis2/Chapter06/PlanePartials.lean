import Tao.Analysis2.Chapter06.PlaneGraphs
import Tao.Analysis2.Chapter06.RegularLevel
import Tao.Analysis2.Chapter06.MixedPartialCounterexample

/-! PDF 157. The unit circle and the pair of crossing lines
are instances of x² + a y² - b = 0. Their gradients distinguish
the regular circle from the critical crossing. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set

def planeConstraint (a b : ℝ) (z : RowVector 2) := z 0 ^ 2 + a * z 1 ^ 2 - b

def planeSlope (a : ℝ) (z : RowVector 2) (j : Fin 2) := ![2*z 0,2*a*z 1] j

theorem planePartials (a b : ℝ) (z : RowVector 2) (j : Fin 2) :
    HasPartial univ (scalarMap (planeConstraint a b)) z j (oneRow (planeSlope a z j)) := by
  apply scalarPartial
  have hx := coordinateAlongLine z j 0
  have hy := coordinateAlongLine z j 1
  convert! ((hx.pow 2).add ((hy.pow 2).const_mul a)).sub_const b using 1
  fin_cases j <;> simp [planeSlope]
  ring

theorem planeSmooth (a b : ℝ) : ContinuouslyDifferentiable univ (scalarMap (planeConstraint a b)) := by
  refine ⟨fun j z => oneRow (planeSlope a z j),fun j z _ => planePartials a b z j,fun j => ?_⟩
  have hc : Continuous (fun z => planeSlope a z j) := by
    fin_cases j <;> simp [planeSlope] <;> fun_prop
  exact (oneRowContinuous.comp hc).continuousOn

theorem p157_l25 {z : RowVector 2} (hz : z ∈ planeCircle) :
    ¬ CriticalPoint (n := 1) univ (planeConstraint 1 1) z := by
  intro h
  have hv (j : Fin 2) : planeSlope 1 z j = 0 :=
    congrArg (fun u : RowVector 1 => u 0) (tendsto_nhds_unique
      (planePartials 1 1 z j).2 (h j).2)
  have hu := hv 0
  have hw := hv 1
  simp [planeSlope] at hu hw
  change z 0 ^ 2 + z 1 ^ 2 = 1 at hz
  simp [hu,hw] at hz

abbrev CircleGradientNonzero := @p157_l25

theorem p157_l23 {z : RowVector 2} (hz : z ∈ planeCircle) :
    ∃ (i : Fin 2) (U : Set (RowVector 1)) (V : Set (RowVector 2)) (g : RowVector 1 → ℝ),
      IsOpen U ∧ IsOpen V ∧ z ∈ V ∧ planeCircle ∩ V = coordinateGraph i U g ∧
      ContinuouslyDifferentiable U (scalarMap g) := by
  have he : planeCircle = {y | planeConstraint 1 1 y = 0} := by
    ext y
    simp [planeCircle,planeConstraint,sub_eq_zero]
  have hn := p157_l25 hz
  rw [he] at hz ⊢
  obtain ⟨i,U,V,g,h,hc⟩ := p157_l21 (n := 1) isOpen_univ (planeSmooth 1 1)
    (mem_univ z) hz hn
  exact ⟨i,U,V,g,h.domain,h.neighborhood,h.center,by rw [← h.graph]; ext; exact and_comm,hc⟩

abbrev CircleLocallyAGraph := @p157_l23

theorem p154_l13 {a : ℝ} (ha : a^2 = 1) :
    ∃ U V g, ImplicitPatch (n := 1) 0 univ (planeConstraint 1 1) !₂[a,0] U V g := by
  have hu : planeConstraint 1 1 !₂[a,0] = 0 := by simp [planeConstraint,ha]
  have hv : planeSlope 1 !₂[a,0] 0 ≠ 0 := by
    simp [planeSlope]
    intro he
    simp [he] at ha
  obtain ⟨U,V,g,h,_⟩ := theorem_6_8_1 (n := 1) 0 isOpen_univ (planeSmooth 1 1)
    (mem_univ _) hu (planePartials 1 1 _ 0) hv
  exact ⟨U,V,g,h⟩

abbrev CircleEndpointsHorizontalGraphs := @p154_l13

theorem p157_l27 : CriticalPoint (n := 1) univ (planeConstraint (-1) 0) 0 ∧
    {z | planeConstraint (-1) 0 z = 0} =
      {z : RowVector 2 | z 0 = z 1} ∪ {z | z 0 = -z 1} := by
  constructor
  · intro i
    have he : planeSlope (-1) 0 i = 0 := by fin_cases i <;> simp [planeSlope]
    rw [← he]
    exact planePartials _ _ _ _
  · ext z
    simp [planeConstraint,← sub_eq_add_neg,sub_eq_zero,sq_eq_sq_iff_eq_or_eq_neg]

abbrev CriticalCrossingIsTwoLines := p157_l27

end

end Tao.Analysis2.Chapter06
