import Tao.Analysis2.Chapter03.CosineNondifferentiability
import Tao.Analysis2.Chapter03.DerivativeSeries

/-! Exercise 4.7.10(d). Failure of the derivative series hypothesis (PDF 106). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Filter Set Topology Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11
  Tao.Analysis1.Chapter07

def cosineSlope (n : ℕ) (x : ℝ) :=
  (1/4 : ℝ)^n * (-Real.sin (32^n * Real.pi * x) * (32^n * Real.pi))

theorem cosineTermSlope (n : ℕ) (x : ℝ) : HasDerivAt (cosineTerm n) (cosineSlope n x) x := by
  have h : HasDerivAt (fun t : ℝ => 32^n * Real.pi * t) (32^n * Real.pi) x := by
    simpa using (hasDerivAt_id' x).const_mul (32^n * Real.pi)
  exact h.cos.const_mul _

theorem exercise_4_7_10_d {a b : ℝ} (hab : a < b) :
    ¬ Absolute (normTerms (fun n (x : ↥(Icc a b)) => cosineSlope n x)) := by
  intro hs
  obtain ⟨x,hx,hy⟩ := exists_between hab
  have hm : x ∈ Icc a b := ⟨hx.le,hy.le⟩
  have hd (n : ℕ) (_ : 0 < n) : Antiderivative (Icc a b) (cosineSlope n) (cosineTerm n) :=
    fun y h => definition_10_1_1_iff.mpr
      ⟨h,closedCluster hab h,(cosineTermSlope n y).hasDerivWithinAt⟩
  have hc (n : ℕ) (_ : 0 < n) : ContinuousOn (cosineSlope n) (Icc a b) := by
    unfold cosineSlope
    fun_prop
  have hp := p065_l59 exercise_4_7_10_a.1
  obtain ⟨f,g,hf,_,hg⟩ := derivativeSeriesOnSet hd hc hs hm ⟨_,remark_3_5_3.mp hp x⟩
  have he : EqOn f WeierstrassFunction (Icc a b) := fun y h =>
    proposition_1_1_20 example_1_1_4 (p065_l59 hf ⟨y,h⟩) (hp y)
  apply exercise_4_7_10_c x
  exact (((withinD (hg x hm)).congr_of_mem (fun _ h => (he h).symm) hm).hasDerivAt
    (Icc_mem_nhds hx hy)).differentiableAt

abbrev DerivativeNormSeriesDivergesOnEverySegment := @exercise_4_7_10_d

end

end Tao.Analysis2.Chapter03
