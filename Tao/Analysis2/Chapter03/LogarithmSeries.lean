import Tao.Analysis2.Chapter03.UniformIntegration
import Tao.Analysis2.Chapter03.ClosedGeometricSeries
import Tao.Analysis2.Chapter03.PowerIntegral
import Tao.Analysis1.Chapter11.Fundamental
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Example 3.6.3 (PDF 68–69). As in the example, the logarithmic derivative
is used here before the development of the logarithm in §4.5. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Tao.Analysis1.Chapter07 Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11

variable {r : ℝ}

def powersFromZero (n : ℕ) (x : ℝ) := x^(n-1)

theorem p068_l55 (hr : 0 < r) (hr' : r < 1) :
    UniformSeries (fun n (x : ↥(centeredSegment r)) => powersFromZero n x)
      (fun x => 1 / (1 - (x : ℝ))) := by
  intro ε hε
  obtain ⟨N,hN,hb⟩ := (example_3_5_8 hr hr').1 ε hε
  refine ⟨N+1,by omega,?_⟩
  rintro (_|n) hn x
  · omega
  have h := hb n (by omega) x
  change |geometricPartial n x - (x : ℝ)/(1-x)| < ε at h
  change |(∑ i ∈ Finset.range (n+1), (x : ℝ)^i) - 1/(1-x)| < ε
  have hx : (x : ℝ) < 1 := x.property.2.trans_lt hr'
  have he : 1 / (1 - (x : ℝ)) = x.val/(1-x) + 1 := by
    field_simp [sub_ne_zero.mpr hx.ne']
    ring
  rw [← restoreConstant,he,add_sub_add_right_eq_sub]
  exact h

abbrev UniformGeometricSeriesFromZero := @p068_l55

private theorem powerIntegralOnSet (hr : 0 < r) (n : ℕ) :
    RI (Icc 0 r) (fun x => x^n) (r^(n+1)/((n : ℝ)+1)) := by
  let F (x : ℝ) := x^(n+1)/((n : ℝ)+1)
  have h : Continuous (fun x : ℝ => x^n) := continuous_id.pow n
  obtain ⟨A,hA⟩ := corollary_11_5_2 (h.continuousOn (s := Icc 0 r))
  have hd : Antiderivative (Icc 0 r) (fun x => x^n) F := by
    intro x hx
    refine definition_10_1_1_iff.mpr ⟨hx,closedCluster hr hx,?_⟩
    apply HasDerivAt.hasDerivWithinAt
    apply ((hasDerivAt_pow (n+1) x).div_const ((n : ℝ)+1)).congr_deriv
    simp
    field_simp
  have he := theorem_11_9_4 hr hA hd
  simp [F] at he
  rwa [← he]

theorem p068_l62 (hr : 0 < r) (hr' : r < 1) :
    ∃ A, RI (Icc 0 r) (fun x => 1/(1-x)) A ∧
      SumsTo (fun n => r^(n+1)/((n : ℝ)+1)) A := by
  let t (n : ℕ) := r^((n-1)+1) / (((n-1 : ℕ) : ℝ)+1)
  have h : ∀ n, 0 < n → RI (Icc 0 r) (powersFromZero n) (t n) := fun n _ => powerIntegralOnSet hr (n-1)
  have ht : UniformSeries (fun n (x : ↥(Icc 0 r)) => powersFromZero n x)
      (fun x => 1/(1-(x : ℝ))) := by
    intro ε hε
    obtain ⟨N,hN,hb⟩ := p068_l55 hr hr' ε hε
    refine ⟨N,hN,fun n hn x => ?_⟩
    exact hb n hn ⟨x.val,(neg_nonpos.mpr hr.le).trans x.property.1,x.property.2⟩
  exact integrateSeriesOnSet (f := fun x => 1/(1-x)) h ht

abbrev IntegratedGeometricSeries := @p068_l62

theorem p068_l75 (hr : 0 < r) (hr' : r < 1) :
    Antiderivative (Icc 0 r) (fun x => 1/(1-x)) (fun x => -Real.log (1-x)) := by
  intro x hx
  refine definition_10_1_1_iff.mpr ⟨hx,closedCluster hr hx,?_⟩
  have h : HasDerivAt (fun x : ℝ => 1-x) (-1) x := (hasDerivAt_id' x).const_sub 1
  have ht := (h.log (sub_ne_zero.mpr (hx.2.trans_lt hr').ne')).neg
  apply HasDerivAt.hasDerivWithinAt
  simpa only [Pi.neg_def,neg_div,neg_neg] using ht

abbrev NegativeLogPrimitive := @p068_l75

theorem example_3_6_3 (hr : 0 < r) (hr' : r < 1) :
    SumsTo (fun n => r^(n+1)/((n : ℝ)+1)) (-Real.log (1-r)) := by
  obtain ⟨A,hA,hs⟩ := p068_l62 hr hr'
  have he := theorem_11_9_4 hr hA (p068_l75 hr hr')
  simp at he
  rwa [← he]

abbrev LogarithmByIntegratingPowers := @example_3_6_3

end

end Tao.Analysis2.Chapter03
