import Tao.Analysis2.Chapter03.ClosedGeometricSeries
import Tao.Analysis2.Chapter03.PowerIntegral
import Tao.Analysis2.Chapter03.TermwiseIntegration

/-! Example 3.6.3, PDF 68. Restore the constant term and integrate
the geometric series on [0,r]. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology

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

theorem geometricOnPositiveSegment (hr : 0 < r) (hr' : r < 1) :
    UniformSeries (fun n (x : ↥(Icc 0 r)) => powersFromZero n x)
      (fun x => 1/(1-(x : ℝ))) := by
  intro ε hε
  obtain ⟨N, hN, bound⟩ := p068_l55 hr hr' ε hε
  refine ⟨N, hN, fun n hn x => ?_⟩
  exact bound n hn ⟨x.val, (neg_nonpos.mpr hr.le).trans x.property.1, x.property.2⟩

theorem p068_l62 (hr : 0 < r) (hr' : r < 1) :
    ∃ A, ClosedIntervalArea (fun x => 1/(1-x)) 0 r A ∧
      Tendsto (fun N => ∑ n ∈ Finset.range N, r^(n+1)/((n : ℝ)+1)) atTop (𝓝 A) := by
  let coefficient (n : ℕ) := r^((n-1)+1) / (((n-1 : ℕ) : ℝ)+1)
  have term : ∀ n, 0 < n → ClosedIntervalArea (powersFromZero n) 0 r (coefficient n) :=
    fun n _ => p068_l74 hr (n-1)
  exact corollary_3_6_2 (f := fun x => 1/(1-x)) term (geometricOnPositiveSegment hr hr')

abbrev IntegratedGeometricSeries := @p068_l62

end

end Tao.Analysis2.Chapter03
