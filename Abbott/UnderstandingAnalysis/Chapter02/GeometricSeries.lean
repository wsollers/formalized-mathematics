import Abbott.UnderstandingAnalysis.Chapter02.SeriesCriteria
import Mathlib.Algebra.Field.GeomSum

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def GeometricTerm (a r : ℝ) (n : ℕ+) : ℝ := a*r^n.natPred

theorem GeometricSeriesHasSum (a r : ℝ) (hr : |r| < 1) : HasSum (GeometricTerm a r) (a/(1-r)) := by
  apply (Equiv.hasSum_iff (f := GeometricTerm a r) Equiv.pnatEquivNat.symm).1
  convert (hasSum_geometric_of_abs_lt_one hr).mul_left a using 1
  · rfl
  · funext n
    simp [GeometricTerm,Equiv.pnatEquivNat_symm_apply,Nat.natPred_succPNat]
  · rw [div_eq_mul_inv]

theorem example_2_7_5_i (a r : ℝ) (hr : |r| < 1) :
    OrderedSeriesSum (GeometricTerm a r) (a/(1-r)) := HasSumOrderedSeries _ _ (GeometricSeriesHasSum a r hr)
abbrev GeometricSeriesSumFormula := example_2_7_5_i

theorem GeometricTermsTendstoZero (a r : ℝ) (ha : a ≠ 0)
    (h : Tendsto (GeometricTerm a r) atTop (𝓝 0)) : |r| < 1 := by
  have hh := (h.comp OrderIso.pnatIsoNat.symm.tendsto_atTop).div_const a
  have he : (fun n : ℕ => GeometricTerm a r (OrderIso.pnatIsoNat.symm n)/a)=fun n => r^n := by
    funext n
    simp [GeometricTerm,OrderIso.pnatIsoNat_symm_apply,Nat.natPred_succPNat,ha]
  have ht : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) := by
    rw [← he]
    simpa only [Function.comp_def,zero_div] using hh
  exact tendsto_pow_atTop_nhds_zero_iff.1 ht

theorem example_2_7_5_ii (a r : ℝ) (ha : a ≠ 0) :
    ConvergentSeries (GeometricTerm a r) ↔ |r| < 1 :=
  ⟨fun h => GeometricTermsTendstoZero a r ha (theorem_2_7_3 _ h),
    fun hr => ⟨_,example_2_7_5_i a r hr⟩⟩
abbrev NonzeroGeometricSeriesConvergenceCriterion := example_2_7_5_ii

theorem theorem_P085L040 (a r : ℝ) (hr : r ≠ 1) (n : ℕ+) :
    PositivePartialSum (GeometricTerm a r) n = a*(1-r^(n:ℕ))/(1-r) := by
  simp only [PositivePartialSum,GeometricTerm,Nat.natPred_succPNat,← Finset.mul_sum]
  rw [geom_sum_eq hr]
  field_simp
  ring
abbrev FiniteGeometricPartialSumFormula := theorem_P085L040

theorem theorem_P085L032 (a : ℝ) (ha : a ≠ 0) : ¬ ConvergentSeries (GeometricTerm a 1) := by
  rw [example_2_7_5_ii a 1 ha]
  norm_num
abbrev NonzeroConstantSeriesDiverges := theorem_P085L032

theorem ZeroGeometricSeries (r : ℝ) : OrderedSeriesSum (GeometricTerm 0 r) 0 := by
  change Tendsto (PositivePartialSum _) atTop (𝓝 0)
  have he : PositivePartialSum (GeometricTerm 0 r)=fun _ => (0:ℝ) := by
    funext n; simp [PositivePartialSum,GeometricTerm]
  rw [he]
  exact tendsto_const_nhds

end Abbott.UnderstandingAnalysis.Chapter02
