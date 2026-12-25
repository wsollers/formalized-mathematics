import Tao.Analysis2.Chapter04.FormalPowerSeries
import Tao.Analysis1.Chapter07.Boundary

/-! Remark 4.1.4 and Example 4.1.5 (PDF 80). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
open scoped ENNReal

theorem rootsOfPowers {q : ℝ} (hq : 0 ≤ q) (i : ℕ) :
    LabelledRoots 0 (fun n => q^n) i = q := by
  rw [positiveLabelRoot,abs_of_nonneg (pow_nonneg hq _),
    Real.pow_rpow_inv_natCast hq (by omega : i+1 ≠ 0)]

theorem quadraticPowerRoots {q : ℝ} (hq : 0 ≤ q) (i : ℕ) :
    LabelledRoots 0 (fun n => q^(n^2)) i = q^(i+1) := by
  rw [positiveLabelRoot,abs_of_nonneg (pow_nonneg hq _),sq,pow_mul,
    Real.pow_rpow_inv_natCast (pow_nonneg hq _) (by omega : i+1 ≠ 0)]

theorem indexRootLimit :
    Approaches (fun i : ℕ => ((i+1:ℕ):ℝ) ^ (((i+1:ℕ):ℝ)⁻¹)) 1 := by
  simpa only [Nat.cast_add,Nat.cast_one] using proposition_7_5_4

theorem example_4_1_5_a :
    UpperLimit (LabelledRoots 0 (fun n => n*(-2:ℝ)^n)) = ((2:ℝ):EReal) ∧
    Radius (fun n => n*(-2:ℝ)^n) = 1/2 := by
  have hl : Approaches (LabelledRoots 0 (fun n => n*(-2:ℝ)^n)) 2 := by
    have h := indexRootLimit.mul_const 2
    rw [one_mul] at h
    apply h.congr
    intro i
    rw [positiveLabelRoot,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg _),
      Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
      Real.pow_rpow_inv_natCast (abs_nonneg _) (by omega : i+1 ≠ 0)]
    norm_num
  have he := ((EqualEnvelopes ..).mp hl).1
  constructor
  · exact he
  · apply (congrArg (fun L : EReal => L.toENNReal⁻¹) he).trans
    norm_num [one_div]

theorem example_4_1_5_b :
    UpperLimit (LabelledRoots 0 (fun n => (2:ℝ)^(n^2))) = ⊤ ∧
    Radius (fun n => (2:ℝ)^(n^2)) = 0 := by
  have he : UpperLimit (LabelledRoots 0 (fun n => (2:ℝ)^(n^2))) = ⊤ := by
    by_contra h
    obtain ⟨r,hr,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr h)
    obtain ⟨N,hN⟩ := (EventualOuterBounds _).1 _ hr
    have hl := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp
      (tendsto_add_atTop_nat 1)
    obtain ⟨i,hi,ht⟩ := ((eventually_ge_atTop N).and (hl.eventually (eventually_ge_atTop r))).exists
    have hb := EReal.coe_lt_coe_iff.mp (hN i hi)
    rw [quadraticPowerRoots (by norm_num : 0 ≤ (2:ℝ))] at hb
    exact hb.not_ge ht
  exact ⟨he,(p080_l04 _).2 he⟩

theorem example_4_1_5_c :
    UpperLimit (LabelledRoots 0 (fun n => (2:ℝ)⁻¹^(n^2))) = 0 ∧
    Radius (fun n => (2:ℝ)⁻¹^(n^2)) = ∞ := by
  have hl : Approaches (LabelledRoots 0 (fun n => (2:ℝ)⁻¹^(n^2))) 0 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 2⁻¹ by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    exact h.congr fun i => (quadraticPowerRoots (by norm_num : (0:ℝ) ≤ 2⁻¹) i).symm
  have he := ((EqualEnvelopes ..).mp hl).1
  rw [EReal.coe_zero] at he
  exact ⟨he,(p080_l04 _).1 he⟩

abbrev RadiusOneHalf := example_4_1_5_a
abbrev ZeroRadius := example_4_1_5_b
abbrev InfiniteRadius := example_4_1_5_c

theorem remark_4_1_4_range (r : ℝ≥0∞) :
    ∃ c, (UpperLimit (LabelledRoots 0 c)).toENNReal = r ∧ Radius c = r⁻¹ := by
  suffices h : ∃ c, (UpperLimit (LabelledRoots 0 c)).toENNReal = r by
    obtain ⟨c,hc⟩ := h
    exact ⟨c,hc,congrArg (·⁻¹) hc⟩
  by_cases hr : r = ∞
  · refine ⟨fun n => (2:ℝ)^(n^2),?_⟩
    rw [example_4_1_5_b.1,hr,EReal.toENNReal_top]
  · refine ⟨fun n => r.toReal^n,?_⟩
    have h : Approaches (LabelledRoots 0 (fun n => r.toReal^n)) r.toReal :=
      tendsto_const_nhds.congr (fun i => (rootsOfPowers ENNReal.toReal_nonneg i).symm)
    rw [((EqualEnvelopes ..).mp h).1,EReal.real_coe_toENNReal,ENNReal.ofReal_toReal hr]

abbrev EveryRootGrowthAndRadius := remark_4_1_4_range

end

end Tao.Analysis2.Chapter04
