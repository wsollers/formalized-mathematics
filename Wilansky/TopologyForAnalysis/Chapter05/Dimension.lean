import Wilansky.TopologyForAnalysis.Chapter05.GeometricTests
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Metric

private theorem equalAntipodalValues (f : ℂ → ℝ) (regular : Continuous f) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ f z = f (-z) := by
  have rank : 1 < Module.rank ℝ ℂ :=
    Module.one_lt_rank_of_one_lt_finrank (by rw [Complex.finrank_real_complex]; norm_num)
  have connected := isPreconnected_sphere rank (0 : ℂ) 1
  have right : (1:ℂ) ∈ sphere (0:ℂ) 1 := by simp [mem_sphere]
  have left : (-1:ℂ) ∈ sphere (0:ℂ) 1 := by simp [mem_sphere]
  have reflected : Continuous (fun z => f (-z)) := regular.comp continuous_neg
  have coincidence : ∃ z ∈ sphere (0:ℂ) 1, f z = f (-z) := by
    rcases le_total (f 1) (f (-1)) with smaller | larger
    · exact connected.intermediate_value₂ right left regular.continuousOn reflected.continuousOn
        smaller (by simpa using smaller)
    · exact connected.intermediate_value₂ left right regular.continuousOn reflected.continuousOn
        (by simpa using larger) larger
  simpa only [mem_sphere,dist_zero_right] using coincidence

-- Avoid the origin everywhere while mapping the unit circle onto an
-- equator, respecting antipodes there.
private def cap (z : ℂ) : Fin 3 → ℝ := ![z.re,z.im,1 - ‖z‖]

private theorem continuousCap : Continuous cap := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact Complex.continuous_re
  · exact Complex.continuous_im
  · exact continuous_const.sub continuous_norm

private theorem capNotOpposite (z : ℂ) : cap z ≠ -cap z := by
  intro equal
  have real : z.re = -z.re := congrFun equal 0
  have imaginary : z.im = -z.im := congrFun equal 1
  have height : 1 - ‖z‖ = -(1 - ‖z‖) := congrFun equal 2
  have zero : z = 0 := Complex.ext (by change z.re = 0; linarith)
    (by change z.im = 0; linarith)
  norm_num [zero] at height

private theorem noContinuousInjection (map : (Fin 3 → ℝ) → ℂ)
    (regular : Continuous map) (distinct : Function.Injective map) : False := by
  let gap (z : ℂ) := map (cap z) - map (-cap z)
  have continuousGap : Continuous gap :=
    (regular.comp continuousCap).sub (regular.comp continuousCap.neg)
  have nonzero (z : ℂ) : gap z ≠ 0 :=
    sub_ne_zero.mpr (distinct.ne (capNotOpposite z))
  have simple : IsSimplyConnected (univ : Set ℂ) := by
    letI := (convex_univ (𝕜 := ℝ) (E := ℂ)).contractibleSpace univ_nonempty
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨branch,continuousBranch,exponential⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    simple isOpen_univ continuousGap.continuousOn (by rintro ⟨z,_,zero⟩; exact nonzero z zero)
  have value (z : ℂ) : Complex.exp (branch z) = gap z := exponential (mem_univ z)
  obtain ⟨z,unit,same⟩ := equalAntipodalValues (fun z => (branch z).im)
    (Complex.continuous_im.comp (continuousOn_univ.mp continuousBranch))
  change (branch z).im = (branch (-z)).im at same
  have opposite : cap (-z) = -cap z := by
    funext i
    fin_cases i <;> simp [cap,unit]
  have flip : gap (-z) = -gap z := by simp [gap,opposite]
  have ratio : Complex.exp (branch (-z) - branch z) = -1 := by
    rw [Complex.exp_sub,value,value,flip,neg_div,div_self (nonzero z)]
  have positive : 0 < (Complex.exp (branch (-z) - branch z)).re := by
    rw [Complex.exp_re,Complex.sub_im,← same,sub_self,Real.cos_zero,mul_one]
    exact Real.exp_pos _
  norm_num [ratio] at positive

theorem problem_5_2_114 : ¬ Homeomorphic Plane (EuclideanSpace ℝ (Fin 3)) := by
  rintro ⟨change⟩
  let coordinates := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  let complex := Complex.orthonormalBasisOneI.repr.symm
  exact noContinuousInjection (complex ∘ change.symm ∘ coordinates.symm)
    (complex.continuous.comp (change.symm.continuous.comp coordinates.symm.continuous))
    (complex.injective.comp (change.symm.injective.comp coordinates.symm.injective))
abbrev PlaneNotHomeomorphicToThreeSpace := problem_5_2_114

end Wilansky.TopologyForAnalysis.Chapter05
