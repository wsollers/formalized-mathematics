import OSearcoid.MetricSpaces.Chapter13.Intervals
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Set Metric Chapter01

private theorem oppositeValues (f : ℂ → ℝ) (regular : Continuous f) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ f z = f (-z) := by
  have rank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  have connected := isConnected_sphere rank (0 : ℂ) (r := 1) zero_le_one
  have first : (1 : ℂ) ∈ sphere 0 1 := by simp
  have last : (-1 : ℂ) ∈ sphere 0 1 := by simp
  have reflected : Continuous (fun z => f (-z)) := regular.comp continuous_neg
  have meeting : ∃ z ∈ sphere (0 : ℂ) 1, f z = f (-z) := by
    rcases le_total (f 1) (f (-1)) with left | right
    · exact connected.2.intermediate_value₂ first last regular.continuousOn
        reflected.continuousOn left (by simpa using left)
    exact connected.2.intermediate_value₂ last first regular.continuousOn
      reflected.continuousOn (by simpa using right) right
  simpa only [mem_sphere, dist_zero_right] using meeting

private theorem diskObstruction (g : ℂ → ℂ) (regular : Continuous g)
    (oddBoundary : ∀ z : ℂ, ‖z‖ = 1 → g (-z) = -g z) : ∃ z, g z = 0 := by
  by_contra! avoids
  haveI : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
  have simple : IsSimplyConnected (univ : Set ℂ) := by unfold IsSimplyConnected; infer_instance
  obtain ⟨branch, continuous, logarithm⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp simple isOpen_univ regular.continuousOn
      (by rintro ⟨z, _, zero⟩; exact avoids z zero)
  obtain ⟨z, unit, same⟩ := oppositeValues (fun z => (branch z).im)
    (Complex.continuous_im.comp (continuousOn_univ.mp continuous))
  have realDiff : branch (-z) - branch z = (((branch (-z)).re - (branch z).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    rw [Complex.sub_im, Complex.ofReal_im, sub_eq_zero]
    exact same.symm
  have branchEquation (point : ℂ) : Complex.exp (branch point) = g point :=
    logarithm (mem_univ point)
  have impossible : Complex.exp (branch (-z) - branch z) = -1 := by
    rw [Complex.exp_sub, branchEquation (-z), branchEquation z, oddBoundary z unit,
      neg_div, div_self (avoids z)]
  rw [realDiff] at impossible
  have negative := congrArg Complex.re impossible
  rw [Complex.exp_ofReal_re, Complex.neg_re, Complex.one_re] at negative
  exact (Real.exp_pos _).not_ge (negative.trans_le (by norm_num))

private def planeCode (p : Euclidean 2) : ℂ := ⟨p 0, p 1⟩

private theorem planeCodeInjective : Function.Injective planeCode := by
  intro x y equal
  ext i
  fin_cases i
  · exact congrArg Complex.re equal
  exact congrArg Complex.im equal

private def cap {n : ℕ} (z : ℂ) : Euclidean n :=
  WithLp.toLp 2 (fun i : Fin n => if i.val = 0 then z.re else
    if i.val = 1 then z.im else 1 - ‖z‖)

private theorem capContinuous (n : ℕ) : Continuous (cap (n := n)) := by
  let coordinates (z : ℂ) (i : Fin n) :=
    if i.val = 0 then z.re else if i.val = 1 then z.im else 1 - ‖z‖
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
    (show Continuous coordinates from ?_)
  apply continuous_pi
  intro i
  unfold coordinates
  by_cases first : i.val = 0
  · simp only [if_pos first]; exact Complex.continuous_re
  by_cases second : i.val = 1
  · simp only [if_neg first, if_pos second]; exact Complex.continuous_im
  simp only [if_neg first, if_neg second]
  exact continuous_const.sub continuous_norm

private theorem capNotZero {n : ℕ} (large : 2 < n) (z : ℂ) : (cap z : Euclidean n) ≠ 0 := by
  intro zero
  have coordinate (i : Fin n) := congrArg (fun p : Euclidean n => p i) zero
  have realPart : z.re = 0 := by simpa [cap] using coordinate ⟨0, by omega⟩
  have imaginaryPart : z.im = 0 := by simpa [cap] using coordinate ⟨1, by omega⟩
  have origin : z = 0 := Complex.ext realPart imaginaryPart
  simpa [cap, origin] using coordinate ⟨2, large⟩

theorem exercise_13_9_general_plane {n : ℕ} (large : 2 < n) :
    ¬ ∃ f : Euclidean n → Euclidean 2, Continuous f ∧ Function.Injective f := by
  rintro ⟨f, regular, injective⟩
  let code := planeCode ∘ f
  have encoding : Continuous planeCode := by
    rw [show planeCode = fun p : Euclidean 2 => (p 0 : ℂ) + (p 1 : ℂ)*Complex.I by
      funext p; exact (Complex.re_add_im (planeCode p)).symm]
    fun_prop
  have continuous := encoding.comp regular
  let gap (z : ℂ) := code (cap z) - code (-cap z)
  have oddBoundary (z : ℂ) (unit : ‖z‖ = 1) : gap (-z) = -gap z := by
    have opposite : (cap (-z) : Euclidean n) = -cap z := by
      ext i
      by_cases first : i.val = 0
      · simp [cap, first]
      by_cases second : i.val = 1 <;> simp [cap, first, second, unit]
    simp [gap, opposite]
  obtain ⟨z, zero⟩ := diskObstruction gap
    ((continuous.comp (capContinuous n)).sub (continuous.comp (capContinuous n).neg)) oddBoundary
  have opposite := injective (planeCodeInjective (sub_eq_zero.mp zero))
  apply capNotZero large z
  ext i
  have coordinate := congrArg (fun p : Euclidean n => p i) opposite
  change cap z i = -cap z i at coordinate
  change cap z i = 0
  linarith
abbrev HigherEuclideanSpacesDoNotInjectContinuouslyIntoThePlane := @exercise_13_9_general_plane

theorem exercise_13_9_general_line {n : ℕ} (large : 1 < n) :
    ¬ HomeomorphicSpaces ℝ (Euclidean n) := by
  have rank : 1 < Module.rank ℝ (Euclidean n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast large
  rintro ⟨pairing⟩
  exact punctureObstruction 0 (isConnected_compl_singleton_of_one_lt_rank rank 0).2 ⟨pairing.symm⟩
abbrev TheLineIsNotHomeomorphicToAnyHigherEuclideanSpace := @exercise_13_9_general_line

theorem exercise_13_9_line_plane : ¬ HomeomorphicSpaces ℝ (Euclidean 2) :=
  exercise_13_9_general_line (by decide)
abbrev TheLineAndPlaneAreNotHomeomorphic := exercise_13_9_line_plane

theorem exercise_13_9_line_space : ¬ HomeomorphicSpaces ℝ (Euclidean 3) :=
  exercise_13_9_general_line (by decide)
abbrev TheLineAndThreeSpaceAreNotHomeomorphic := exercise_13_9_line_space

theorem exercise_13_9_plane_space : ¬ HomeomorphicSpaces (Euclidean 2) (Euclidean 3) := by
  rintro ⟨pairing⟩
  exact exercise_13_9_general_plane (n := 3) (by decide)
    ⟨pairing.symm, pairing.symm.continuous, pairing.symm.injective⟩
abbrev ThePlaneAndThreeSpaceAreNotHomeomorphic := exercise_13_9_plane_space

end OSearcoid.MetricSpaces.Chapter13
