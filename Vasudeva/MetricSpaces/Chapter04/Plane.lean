import Vasudeva.MetricSpaces.Chapter04.Paths
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter04
open Set

private def waypoint (height : ℝ) : ℂ := ⟨1, height⟩

private lemma segmentMissesZero {z : ℂ} {height : ℝ} (nonzero : z ≠ 0)
    (avoid : height ≠ z.im / z.re) : segment ℝ z (waypoint height) ⊆ {0}ᶜ := by
  rintro _ ⟨a, b, _, _, total, rfl⟩ atZero
  change a • z + b • waypoint height = 0 at atZero
  have horizontal := congrArg Complex.re atZero
  have vertical := congrArg Complex.im atZero
  simp [Complex.smul_re, Complex.smul_im, waypoint] at horizontal vertical
  have first : a ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at horizontal
    linarith
  have proportional : height * z.re = z.im := by
    apply mul_left_cancel₀ first
    linear_combination height * horizontal - vertical
  have realPart : z.re ≠ 0 := by
    intro zero
    apply nonzero
    exact Complex.ext zero (by rw [← proportional, zero, mul_zero] <;> rfl)
  exact avoid ((eq_div_iff realPart).mpr proportional)

theorem p176_l19 {z w : ℂ} (first : z ≠ 0) (second : w ≠ 0) :
    {v : ℂ | segment ℝ z v ⊆ {0}ᶜ ∧ segment ℝ w v ⊆ {0}ᶜ}.Infinite := by
  have many := (finite_singleton (w.im / w.re)).insert (z.im / z.re)
  have injective : Function.Injective waypoint := fun _ _ same => congrArg Complex.im same
  apply (many.infinite_compl.image injective.injOn).mono
  rintro _ ⟨height, avoids, rfl⟩
  exact ⟨segmentMissesZero first (fun eq => avoids (.inl eq)),
    segmentMissesZero second (fun eq => avoids (.inr eq))⟩
abbrev InfinitelyManyTwoSegmentDetours := @p176_l19

theorem exercise_4_4_8_a :
    IsPathConnected ({0}ᶜ : Set ℂ) ∧ IsConnected ({0}ᶜ : Set ℂ) := by
  have paths : IsPathConnected ({0}ᶜ : Set ℂ) := by
    refine isPathConnected_iff.mpr ⟨⟨1, one_ne_zero⟩, ?_⟩
    intro z first w second
    obtain ⟨v, left, right⟩ := (p176_l19 first second).nonempty
    exact (JoinedIn.of_segment_subset left).trans (JoinedIn.of_segment_subset right).symm
  exact ⟨paths, paths.isConnected⟩
abbrev PuncturedPlanePaths := exercise_4_4_8_a

def circleSet : Set ℂ := {z | ‖z‖ = 1}
def radial (z : ℂ) := z / (‖z‖ : ℂ)

theorem p176_l21 :
    ContinuousOn radial ({0}ᶜ : Set ℂ) ∧ radial '' ({0}ᶜ : Set ℂ) = circleSet := by
  constructor
  · apply continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
    intro z nonzero
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nonzero)
  ext z
  constructor
  · rintro ⟨w, nonzero, rfl⟩
    change ‖w / (‖w‖ : ℂ)‖ = 1
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr nonzero)]
  · intro unit
    change ‖z‖ = 1 at unit
    refine ⟨z, ?_, by simp [radial, unit]⟩
    intro zero
    rw [mem_singleton_iff.mp zero, norm_zero] at unit
    exact zero_ne_one unit
abbrev RadialProjectionOntoCircle := p176_l21

theorem exercise_4_4_8_b : IsConnected circleSet := by
  rw [← p176_l21.2]
  exact exercise_4_4_8_a.2.image radial p176_l21.1
abbrev ConnectedUnitCircle := exercise_4_4_8_b

abbrev Entries := EuclideanSpace ℝ (Fin 4)
def rows (a b : ℝ) : Entries := WithLp.toLp 2 ![a,b,-b,a]
def rotations := range (fun θ : ℝ => rows (Real.cos θ) (Real.sin θ))
def rowComplex (v : Entries) : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I

private lemma continuousRow : Continuous rowComplex := by
  have entry (i : Fin 4) : Continuous (fun v : Entries => (v i : ℂ)) :=
    Complex.continuous_ofReal.comp (PiLp.continuous_apply _ _ i)
  exact (entry 0).add ((entry 1).mul continuous_const)

private lemma continuousRows : Continuous (fun z : ℂ => rows z.re z.im) := by
  have entries : Continuous (fun z : ℂ => ![z.re,z.im,-z.im,z.re]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp entries

private lemma rowUnit {v : Entries} (rotation : v ∈ rotations) : rowComplex v ∈ circleSet := by
  obtain ⟨θ, rfl⟩ := rotation
  change ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ = 1
  rw [Complex.ofReal_cos, Complex.ofReal_sin]
  exact Complex.norm_cos_add_sin_mul_I θ

private lemma rowsRotate {z : ℂ} (unit : z ∈ circleSet) : rows z.re z.im ∈ rotations := by
  change ‖z‖ = 1 at unit
  have first : Real.cos z.arg = z.re := by simpa [unit] using Complex.norm_mul_cos_arg z
  have second : Real.sin z.arg = z.im := by simpa [unit] using Complex.norm_mul_sin_arg z
  exact ⟨z.arg, congrArg₂ rows first second⟩

def p176_l22 : rotations ≃ₜ circleSet where
  toFun v := ⟨rowComplex v.val, rowUnit v.property⟩
  invFun z := ⟨rows z.val.re z.val.im, rowsRotate z.property⟩
  left_inv := by
    rintro ⟨_, ⟨θ, rfl⟩⟩
    apply Subtype.ext
    have recover (a b : ℝ) : rows (rowComplex (rows a b)).re (rowComplex (rows a b)).im =
        rows a b := by simp [rowComplex, rows]
    exact recover (Real.cos θ) (Real.sin θ)
  right_inv := by
    intro z
    apply Subtype.ext
    change rowComplex (rows z.val.re z.val.im) = z.val
    exact Complex.re_add_im _
  continuous_toFun := (continuousRow.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuousRows.comp continuous_subtype_val).subtype_mk _
abbrev RotationCircleHomeomorphism := p176_l22

theorem exercise_4_4_8_c : IsConnected rotations :=
  isConnected_iff_connectedSpace.mpr
    (p176_l22.connectedSpace_iff.mpr (isConnected_iff_connectedSpace.mp exercise_4_4_8_b))
abbrev ConnectedRotationMatrices := exercise_4_4_8_c

end Vasudeva.MetricSpaces.Chapter04
