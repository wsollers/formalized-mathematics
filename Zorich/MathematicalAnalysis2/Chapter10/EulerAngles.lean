import Zorich.MathematicalAnalysis2.Chapter10.MovingFrame
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Real

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

-- PDF 87:18–21. Use the Z–Y–Z convention for the Euler angles.
def rotateAboutThirdAxis (a : ℝ) : FrameMatrix :=
  !![cos a, -sin a, 0; sin a, cos a, 0; 0, 0, 1]

def rotateAboutSecondAxis (b : ℝ) : FrameMatrix :=
  !![cos b, 0, sin b; 0, 1, 0; -sin b, 0, cos b]

private theorem thirdAxisRotation (a : ℝ) : rotateAboutThirdAxis a ∈ SO₃ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, rotateAboutThirdAxis] <;>
      nlinarith [sin_sq_add_cos_sq a]
  rw [Matrix.det_fin_three]
  simp [rotateAboutThirdAxis]
  nlinarith [sin_sq_add_cos_sq a]

private theorem secondAxisRotation (b : ℝ) : rotateAboutSecondAxis b ∈ SO₃ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, rotateAboutSecondAxis] <;>
      nlinarith [sin_sq_add_cos_sq b]
  rw [Matrix.det_fin_three]
  simp [rotateAboutSecondAxis]
  nlinarith [sin_sq_add_cos_sq b]

-- The argument of x + iy gives the angle of the unit vector (x,y).
private theorem unitCircleAngle {x y : ℝ} (unit : x ^ 2 + y ^ 2 = 1) :
    ∃ a : ℝ, cos a = x ∧ sin a = y := by
  let z : ℂ := ⟨x, y⟩
  have length : ‖z‖ = 1 := by
    have square : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change x * x + y * y = 1
      simpa only [sq] using unit
    nlinarith [norm_nonneg z]
  exact ⟨z.arg, by simpa only [length, one_mul] using z.norm_mul_cos_arg,
    by simpa only [length, one_mul] using z.norm_mul_sin_arg⟩

private theorem orthogonalColumns {A : FrameMatrix} (frame : A ∈ SO₃) :
    A.transpose * A = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp frame).1

private theorem unitColumn {A : FrameMatrix} (frame : A ∈ SO₃) (j : Fin 3) :
    A 0 j ^ 2 + A 1 j ^ 2 + A 2 j ^ 2 = 1 := by
  have diagonal := congrArg (fun M : FrameMatrix => M j j) (orthogonalColumns frame)
  simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using diagonal

-- Project the third axis onto the horizontal plane. Its argument gives
-- the first angle. The height and the projected length give the second.
-- At a pole the projected length is zero, so any first angle works.
private theorem alignThirdAxis {A : FrameMatrix} (frame : A ∈ SO₃) :
    ∃ a b : ℝ, ∀ i, (rotateAboutThirdAxis a * rotateAboutSecondAxis b) i 2 = A i 2 := by
  let projection : ℂ := ⟨A 0 2, A 1 2⟩
  have unit : (A 2 2) ^ 2 + ‖projection‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change A 2 2 ^ 2 + (A 0 2 * A 0 2 + A 1 2 * A 1 2) = 1
    nlinarith [unitColumn frame 2]
  obtain ⟨b, height, radius⟩ := unitCircleAngle unit
  refine ⟨projection.arg, b, ?_⟩
  intro i
  fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, rotateAboutThirdAxis, rotateAboutSecondAxis,
      height, radius]
  · rw [mul_comm]
    exact projection.norm_mul_cos_arg
  rw [mul_comm]
  exact projection.norm_mul_sin_arg

-- A rotation fixing the third axis restricts to a plane rotation.
-- The first two columns have length one and their determinant is one,
-- so the second is the positive quarter turn of the first.
private theorem fixingThirdAxis {A : FrameMatrix} (frame : A ∈ SO₃)
    (fixed : ∀ i, A i 2 = (1 : FrameMatrix) i 2) :
    ∃ c : ℝ, A = rotateAboutThirdAxis c := by
  have lastRow (j : Fin 3) : A 2 j = (1 : FrameMatrix) 2 j := by
    have orthogonal := congrArg (fun M : FrameMatrix => M 2 j) (orthogonalColumns frame)
    simpa [Matrix.mul_apply, Fin.sum_univ_three, fixed] using orthogonal
  have first : A 0 0 ^ 2 + A 1 0 ^ 2 = 1 := by
    simpa [lastRow] using unitColumn frame 0
  have second : A 0 1 ^ 2 + A 1 1 ^ 2 = 1 := by
    simpa [lastRow] using unitColumn frame 1
  have orientation : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have determinant := (Matrix.mem_specialOrthogonalGroup_iff.mp frame).2
    rw [Matrix.det_fin_three] at determinant
    simpa [fixed, lastRow] using determinant
  have equal : A 1 1 = A 0 0 := by nlinarith [sq_nonneg (A 0 1 + A 1 0)]
  have opposite : A 0 1 = -A 1 0 := by nlinarith [sq_nonneg (A 0 0 - A 1 1)]
  obtain ⟨c, horizontal, vertical⟩ := unitCircleAngle first
  refine ⟨c, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotateAboutThirdAxis, horizontal, vertical, equal, opposite, fixed, lastRow]

def eulerFrame (angles : Fin 3 → ℝ) : FrameMatrix :=
  rotateAboutThirdAxis (angles 0) * rotateAboutSecondAxis (angles 1) *
    rotateAboutThirdAxis (angles 2)

private theorem frameHasEulerAngles {A : FrameMatrix} (frame : A ∈ SO₃) :
    ∃ angles, eulerFrame angles = A := by
  obtain ⟨a, b, aligned⟩ := alignThirdAxis frame
  let B := rotateAboutThirdAxis a * rotateAboutSecondAxis b
  have rotation : B ∈ SO₃ := (SO₃).mul_mem (thirdAxisRotation a) (secondAxisRotation b)
  have inverse : B.transpose ∈ SO₃ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
      Matrix.transpose_transpose, Matrix.det_transpose]
    exact ⟨orthogonalColumns rotation, (Matrix.mem_specialOrthogonalGroup_iff.mp rotation).2⟩
  have fixed (i : Fin 3) : (B.transpose * A) i 2 = (1 : FrameMatrix) i 2 := by
    calc
      _ = (B.transpose * B) i 2 := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun j _ => congrArg (B.transpose i j * ·) (aligned j).symm
      _ = _ := by rw [orthogonalColumns rotation]
  obtain ⟨c, last⟩ := fixingThirdAxis ((SO₃).mul_mem inverse frame) fixed
  refine ⟨![a, b, c], ?_⟩
  change B * rotateAboutThirdAxis c = A
  have cancel := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp rotation).1
  rw [← last, ← mul_assoc, cancel, one_mul]

-- On an open box of angle triples the three entries in the last row
-- and column shown here determine the three angles successively.
private theorem eulerEntries (angles : Fin 3 → ℝ) :
    eulerFrame angles 2 2 = cos (angles 1) ∧
    eulerFrame angles 0 2 = cos (angles 0) * sin (angles 1) ∧
    eulerFrame angles 2 0 = -sin (angles 1) * cos (angles 2) := by
  simp [eulerFrame, rotateAboutThirdAxis, rotateAboutSecondAxis, Matrix.mul_apply,
    Fin.sum_univ_three]

-- The Euler angles describe every position. Their independence does
-- not imply global uniqueness, in particular when the axes coincide.
theorem p087_l18 :
    Set.range eulerFrame = (SO₃ : Set FrameMatrix) ∧
    Set.InjOn eulerFrame {angles | ∀ i, angles i ∈ Set.Ioo 0 π} := by
  constructor
  · ext A
    constructor
    · rintro ⟨angles, rfl⟩
      exact (SO₃).mul_mem ((SO₃).mul_mem (thirdAxisRotation _) (secondAxisRotation _))
        (thirdAxisRotation _)
    exact frameHasEulerAngles
  intro x insideX y insideY same
  have equalAngle (i : Fin 3) : cos (x i) = cos (y i) → x i = y i :=
    injOn_cos (Set.Ioo_subset_Icc_self (insideX i)) (Set.Ioo_subset_Icc_self (insideY i))
  obtain ⟨heightX, sideX, baseX⟩ := eulerEntries x
  obtain ⟨heightY, sideY, baseY⟩ := eulerEntries y
  rw [same, heightY] at heightX
  have middle := equalAngle 1 heightX.symm
  have positive : 0 < sin (y 1) := Real.sin_pos_of_mem_Ioo (insideY 1)
  rw [same, sideY, middle] at sideX
  rw [same, baseY, middle] at baseX
  funext i
  fin_cases i
  · exact equalAngle 0 (mul_right_cancel₀ positive.ne' sideX.symm)
  · exact middle
  exact equalAngle 2 (mul_left_cancel₀ (neg_ne_zero.mpr positive.ne') baseX.symm)

abbrev PositionByEulerAngles := p087_l18

end
end Zorich.MathematicalAnalysis2.Chapter10
