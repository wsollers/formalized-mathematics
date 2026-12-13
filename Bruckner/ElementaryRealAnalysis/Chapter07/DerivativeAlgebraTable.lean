import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeAlgebra
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! §7.3.1, Figure 7.3 and Exercise 2. A derivative entry asserts existence,
not just a value of the totalized `deriv` function. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

def figure_7_3 (f g : ℝ → ℝ) : Prop :=
  ((f 1 = 3 ∧ HasDerivAt f 3 1) ∧
   (f 2 = 4 ∧ HasDerivAt f 4 2) ∧
   (f 3 = 6 ∧ HasDerivAt f 1 3) ∧
   (f 4 = -1 ∧ HasDerivAt f 0 4) ∧
   (f 5 = 2 ∧ HasDerivAt f 5 5)) ∧
  ((g 1 = 2 ∧ HasDerivAt g 2 1) ∧
   (g 2 = 4 ∧ HasDerivAt g 0 2) ∧
   (g 3 = 1 ∧ HasDerivAt g 0 3) ∧
   (g 4 = 1 ∧ HasDerivAt g 1 4) ∧
   (g 5 = 3 ∧ HasDerivAt g 3 5))

abbrev FiveRowsOfFunctionAndDerivativeData := figure_7_3

theorem exercise_7_3_2 {f g : ℝ → ℝ} (h : figure_7_3 f g) :
    HasDerivAt (f + g) 5 1 ∧ HasDerivAt (f * g) 12 1 ∧
    HasDerivAt (f / g) 0 1 ∧ HasDerivAt (f / g) 1 3 := by
  obtain ⟨⟨⟨hf, df⟩, _, ⟨hf₃, df₃⟩, _⟩, ⟨⟨hg, dg⟩, _, ⟨hg₃, dg₃⟩, _⟩⟩ := h
  have hs := hasDerivWithinAt_univ.mp (theorem_7_7_ii df.hasDerivWithinAt dg.hasDerivWithinAt)
  have hp := hasDerivWithinAt_univ.mp (theorem_7_7_iii df.hasDerivWithinAt dg.hasDerivWithinAt)
  have hq := hasDerivWithinAt_univ.mp
    (theorem_7_7_iv df.hasDerivWithinAt dg.hasDerivWithinAt (by norm_num [hg]))
  have hr := hasDerivWithinAt_univ.mp
    (theorem_7_7_iv df₃.hasDerivWithinAt dg₃.hasDerivWithinAt (by norm_num [hg₃]))
  norm_num [hf, hg, hf₃, hg₃] at hs hp hq hr
  exact ⟨hs, hp, hq, hr⟩

abbrev ArithmeticDerivativesFromFiveRows := @exercise_7_3_2

-- Fit an independent quadratic around each integer; the tabulated first
-- derivatives leave its quadratic coefficient completely free.
private noncomputable def localQuad (u a b c y : ℝ) :=
  a + (b * (y - u) + c * ((y - u) * (y - u)))

private theorem localQuadDeriv (u a b c y : ℝ) :
    HasDerivAt (localQuad u a b c) (b + 2 * c * (y - u)) y := by
  have hd := (hasDerivAt_id' y).sub_const u
  rw [show b + 2 * c * (y - u) = b * 1 + c * (1 * (y - u) + (y - u) * 1) by ring]
  exact ((hd.const_mul b).add ((hd.mul hd).const_mul c)).const_add a

private noncomputable def fitRows (J : ℤ → ℝ × ℝ) (c y : ℝ) : ℝ :=
  let i := ⌊y + 1 / 2⌋
  localQuad i (J i).1 (J i).2 c y

private theorem fitNearRow (J : ℤ → ℝ × ℝ) (c : ℝ) (i : ℤ) :
    fitRows J c =ᶠ[𝓝 (i : ℝ)] localQuad i (J i).1 (J i).2 c := by
  have h : Ioo ((i : ℝ) - 1 / 2) (i + 1 / 2 : ℝ) ∈ 𝓝 (i : ℝ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [h] with y hy
  obtain ⟨hl, hr⟩ := hy
  have hi : ⌊y + 1 / 2⌋ = i := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  simp only [fitRows, hi]

private theorem fitRowData (J : ℤ → ℝ × ℝ) (c : ℝ) (i : ℤ) :
    fitRows J c i = (J i).1 ∧ HasDerivAt (fitRows J c) (J i).2 i := by
  have he := fitNearRow J c i
  refine ⟨he.eq_of_nhds.trans (by simp [localQuad]), ?_⟩
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  simpa using localQuadDeriv i (J i).1 (J i).2 c i

private theorem fitRowCurvature (J : ℤ → ℝ × ℝ) (c : ℝ) (i : ℤ) :
    HasDerivAt (deriv (fitRows J c)) (2 * c) i := by
  have hd : HasDerivAt (fun y : ℝ => (J i).2 + 2 * c * (y - i)) (2 * c) i := by
    simpa only [mul_one] using
      ((((hasDerivAt_id' (i : ℝ)).sub_const (i : ℝ)).const_mul (2 * c)).const_add (J i).2)
  refine hd.congr_of_eventuallyEq ((fitNearRow J c i).deriv.trans ?_)
  exact Eventually.of_forall fun y => (localQuadDeriv i (J i).1 (J i).2 c y).deriv

theorem exercise_7_3_2_second :
    ∃ g : ℝ → ℝ, ∀ d : ℝ, ∃ f : ℝ → ℝ, figure_7_3 f g ∧ HasDerivAt (deriv f) d 3 := by
  let F : ℤ → ℝ × ℝ := fun i =>
    if i = 1 then (3, 3) else if i = 2 then (4, 4) else if i = 3 then (6, 1)
    else if i = 4 then (-1, 0) else (2, 5)
  let G : ℤ → ℝ × ℝ := fun i =>
    if i = 1 then (2, 2) else if i = 2 then (4, 0) else if i = 3 then (1, 0)
    else if i = 4 then (1, 1) else (3, 3)
  refine ⟨fitRows G 0, fun d => ⟨fitRows F (d / 2), ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩⟩
  · simpa [F] using fitRowData F (d / 2) 1
  · simpa [F] using fitRowData F (d / 2) 2
  · simpa [F] using fitRowData F (d / 2) 3
  · simpa [F] using fitRowData F (d / 2) 4
  · simpa [F] using fitRowData F (d / 2) 5
  · simpa [G] using fitRowData G 0 1
  · simpa [G] using fitRowData G 0 2
  · simpa [G] using fitRowData G 0 3
  · simpa [G] using fitRowData G 0 4
  · simpa [G] using fitRowData G 0 5
  · simpa [show 2 * (d / 2) = d by ring] using fitRowCurvature F (d / 2) 3

abbrev EverySecondDerivativeAtThreeFitsTheTable := exercise_7_3_2_second

end Bruckner.ElementaryRealAnalysis.Chapter07
