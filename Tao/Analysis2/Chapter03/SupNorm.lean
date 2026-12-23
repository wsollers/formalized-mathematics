import Tao.Analysis2.Chapter03.FunctionSeries

/-! Definition 3.5.5 and Example 3.5.6 (PDF 66). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set
open scoped Classical

variable {X : Type*} {f : X → ℝ}

def definition_3_5_5 (f : X → ℝ) : ℝ := if Nonempty X then sSup (range fun x => |f x|) else 0
abbrev SupNorm := @definition_3_5_5

def boundedZero (X : Type*) : ↥(BoundedFunctions X RealDistance) :=
  ⟨fun _ => 0,boundedByConstant (M := 0) le_rfl fun _ => by simp⟩

theorem p066_l07 (hf : BoundedRangeIn RealDistance f) :
    SupNorm f = UniformDistance RealDistance (⟨f,hf⟩ : ↥(BoundedFunctions X RealDistance))
      (boundedZero X) := by
  simp only [SupNorm,definition_3_5_5,UniformDistance,definition_3_4_2,distances,
    boundedZero,RealDistance,p016_l14,sub_zero]

abbrev NormIsDistanceFromZero := @p066_l07

theorem p066_l11 (hf : BoundedRangeIn RealDistance f) : 0 ≤ SupNorm f := by
  rw [p066_l07 hf]
  exact uniformDistanceNonneg example_1_1_4 _ _

abbrev SupNormNonnegative := @p066_l11

theorem absLeSupNorm (hf : BoundedRangeIn RealDistance f) (x : X) : |f x| ≤ SupNorm f := by
  rw [p066_l07 hf]
  have h := valueDistanceLe example_1_1_4 (⟨f,hf⟩ : ↥(BoundedFunctions X RealDistance))
    (boundedZero X) x
  change |f x - 0| ≤ _ at h
  rwa [sub_zero] at h

theorem supNormLe {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, |f x| ≤ M) : SupNorm f ≤ M := by
  rw [p066_l07 (boundedByConstant hM h)]
  apply uniformDistanceLe hM
  intro x
  change |f x - 0| ≤ M
  rw [sub_zero]
  exact h x

theorem example_3_5_6 :
    BoundedRangeIn RealDistance (fun x : ↥(Ioo (-2 : ℝ) 1) => 2 * (x : ℝ)) ∧
    SupNorm (fun x : ↥(Ioo (-2 : ℝ) 1) => 2 * (x : ℝ)) = 4 := by
  let f (x : ↥(Ioo (-2 : ℝ) 1)) := 2 * (x : ℝ)
  have h (x : ↥(Ioo (-2 : ℝ) 1)) : |f x| ≤ 4 := by
    unfold f
    exact abs_le.mpr ⟨by linarith [x.property.1],by linarith [x.property.2]⟩
  have hf := boundedByConstant (by norm_num : (0 : ℝ) ≤ 4) h
  refine ⟨hf,le_antisymm (supNormLe (by norm_num) h) ?_⟩
  change 4 ≤ SupNorm f
  by_contra! hn
  have hp := p066_l11 hf
  let t : ↥(Ioo (-2 : ℝ) 1) := ⟨-1 - SupNorm f/4,by constructor <;> linarith⟩
  have ht := (abs_le.mp (absLeSupNorm hf t)).1
  change -SupNorm f ≤ 2 * (-1 - SupNorm f/4) at ht
  linarith

abbrev SupNormOnOpenInterval := example_3_5_6

end

end Tao.Analysis2.Chapter03
