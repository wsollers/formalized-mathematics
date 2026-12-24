import Tao.Analysis2.Chapter01.Balls
import Mathlib.Topology.MetricSpace.Bounded

/-! §1.5. Bounds by balls and by symmetric intervals (PDF 33 and 36). -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Set

variable {X : Type*}

def definition_1_5_3 (d : X → X → ℝ) (Y : Set X) :=
  ∀ x : X, ∃ r : ℝ, 0 < r ∧ Y ⊆ OpenBall d x r

abbrev BoundedIn := @definition_1_5_3

theorem boundedBridge [MetricSpace X] (Y : Set X) : BoundedIn dist Y ↔ Bornology.IsBounded Y := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty X with hX | hX
    · rw [Set.eq_empty_of_isEmpty Y]
      exact Bornology.isBounded_empty
    obtain ⟨x⟩ := hX
    obtain ⟨r, _, hr⟩ := h x
    exact (Metric.isBounded_iff_subset_ball x).mpr ⟨r, hr⟩
  · exact fun h x => h.subset_ball_lt 0 x

/-- A single bounded closed interval symmetric about zero contains the set. -/
abbrev HasSymmetricBound (Y : Set ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ Y ⊆ Icc (-M) M

theorem remark_1_5_4 (Y : Set ℝ) :
    BoundedIn RealDistance Y ↔ HasSymmetricBound Y := by
  constructor
  · intro bounded
    obtain ⟨radius, positive, contains⟩ := bounded 0
    refine ⟨radius, positive, fun y member => abs_le.mp ?_⟩
    have nearZero : |y - 0| < radius := contains member
    rw [sub_zero] at nearZero
    exact nearZero.le
  · rintro ⟨M, positive, contains⟩ center
    refine ⟨M + |center| + 1, by positivity, fun y member => ?_⟩
    have estimate : |y| ≤ M := abs_le.mpr (contains member)
    change |y - center| < M + |center| + 1
    calc
      |y - center| ≤ |y| + |center| := abs_sub y center
      _ ≤ M + |center| := by gcongr
      _ < M + |center| + 1 := lt_add_one _

abbrev RealBoundedAgreement := remark_1_5_4
abbrev exercise_1_5_1 := remark_1_5_4
abbrev VerifyRealBoundedAgreement := exercise_1_5_1

end
end Tao.Analysis2.Chapter01
