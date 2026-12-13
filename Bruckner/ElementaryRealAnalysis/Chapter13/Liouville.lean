import Bruckner.ElementaryRealAnalysis.Chapter04.Points
import Bruckner.ElementaryRealAnalysis.Chapter06.NullCovers
import Bruckner.ElementaryRealAnalysis.Chapter13.Category
import Mathlib.NumberTheory.Transcendental.Liouville.Measure

/-! Problem 13.15.10 (PDF 948, printed p. 926). The exponents start at
one. The intervals are unpunctured; rationals are removed from the final intersection. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set MeasureTheory

abbrev p948_l12 : Set ℝ := {z : ℝ | Liouville z}

abbrev LiouvilleNumbers := p948_l12

theorem p948_l12_iff (z : ℝ) :
    z ∈ LiouvilleNumbers ↔ Irrational z ∧
      ∀ n : ℕ, ∃ q : ℤ, 1 < q ∧ ∃ p : ℤ, |z - (p : ℝ) / q| < 1 / (q : ℝ) ^ (n + 1) := by
  change Liouville z ↔ _
  constructor
  · intro hz
    refine ⟨hz.irrational, fun n => ?_⟩
    obtain ⟨p, q, hq, _, h⟩ := hz (n + 1)
    exact ⟨q, hq, p, h⟩
  · rintro ⟨hirr, h⟩ n
    obtain ⟨q, hq, p, hp⟩ := h n
    have hq' : (1 : ℝ) < q := by exact_mod_cast hq
    refine ⟨p, q, hq, hirr.ne_rational p q, hp.trans_le ?_⟩
    exact one_div_le_one_div_of_le (pow_pos (zero_lt_one.trans hq') n)
      (pow_le_pow_right₀ hq'.le (Nat.le_succ n))

abbrev LiouvilleIffIrrationalAndApproximable := p948_l12_iff

def p948_l35 (n : ℕ) : Set ℝ :=
  ⋃ (q : ℤ) (_ : 1 < q) (p : ℤ),
    Ioo ((p : ℝ) / q - 1 / (q : ℝ) ^ n) ((p : ℝ) / q + 1 / (q : ℝ) ^ n)

abbrev LiouvilleApproximationSet := p948_l35

theorem exercise_13_15_10_a :
    (∀ n : ℕ, IsOpen (LiouvilleApproximationSet n)) ∧
      LiouvilleNumbers = Chapter04.RationalPointsᶜ ∩
        ⋂ n : ℕ, LiouvilleApproximationSet (n + 1) := by
  constructor
  · intro n
    unfold LiouvilleApproximationSet p948_l35
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo
  · ext z
    rw [p948_l12_iff, mem_inter_iff]
    refine and_congr Iff.rfl ?_
    simp only [mem_iInter, LiouvilleApproximationSet, p948_l35, mem_iUnion, exists_prop,
      ← Real.ball_eq_Ioo, Metric.mem_ball, Real.dist_eq]

abbrev LiouvilleNumbersAsIrrationalsInOpenUnions := exercise_13_15_10_a

theorem exercise_13_15_10_b :
    Dense LiouvilleNumbers ∧ IsGδ LiouvilleNumbers ∧ LiouvilleNumbers ∈ residual ℝ :=
  ⟨dense_liouville, IsGδ.setOf_liouville, exercise_13_13_15 dense_liouville IsGδ.setOf_liouville⟩

abbrev LiouvilleNumbersAreDenseGDeltaAndResidual := exercise_13_15_10_b

theorem exercise_13_15_10_c :
    Chapter06.IsNullSet LiouvilleNumbers ∧ volume LiouvilleNumbers = 0 :=
  ⟨(Chapter06.p408_l15 LiouvilleNumbers).mpr volume_setOf_liouville, volume_setOf_liouville⟩

abbrev LiouvilleNumbersHaveMeasureZero := exercise_13_15_10_c

end Bruckner.ElementaryRealAnalysis.Chapter13
