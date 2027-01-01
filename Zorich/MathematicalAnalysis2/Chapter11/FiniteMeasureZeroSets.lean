import Zorich.MathematicalAnalysis2.Chapter11.MeasureZeroCovers

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set

variable {n : ℕ} [NeZero n]

-- PDF 127:9, 14–16. As in §6.1.3(d), cover one point by one
-- interval of arbitrarily small volume. Take the first side of
-- length ε/2 and every other side of length one.
theorem singletonMeasureZero (x : Fin n → ℝ) : MeasureZero ({x} : Set (Fin n → ℝ)) := by
  intro ε positive
  let side := fun i : Fin n => if i = 0 then ε/2 else 1
  have lengths (i) : 0 ≤ side i := by unfold side; split <;> positivity
  let I : CoordinateInterval n :=
    ⟨x, fun i => x i + side i, fun i => le_add_of_nonneg_right (lengths i)⟩
  have inside : x ∈ I.points := fun i => ⟨le_rfl, I.ordered i⟩
  have volume : I.volume = ε/2 := by
    change (∏ i, (x i + side i - x i)) = ε/2
    simp [side]
  refine ⟨Unit, inferInstance, fun _ => I, ?_, (hasSum_fintype _).summable, ?_⟩
  · exact singleton_subset_iff.mpr (mem_iUnion.mpr ⟨(), inside⟩)
  · simpa [tsum_fintype, volume] using (half_lt_self positive).le

-- The union argument works for a countable set of points as well.
theorem countableMeasureZero {E : Set (Fin n → ℝ)} (countable : E.Countable) :
    MeasureZero E := by
  letI : Countable E := countable
  have union : (⋃ x : E, ({x.val} : Set (Fin n → ℝ))) = E := by
    ext y
    simp
  exact union ▸ lemma_11_1_2_b (fun x : E => {x.val}) (fun x => singletonMeasureZero x.val)

theorem lemma_11_1_2_a (x : Fin n → ℝ) {E : Set (Fin n → ℝ)} (finite : E.Finite) :
    MeasureZero ({x} : Set (Fin n → ℝ)) ∧ MeasureZero E :=
  ⟨singletonMeasureZero x, countableMeasureZero finite.countable⟩

abbrev PointsAndFiniteSetsHaveMeasureZero := @lemma_11_1_2_a

end Zorich.MathematicalAnalysis2.Chapter11
