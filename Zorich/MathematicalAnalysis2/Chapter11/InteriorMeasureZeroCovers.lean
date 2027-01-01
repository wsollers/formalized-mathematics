import Zorich.MathematicalAnalysis2.Chapter11.NondegenerateIntervalMeasure

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set
noncomputable section

variable {n : ℕ}

-- PDF 128:16–20. To dilate an interval about its center by t,
-- add half the increase of each side length at both ends.
def CoordinateInterval.expand (I : CoordinateInterval n) {t : ℝ} (larger : 1 < t) :
    CoordinateInterval n where
  lower i := I.lower i - (t - 1) * (I.upper i - I.lower i) / 2
  upper i := I.upper i + (t - 1) * (I.upper i - I.lower i) / 2
  ordered i := by
    have extra := div_nonneg
      (mul_nonneg (sub_nonneg.mpr larger.le) (sub_nonneg.mpr (I.ordered i))) zero_le_two
    exact (sub_le_self _ extra).trans ((I.ordered i).trans (le_add_of_nonneg_right extra))

theorem CoordinateInterval.expand_volume (I : CoordinateInterval n) {t : ℝ} (larger : 1 < t) :
    (I.expand larger).volume = t ^ n * I.volume := by
  rw [← lemma_11_1_1_a I t (zero_lt_one.trans larger).le]
  apply Finset.prod_congr rfl
  intro i _
  simp only [expand, dilate]
  ring

theorem CoordinateInterval.subset_expand_interior (I : CoordinateInterval n)
    (proper : I.Nondegenerate) {t : ℝ} (larger : 1 < t) :
    I.points ⊆ interior (I.expand larger).points := by
  rw [CoordinateInterval.interiorPoints]
  intro x inside i
  have extra := half_pos (mul_pos (sub_pos.mpr larger) (sub_pos.mpr (proper i)))
  exact ⟨(sub_lt_self _ extra).trans_le (inside i).1,
    (inside i).2.trans_lt (lt_add_of_pos_right _ extra)⟩

-- A flat side remains flat. A one-box cover of a singleton by
-- that singleton does not become an interior cover upon dilation.
theorem p128_l18_obstruction {t : ℝ} (larger : 1 < t) :
    ∃ I : CoordinateInterval 1, I.points.Nonempty ∧ interior (I.expand larger).points = ∅ := by
  let I : CoordinateInterval 1 := ⟨0, 0, fun _ => le_rfl⟩
  refine ⟨I, ⟨0, fun _ => ⟨le_rfl, le_rfl⟩⟩, ?_⟩
  rw [CoordinateInterval.interiorPoints]
  apply eq_empty_of_forall_notMem
  intro x inside
  have impossible := lt_trans (inside 0).1 (inside 0).2
  simp [I, CoordinateInterval.expand] at impossible

abbrev CenterDilationCanLeaveInteriorEmpty := @p128_l18_obstruction

-- Use the printed dilation on every nondegenerate interval.
-- For a flat interval allow an arbitrarily small additional cost.
private theorem interiorBox (I : CoordinateInterval n) {t δ : ℝ}
    (larger : 1 < t) (positive : 0 < δ) :
    ∃ K : CoordinateInterval n, I.points ⊆ interior K.points ∧
      K.volume ≤ t ^ n * I.volume + δ := by
  by_cases proper : I.Nondegenerate
  · exact ⟨I.expand larger, I.subset_expand_interior proper larger,
      (I.expand_volume larger).trans_le (le_add_of_nonneg_right positive.le)⟩
  obtain ⟨K, inside, small⟩ := I.enlarge positive
  have growth : I.volume ≤ t ^ n * I.volume :=
    le_mul_of_one_le_left I.volume_nonneg (one_le_pow₀ larger.le)
  exact ⟨K, inside, small.le.trans (add_le_add_left growth _)⟩

-- PDF 128:13–20. The same t > 1 works for the whole family.
-- Reserve one third of ε for the increases caused by flat boxes.
theorem p128_l13 {E : Set (Fin n → ℝ)} (null : MeasureZero E)
    {t : ℝ} (larger : 1 < t) {ε : ℝ} (positive : 0 < ε) :
    ∃ (κ : Type) (_ : Countable κ) (K : κ → CoordinateInterval n),
      E ⊆ (⋃ i, interior (K i).points) ∧ Summable (fun i => (K i).volume) ∧
      ∑' i, (K i).volume < ε := by
  have scale : 0 < t ^ n := pow_pos (zero_lt_one.trans larger) _
  have third : 0 < ε / 3 := by positivity
  obtain ⟨κ, countable, J, cover, series, small⟩ := null _ (div_pos third scale)
  letI : Countable κ := countable
  obtain ⟨number, distinct⟩ := Countable.exists_injective_nat κ
  let share := fun m : ℕ => ε / 3 / 2 / 2 ^ m
  have allowance : HasSum share (ε / 3) := hasSum_geometric_two' _
  have sharePositive (m) : 0 < share m := by unfold share; positivity
  choose K inside cost using fun i => interiorBox (J i) larger (sharePositive (number i))
  have charges : Summable (fun i => share (number i)) :=
    allowance.summable.comp_injective distinct
  have extra : (∑' i, share (number i)) ≤ ε / 3 :=
    (charges.tsum_le_tsum_of_inj number distinct (fun m _ => (sharePositive m).le)
      (fun _ => le_rfl) allowance.summable).trans_eq allowance.tsum_eq
  have scaled : (∑' i, t ^ n * (J i).volume) ≤ ε / 3 := by
    rw [tsum_mul_left, mul_comm]
    exact (le_div_iff₀ scale).mp small
  have limit := (series.mul_left (t ^ n)).add charges
  have converges := Summable.of_nonneg_of_le (fun i => (K i).volume_nonneg) cost limit
  refine ⟨κ, countable, K, cover.trans (iUnion_mono inside), converges, ?_⟩
  apply lt_of_le_of_lt (converges.tsum_le_tsum cost limit)
  rw [Summable.tsum_add (series.mul_left _) charges]
  exact (add_le_add scaled extra).trans_lt (by linarith)

abbrev InteriorCoverWithStrictVolumeBound := @p128_l13

-- PDF 128:3–9 and footnote 3. Forgetting the interior condition
-- gives an ordinary cover without any change in the volumes.
theorem lemma_11_1_3_a (E : Set (Fin n → ℝ)) :
    MeasureZero E ↔ ∀ ε > (0 : ℝ),
      ∃ (κ : Type) (_ : Countable κ) (K : κ → CoordinateInterval n),
        E ⊆ (⋃ i, interior (K i).points) ∧ Summable (fun i => (K i).volume) ∧
        ∑' i, (K i).volume ≤ ε := by
  constructor
  · intro null ε positive
    obtain ⟨κ, countable, K, cover, converges, small⟩ :=
      p128_l13 null (t := 2) one_lt_two positive
    exact ⟨κ, countable, K, cover, converges, small.le⟩
  · intro covers ε positive
    obtain ⟨κ, countable, K, cover, converges, small⟩ := covers ε positive
    exact ⟨κ, countable, K, cover.trans (iUnion_mono fun _ => interior_subset), converges, small⟩

abbrev MeasureZeroIffInteriorCovers := @lemma_11_1_3_a

-- PDF 128:21–26. Extract finitely many of the open interiors
-- furnished by part (a). Their volume sum can only decrease.
theorem p128_l21 {K : Set (Fin n → ℝ)} (compact : IsCompact K)
    (null : MeasureZero K) {ε : ℝ} (positive : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (J : ι → CoordinateInterval n),
      K ⊆ (⋃ i, interior (J i).points) ∧ ∑ i, (J i).volume < ε := by
  obtain ⟨κ, _, boxes, cover, series, small⟩ :=
    p128_l13 null (t := 2) one_lt_two positive
  obtain ⟨s, finite⟩ := compact.elim_finite_subcover _ (fun _ => isOpen_interior) cover
  refine ⟨s, inferInstance, fun i => boxes i.val, ?_, ?_⟩
  · intro x member
    obtain ⟨i, selected, inside⟩ := mem_iUnion₂.mp (finite member)
    exact mem_iUnion.mpr ⟨⟨i, selected⟩, inside⟩
  · have bound := (series.sum_le_tsum s (fun i _ => (boxes i).volume_nonneg)).trans_lt small
    rw [← Finset.sum_attach s (fun i => (boxes i).volume)] at bound
    exact bound

abbrev CompactNullSetFiniteInteriorCover := @p128_l21

-- PDF 128:10–12. Conversely a finite cover is already countable.
theorem lemma_11_1_3_b {K : Set (Fin n → ℝ)} (compact : IsCompact K) :
    MeasureZero K ↔ ∀ ε > (0 : ℝ),
      ∃ (ι : Type) (_ : Fintype ι) (J : ι → CoordinateInterval n),
        K ⊆ (⋃ i, (J i).points) ∧ ∑ i, (J i).volume < ε := by
  constructor
  · intro null ε positive
    obtain ⟨ι, finite, J, interiors, small⟩ := p128_l21 compact null positive
    exact ⟨ι, finite, J, interiors.trans (iUnion_mono fun _ => interior_subset), small⟩
  · intro covers ε positive
    obtain ⟨ι, finite, J, cover, small⟩ := covers ε positive
    letI : Fintype ι := finite
    refine ⟨ι, inferInstance, J, cover, (hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]
    exact small.le

abbrev CompactMeasureZeroIffFiniteCovers := @lemma_11_1_3_b

end
end Zorich.MathematicalAnalysis2.Chapter11
