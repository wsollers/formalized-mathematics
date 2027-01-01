import Zorich.MathematicalAnalysis2.Chapter11.ContinuousGraphCover

namespace Zorich.MathematicalAnalysis2.Chapter11
open Set Filter Topology
noncomputable section
open scoped Classical

variable {n : ℕ}

-- A general subset need not be a union of intervals. Apply the
-- subdivision of Example 2 repeatedly, keeping cells on which a
-- single height works and subdividing the others further.
namespace GraphSubdivision

structure Layer (n : ℕ) where
  Index : Type
  [finite : Fintype Index]
  cell : Index → CoordinateInterval n

attribute [instance] Layer.finite

variable (good : CoordinateInterval n → Prop)

def Layer.total (L : Layer n) : ℝ := ∑ i, (L.cell i).volume

def Layer.kept (L : Layer n) : ℝ :=
  ∑ i : {i // good (L.cell i)}, (L.cell i.val).volume

def grid (m : ℕ) (K : CoordinateInterval n) : IntervalPartition K :=
  (arbitrarilyFinePartitions K (d := 1 / ((m : ℝ) + 1)) (by positivity)).choose.partition

theorem gridSmall (m : ℕ) (K : CoordinateInterval n) (j : (grid m K).Index) :
    ((grid m K).cell j).diameter < 1 / ((m : ℝ) + 1) := by
  have fine : (grid m K).mesh < 1 / ((m : ℝ) + 1) :=
    (arbitrarilyFinePartitions K (d := 1 / ((m : ℝ) + 1)) (by positivity)).choose_spec
  unfold IntervalPartition.mesh definition_11_1_4 at fine
  rw [Finset.sup'_lt_iff] at fine
  exact fine j (Finset.mem_univ j)

def Layer.split (L : Layer n) (m : ℕ) : Layer n where
  Index := Σ i : {i // ¬ good (L.cell i)}, (grid m (L.cell i.val)).Index
  cell p := (grid m (L.cell p.1.val)).cell p.2

theorem balance (L : Layer n) (m : ℕ) :
    L.kept good + (L.split good m).total = L.total := by
  have divide (i : L.Index) :
      (∑ j, ((grid m (L.cell i)).cell j).volume) = (L.cell i).volume := by
    let P := grid m (L.cell i)
    exact (lemma_11_1_1_b _ P.cell P.unionCells P.disjointInteriors).symm
  unfold Layer.kept Layer.total Layer.split
  dsimp only
  rw [Fintype.sum_sigma]
  simp_rw [divide]
  exact Fintype.sum_subtype_add_sum_subtype (fun i => good (L.cell i)) (fun i => (L.cell i).volume)

def stages (I : CoordinateInterval n) : ℕ → Layer n
  | 0 => { Index := Unit, cell := fun _ => I }
  | m+1 => (stages I m).split good m

variable (I : CoordinateInterval n)

-- The kept volumes telescope. At each stage their running sum
-- plus the volume awaiting subdivision is the original volume.
theorem sumKept :
    Summable (fun m => (stages good I m).kept good) ∧
    (∑' m, (stages good I m).kept good) ≤ I.volume := by
  let v := fun m => (stages good I m).kept good
  have nonnegative : 0 ≤ v := fun _ => Finset.sum_nonneg fun _ _ =>
    CoordinateInterval.volume_nonneg _
  have conserve (m) :
      ∑ k ∈ Finset.range m, v k + (stages good I m).total = I.volume := by
    induction m with
    | zero => simp [stages, Layer.total]
    | succ m previous =>
      rw [Finset.sum_range_succ, add_assoc]
      change _ + ((stages good I m).kept good + ((stages good I m).split good m).total) = _
      rw [balance, previous]
  have bound (s : Finset ℕ) : ∑ k ∈ s, v k ≤ I.volume := by
    let m := s.sup id + 1
    have inside : s ⊆ Finset.range m :=
      fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have remainder : 0 ≤ (stages good I m).total :=
      Finset.sum_nonneg fun _ _ => CoordinateInterval.volume_nonneg _
    exact (Finset.sum_le_sum_of_subset_of_nonneg inside (fun k _ _ => nonnegative k)).trans
      ((le_add_of_nonneg_right remainder).trans_eq (conserve m))
  exact ⟨summable_of_sum_le nonnegative bound, Real.tsum_le_of_sum_le nonnegative bound⟩

-- Every point for which small cells qualify eventually lies in a
-- kept cell. Otherwise it remains in the next, finer subdivision.
theorem eventuallyKept {x : Fin n → ℝ} (inside : x ∈ I.points)
    {δ : ℝ} (positive : 0 < δ)
    (qualify : ∀ K : CoordinateInterval n, x ∈ K.points → K.diameter < δ → good K) :
    ∃ m, ∃ i : (stages good I m).Index,
      good ((stages good I m).cell i) ∧ x ∈ ((stages good I m).cell i).points := by
  by_contra never
  have refineAt (m) (i : (stages good I m).Index)
      (hx : x ∈ ((stages good I m).cell i).points) :
      ∃ j : (stages good I (m+1)).Index, x ∈ ((stages good I (m+1)).cell j).points ∧
        ((stages good I (m+1)).cell j).diameter < 1 / ((m : ℝ) + 1) := by
    let K := (stages good I m).cell i
    have missed : ¬ good K := fun yes => never ⟨m, i, yes, hx⟩
    obtain ⟨k, member⟩ := mem_iUnion.mp ((Set.ext_iff.mp (grid m K).unionCells x).mp hx)
    exact ⟨⟨⟨i, missed⟩, k⟩, member, gridSmall m K k⟩
  have active (m) : ∃ i : (stages good I m).Index, x ∈ ((stages good I m).cell i).points := by
    induction m with
    | zero => exact ⟨(), inside⟩
    | succ m previous =>
      obtain ⟨i, hx⟩ := previous
      obtain ⟨j, member, _⟩ := refineAt m i hx
      exact ⟨j, member⟩
  obtain ⟨m, small⟩ := exists_nat_one_div_lt positive
  obtain ⟨i, hx⟩ := active m
  obtain ⟨j, member, diameter⟩ := refineAt m i hx
  exact never ⟨m+1, j, qualify _ member (diameter.trans small), member⟩

-- The disjoint sum of the finite index sets lists the cells kept
-- at all stages. Their total volume is at most that of the base.
abbrev KeptIndex := Σ m, {i : (stages good I m).Index // good ((stages good I m).cell i)}

def keptCell (p : KeptIndex good I) := (stages good I p.1).cell p.2.val

theorem keptVolume :
    Summable (fun p => (keptCell good I p).volume) ∧
      (∑' p, (keptCell good I p).volume) ≤ I.volume := by
  let v := fun p => (keptCell good I p).volume
  have totals (m) : ∑' i, v ⟨m,i⟩ = (stages good I m).kept good := tsum_fintype _
  obtain ⟨series, bound⟩ := sumKept good I
  have summable : Summable v := by
    apply (summable_sigma_of_nonneg (fun p => (keptCell good I p).volume_nonneg)).mpr
    refine ⟨fun m => (hasSum_fintype _).summable, ?_⟩
    exact (summable_congr totals).mpr series
  exact ⟨summable, summable.tsum_sigma.trans_le ((tsum_congr totals).trans_le bound)⟩

end GraphSubdivision
end
end Zorich.MathematicalAnalysis2.Chapter11
