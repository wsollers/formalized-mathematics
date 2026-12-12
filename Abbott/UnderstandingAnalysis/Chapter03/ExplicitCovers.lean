import Abbott.UnderstandingAnalysis.Chapter03.CoverArguments
import Abbott.UnderstandingAnalysis.Chapter03.FurtherExamples

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

theorem EscapeObstruction {K : Set ℝ} {u : ℕ → ℝ} {U : ℕ → Set ℝ}
    (hu : ∀ n, u n ∈ K) (he : ∀ i, ∀ᶠ n in atTop, u n ∉ U i) : ¬ FiniteCoverOf K U := by
  rintro ⟨t,ht⟩
  have hall : ∀ᶠ n in atTop, ∀ i ∈ (t : Set ℕ), u n ∉ U i :=
    (eventually_all_finite t.finite_toSet).2 (fun i _ => he i)
  obtain ⟨n,hn⟩ := hall.exists
  obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (ht (hu n))
  exact hn i hi hm

def PunctureCover (x : ℝ) (n : ℕ) : Set ℝ := {y | 1/((n:ℝ)+1) < dist y x}

theorem MissingLimitCover (A : Set ℝ) (x : ℝ) (h : x ∈ closure A) (hn : x ∉ A) :
    OpenCoverOf A (PunctureCover x) ∧ ¬ FiniteCoverOf A (PunctureCover x) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp h
  refine ⟨⟨fun n => isOpen_lt continuous_const (continuous_id.dist continuous_const),?_⟩,
    EscapeObstruction hu ?_⟩
  · intro y hy
    have hd : 0 < dist y x := dist_pos.mpr fun e => hn (e ▸ hy)
    exact mem_iUnion.mpr ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hd)).exists
  · intro i
    filter_upwards [Metric.tendsto_nhds.mp ht (1/((i:ℝ)+1)) (by positivity)] with n hlt
    exact fun hh => hlt.not_ge (le_of_lt hh)

theorem theorem_P113L033 : OpenCoverOf PositiveIntegers (fun n : ℕ => Iio (n:ℝ)) ∧
    ¬ FiniteCoverOf PositiveIntegers (fun n : ℕ => Iio (n:ℝ)) := by
  refine ⟨⟨fun _ => isOpen_Iio,fun x _ => mem_iUnion.mpr (exists_nat_gt x)⟩,
    EscapeObstruction (u := fun n => (n:ℝ)+1) (fun n => mem_range_self n) ?_⟩
  exact fun i => (NaturalEscape.eventually (eventually_ge_atTop (i:ℝ))).mono fun _ h => h.not_gt
abbrev IntegerInitialRayCover := @theorem_P113L033

theorem theorem_P113L034 : (∃ x : ℝ, Irrational x ∧ OpenCoverOf (RationalPoints ∩ Icc 0 1) (PunctureCover x) ∧
      ¬ FiniteCoverOf (RationalPoints ∩ Icc 0 1) (PunctureCover x)) ∧
    (∃ x : ℝ, Tendsto SquaresPartial atTop (𝓝 x) ∧ OpenCoverOf (range SquaresPartial) (PunctureCover x) ∧
      ¬ FiniteCoverOf (range SquaresPartial) (PunctureCover x)) := by
  obtain ⟨x,hx,hi⟩ := dense_irrational.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
  obtain ⟨y,hy,hn⟩ := SquareLimit
  refine ⟨⟨x,hi,MissingLimitCover _ _ ?_ (fun h => hi h.1)⟩,
    ⟨y,hy,MissingLimitCover _ _ (mem_closure_iff_seq_limit.mpr
      ⟨SquaresPartial,fun _ => mem_range_self _,hy⟩) hn⟩⟩
  apply closure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self)
  exact isOpen_Ioo.closure_inter ⟨Rat.denseRange_cast x,hx⟩
abbrev MissingPointOpenCovers := @theorem_P113L034

theorem theorem_P113L032 {ι : Type} (K : Set ℝ) (hc : IsClosed K) (hb : Bornology.IsBounded K)
    (U : ι → Set ℝ) (ho : OpenCoverOf K U) : FiniteCoverOf K U := by
  classical
  obtain ⟨M,hM,h⟩ := (definition_3_3_3 K).mp hb
  let V : Option ι → Set ℝ := fun o => Option.elim o Kᶜ U
  have hh : OpenCoverOf (Icc (-M) M) V := by
    constructor
    · rintro (_|i)
      · exact hc.isOpen_compl
      · exact ho.1 i
    · intro x _
      by_cases hx : x ∈ K
      · obtain ⟨i,hi⟩ := mem_iUnion.mp (ho.2 hx)
        exact mem_iUnion.mpr ⟨some i,hi⟩
      · exact mem_iUnion.mpr ⟨none,hx⟩
  obtain ⟨t,ht⟩ := (exercise_3_3_10_b (-M) M (by linarith) hh).2
  refine ⟨t.filterMap id (by simp; grind),?_⟩
  intro x hx
  obtain ⟨h1,h2⟩ := abs_lt.mp (h x hx)
  obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (ht ⟨h1.le,h2.le⟩)
  cases i with
  | none => exact (hm hx).elim
  | some i => exact mem_iUnion₂.mpr ⟨i,by rw [Finset.mem_filterMap]; exact ⟨some i,hi,rfl⟩,hm⟩
abbrev IntervalCoverReduction := @theorem_P113L032

end Abbott.UnderstandingAnalysis.Chapter03
