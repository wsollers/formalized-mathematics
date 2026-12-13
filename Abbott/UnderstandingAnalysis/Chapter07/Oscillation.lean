import Abbott.UnderstandingAnalysis.Chapter07.Limits
import Abbott.UnderstandingAnalysis.Chapter03.Compact

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Metric
open Bruckner.ElementaryRealAnalysis.Chapter06
variable {K : Set ℝ} {α β : ℝ}
def quiet (f : ℝ → ℝ) (K : Set ℝ) (α x : ℝ) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ K ∩ U, ∀ z ∈ K ∩ U, |f y-f z| < α
def loud (f : ℝ → ℝ) (K : Set ℝ) (α : ℝ) := {x ∈ K | ¬ quiet f K α x}

theorem definition_7_6_3 : quiet f K α x ↔ ∃ δ > 0, ∀ y ∈ K ∩ ball x δ, ∀ z ∈ K ∩ ball x δ, |f y-f z| < α := by
  constructor
  · rintro ⟨U,o,h,k⟩
    obtain ⟨δ,d,w⟩ := Metric.isOpen_iff.mp o _ h
    exact ⟨δ,d,fun y hy z hz => k y ⟨hy.1,w hy.2⟩ z ⟨hz.1,w hz.2⟩⟩
  rintro ⟨δ,d,w⟩; exact ⟨_,isOpen_ball,mem_ball_self d,w⟩
abbrev RelativeAlphaContinuity := @definition_7_6_3

theorem exercise_7_6_6 (h : α < β) : loud f K β ⊆ loud f K α := by
  rintro z ⟨hz,v⟩
  refine ⟨hz,fun ⟨U,o,p,r⟩ => v ⟨U,o,p,fun y hy w hw => (r y hy w hw).trans h⟩⟩
abbrev NestedLevels := @exercise_7_6_6

theorem exercise_7_6_7_a (h : 0 < α) : loud f K α ⊆ Chapter06.badSet f K := by
  rintro z ⟨hz,v⟩
  refine ⟨hz,fun k => v (definition_7_6_3.mpr ?_)⟩
  obtain ⟨δ,d,w⟩ := Metric.continuousWithinAt_iff.mp k (α/2) (half_pos h)
  refine ⟨δ,d,fun y hy t ht => ?_⟩
  rw [← Real.dist_eq]
  exact (dist_triangle_right _ _ (f z)).trans_lt
    ((add_lt_add (w hy.1 hy.2) (w ht.1 ht.2)).trans_eq (add_halves _))
abbrev LoudDiscontinuity := @exercise_7_6_7_a

theorem exercise_7_6_7_b (f : ℝ → ℝ) (K : Set ℝ) :
    Chapter06.badSet f K = ⋃ n : ℕ, loud f K (1/(n+1:ℝ)) := by
  refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun n => exercise_7_6_7_a (by positivity))
  by_contra e
  apply hz.2
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  obtain ⟨i,hi⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)).exists
  have q : quiet f K (1/(i+1:ℝ)) z := by
    by_contra k; exact e (mem_iUnion.mpr ⟨i,hz.1,k⟩)
  obtain ⟨δ,d,w⟩ := definition_7_6_3.mp q
  exact ⟨δ,d,fun y hy t => by rw [Real.dist_eq]; exact (w y ⟨hy,t⟩ z ⟨hz.1,mem_ball_self d⟩).trans hi⟩
abbrev LevelUnion := @exercise_7_6_7_b

theorem exercise_7_6_8 (h : IsClosed K) : IsClosed (loud f K α) := by
  have u : IsOpen {x | quiet f K α x} := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro z ⟨U,o,p,r⟩
    exact ⟨U,fun y hy => ⟨U,o,hy,r⟩,o,p⟩
  exact h.inter u.isClosed_compl
abbrev ClosedLevels := @exercise_7_6_8

theorem theorem_7_6_4 (K : Set ℝ) : (IsSeqCompact K ↔ IsClosed K ∧ Bornology.IsBounded K) ∧
    (IsCompact K ↔ ∀ {ι : Type} (U : ι → Set ℝ), Chapter03.OpenCoverOf K U → Chapter03.FiniteCoverOf K U) :=
  Chapter03.theorem_3_3_8 K
abbrev CompactEquivalences := @theorem_7_6_4

theorem exercise_7_6_9 (h : volume (Chapter06.badSet f (Icc a b)) = 0) (p : 0 < α) :
    HasSmallFiniteCovers (loud f (Icc a b) α) :=
  smallFiniteCovers_of_compact (isCompact_Icc.of_isClosed_subset (exercise_7_6_8 isClosed_Icc)
    (fun _ hz => hz.1)) ((definition_6_30_iff _).mpr (measure_mono_null (exercise_7_6_7_a p) h))
abbrev SmallLevelCover := @exercise_7_6_9

theorem exercise_7_6_10 (k : IsCompact K) (s : K ⊆ Icc a b) (h : Disjoint K (loud f (Icc a b) α)) :
    ∃ δ > 0, ∀ y ∈ K, ∀ z ∈ K, dist z y < δ → |f y-f z| < α := by
  let C := {U : Set ℝ | IsOpen U ∧ ∀ y ∈ Icc a b ∩ U, ∀ z ∈ Icc a b ∩ U, |f y-f z| < α}
  have t : K ⊆ ⋃₀ C := by
    intro z hz
    have r : quiet f (Icc a b) α z := by
      by_contra e; exact disjoint_left.mp h hz ⟨s hz,e⟩
    obtain ⟨U,o,p,v⟩ := r
    exact mem_sUnion.mpr ⟨U,⟨o,v⟩,p⟩
  obtain ⟨δ,d,w⟩ := lebesgue_number_lemma_of_metric_sUnion k (fun _ hu => hu.1) t
  refine ⟨δ,d,fun y hy z hz v => ?_⟩
  obtain ⟨U,u,j⟩ := w y hy
  exact u.2 y ⟨s hy,j (mem_ball_self d)⟩ z ⟨s hz,j v⟩
abbrev UniformAlpha := @exercise_7_6_10

theorem exercise_7_6_11 (r : a < b) (k : GloballyBoundedOn f (Icc a b))
    (h : volume (Chapter06.badSet f (Icc a b)) = 0) (e : 0 < ε) :
    ∃ n p, IntervalPartition a b n p ∧ UpperSum f n p-LowerSum f n p < ε :=
  (theorem_7_2_8 r k).mp ((theorem_7_6_5 r k).mpr h) _ e
abbrev SmallGapFromNull := @exercise_7_6_11

theorem exercise_7_6_12_a (h : RiemannIntegrable f a b) (p : 0 < α) :
    HasSmallFiniteCovers (loud f (Icc a b) α) := exercise_7_6_9 (badNull h) p
abbrev NullLevels := @exercise_7_6_12_a

theorem exercise_7_6_12_b (h : RiemannIntegrable f a b) : volume (Chapter06.badSet f (Icc a b)) = 0 := by
  rw [exercise_7_6_7_b]
  exact measure_iUnion_null fun i => (definition_6_30_iff _).mp
    (smallFiniteCovers_null (exercise_7_6_12_a h (by positivity)))
abbrev NullDiscontinuities := @exercise_7_6_12_b

end Abbott.UnderstandingAnalysis.Chapter07
