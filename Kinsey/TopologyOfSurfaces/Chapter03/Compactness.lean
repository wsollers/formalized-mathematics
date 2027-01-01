import Kinsey.TopologyOfSurfaces.Chapter03.FiniteSpaces
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set Filter Topology Metric
noncomputable section
universe u
variable {X : Type u} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

def definition_3_16_cover {ι : Type*} (A : Set X) (U : ι → Set X) :=
  (∀ i, IsOpen (U i)) ∧ A ⊆ ⋃ i, U i
abbrev OpenCover := @definition_3_16_cover

def definition_3_16_subcover {ι : Type*} (A : Set X) (U : ι → Set X) (s : Set ι) :=
  definition_3_16_cover A U ∧ A ⊆ ⋃ i ∈ s, U i
abbrev OpenSubcover := @definition_3_16_subcover

def definition_3_16_finite {ι : Type*} (A : Set X) (U : ι → Set X) (s : Set ι) :=
  definition_3_16_subcover A U s ∧ s.Finite
abbrev FiniteOpenSubcover := @definition_3_16_finite

theorem definition_3_17 (X : Type u) [TopologicalSpace X] :
    CompactSpace X ↔ ∀ {ι : Type u} (U : ι → Set X), definition_3_16_cover univ U →
      ∃ s : Finset ι, definition_3_16_finite univ U s := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  constructor
  · intro h ι U hU
    obtain ⟨s,hs⟩ := h U hU.1 hU.2
    exact ⟨s,⟨hU,hs⟩,s.finite_toSet⟩
  · intro h ι U ho hc
    obtain ⟨s,hs⟩ := h U ⟨ho,hc⟩
    exact ⟨s,hs.1.2⟩
abbrev CompactByOpenCovers := definition_3_17

theorem exercise_3_15 (X : Type*) [TopologicalSpace X] [Finite X] :
    CompactSpace X := inferInstance
abbrev FiniteSpacesCompact := exercise_3_15

theorem p050_l13 :
    definition_3_16_cover univ (fun n : ℤ => ball (0 : ℂ) (n : ℝ)) ∧
    (∀ s : Finset ℤ, ¬ (univ : Set ℂ) ⊆ ⋃ n ∈ s, ball 0 (n : ℝ)) ∧ ¬ CompactSpace ℂ := by
  have h : definition_3_16_cover univ (fun n : ℤ => ball (0 : ℂ) (n : ℝ)) := by
    refine ⟨fun _ => isOpen_ball, fun z _ => ?_⟩
    obtain ⟨n,hn⟩ := exists_int_gt (dist z 0)
    exact mem_iUnion.mpr ⟨n,mem_ball.mpr hn⟩
  have k (s : Finset ℤ) (hs : (univ : Set ℂ) ⊆ ⋃ n ∈ s, ball 0 (n : ℝ)) : False := by
    obtain ⟨b,hb⟩ := s.finite_toSet.bddAbove
    obtain ⟨n,hn,hd⟩ := mem_iUnion₂.mp (hs (mem_univ ((b : ℝ) : ℂ)))
    have hle : (n : ℝ) ≤ b := by exact_mod_cast (show n ≤ b from hb hn)
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] at hd
    exact hd.not_ge (hle.trans (le_abs_self _))
  refine ⟨h,k,fun hc => ?_⟩
  obtain ⟨s,hs⟩ := hc.isCompact_univ.elim_finite_subcover _ h.1 h.2
  exact k s hs
abbrev IntegerDiscCoverEscapes := p050_l13

theorem p050_l15 (X : Type*) [TopologicalSpace X] :
    definition_3_16_finite univ (fun _ : Unit => (univ : Set X)) univ := by
  exact ⟨⟨⟨fun _ => isOpen_univ, fun _ hx => mem_iUnion.mpr ⟨(), hx⟩⟩,
    fun _ hx => mem_iUnion₂.mpr ⟨(), mem_univ _, hx⟩⟩, finite_univ⟩
abbrev TrivialFiniteCover := p050_l15

def tailInterval (n : ℕ) : Set ℝ := Ioo (1 / ((n : ℝ) + 1)) 1

theorem p050_l18_counterexample :
    Ioo (0 : ℝ) 1 ⊆ Ioo (1 / ((-1 : ℤ) : ℝ)) 1 := by
  intro x hx
  exact ⟨lt_trans (by norm_num) hx.1,hx.2⟩
abbrev NegativeIndexCoversInterval := p050_l18_counterexample

theorem p050_l18_corrected :
    -- positive indices only because of Errata Kinsey-025
    definition_3_16_cover (Ioo 0 1) tailInterval ∧
    (∀ s : Finset ℕ, ¬ Ioo (0 : ℝ) 1 ⊆ ⋃ n ∈ s, tailInterval n) ∧
    ¬ IsCompact (Ioo (0 : ℝ) 1) := by
  have h : definition_3_16_cover (Ioo 0 1) tailInterval := by
    refine ⟨fun _ => isOpen_Ioo, fun x hx => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hx.1
    exact mem_iUnion.mpr ⟨n,hn,hx.2⟩
  have k (s : Finset ℕ) (hs : Ioo (0 : ℝ) 1 ⊆ ⋃ n ∈ s, tailInterval n) : False := by
    obtain ⟨b,hb⟩ := s.finite_toSet.bddAbove
    have hx : 1 / ((b : ℝ) + 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one (by positivity : 0 < (b : ℝ) + 2)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) b])⟩
    obtain ⟨n,hn,hx'⟩ := mem_iUnion₂.mp (hs hx)
    have hle : (n : ℝ) ≤ b := by exact_mod_cast (show n ≤ b from hb hn)
    exact hx'.1.not_ge (one_div_le_one_div_of_le (by positivity) (by linarith))
  refine ⟨h,k,fun hc => ?_⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover _ h.1 h.2
  exact k s hs
abbrev PositiveReciprocalCover := p050_l18_corrected

theorem exercise_3_16 (X : Type*) [TopologicalSpace X] [IndiscreteTopology X] :
    CompactSpace X := inferInstance
abbrev IndiscreteSpacesCompact := exercise_3_16

theorem p045_l24 : @CompactSpace ℂ ⊤ ∧ ¬ CompactSpace ℂ :=
  ⟨@exercise_3_16 ℂ ⊤ inferInstance,p050_l13.2.2⟩
abbrev ChangingTopologyChangesCompactness := p045_l24

theorem p050_l23 {n : ℕ} (S : Set (Chapter02.Point n)) :
    IsCompact S ↔ IsClosed S ∧ Bornology.IsBounded S := isCompact_iff_isClosed_bounded
abbrev EuclideanOpenCoverHeineBorel := @p050_l23

theorem theorem_3_18 [CompactSpace X] {A : Set X} (h : IsClosed A) :
    IsCompact A := h.isCompact
abbrev ClosedSubsetsOfCompactSpaces := @theorem_3_18

theorem theorem_3_19 [CompactSpace X] {f : X → Y} (hc : Continuous f)
    (hs : Function.Surjective f) : CompactSpace Y := hs.compactSpace hc
abbrev ContinuousOntoPreservesCompactness := @theorem_3_19

theorem exercise_3_21 [CompactSpace X] {f : X → Y} (hc : Continuous f)
    (hs : Function.Surjective f) : CompactSpace Y := theorem_3_19 hc hs
abbrev CompactContinuousSurjectiveImage := @exercise_3_21

theorem p051_l20 (e : X ≃ₜ Y) : CompactSpace X ↔ CompactSpace Y :=
  ⟨fun h => by letI := h; exact theorem_3_19 e.continuous e.surjective,
   fun h => by letI := h; exact theorem_3_19 e.symm.continuous e.symm.surjective⟩
abbrev CompactHomeomorphismInvariant := @p051_l20

theorem p051_l24 [CompactSpace X] (u : ℕ → X) : ∃ x, MapClusterPt x atTop u := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_mapClusterPt (f := atTop) (u := u)
    (tendsto_principal.mpr (Eventually.of_forall fun n => mem_univ (u n)))
  exact ⟨x,hx⟩
abbrev CompactImpliesSequenceCluster := @p051_l24

abbrev SmallSets := {s : Set ℝ // s.Countable}
def downSpace : TopologicalSpace SmallSets := arrowSpace (fun x y => y.val ⊆ x.val)

/-- Countable unions give upper bounds for sequences, but finite unions
of countable subsets cannot exhaust the real line. -/
theorem p051_l25 :
    (∀ u : ℕ → SmallSets, ∃ x, @MapClusterPt SmallSets downSpace ℕ x atTop u) ∧
      ¬ @CompactSpace SmallSets downSpace := by
  letI : TopologicalSpace SmallSets := downSpace
  constructor
  · intro u
    let x : SmallSets := ⟨⋃ n, (u n).val, countable_iUnion fun n => (u n).property⟩
    refine ⟨x,Filter.Tendsto.mapClusterPt ?_⟩
    apply _root_.tendsto_nhds.mpr
    intro U ho hx
    exact Eventually.of_forall fun n => ho x (u n) (subset_iUnion (fun i => (u i).val) n) hx
  · intro h
    let D (x : SmallSets) := {y : SmallSets | y.val ⊆ x.val}
    have ho (x) : IsOpen (D x) := fun _ _ hz hy => hz.trans hy
    have hc : univ ⊆ ⋃ x, D x := fun x _ => mem_iUnion.mpr ⟨x,Subset.rfl⟩
    obtain ⟨s,hs⟩ := h.isCompact_univ.elim_finite_subcover D ho hc
    have hct : (⋃ i : s, i.val.val).Countable := countable_iUnion fun i => i.val.property
    apply (Set.not_countable_univ (α := ℝ))
    apply hct.mono
    intro r _
    let a : SmallSets := ⟨{r},countable_singleton r⟩
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hs (mem_univ a))
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,h (mem_singleton r)⟩
abbrev SequenceClustersWithoutCompactness := p051_l25

end
end Kinsey.TopologyOfSurfaces.Chapter03
