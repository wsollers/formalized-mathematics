import Copson.MetricSpaces.Chapter04.Cantor
import Copson.MetricSpaces.Chapter03.Density

noncomputable section
open Set Filter Metric Topology
namespace Copson.MetricSpaces.Chapter04

variable {X : Type*} [MetricSpace X]

theorem p056_l30 (A : Set X) :
    IsMeagre A ↔ ∃ family : ℕ → Set X, (∀ n, IsNowhereDense (family n)) ∧ A = ⋃ n, family n := by
  rw [isMeagre_iff_countable_union_isNowhereDense]
  constructor
  · rintro ⟨collection, thin, countable, cover⟩
    rcases collection.eq_empty_or_nonempty with empty | inhabited
    · subst collection
      simp only [sUnion_empty, subset_empty_iff] at cover
      exact ⟨fun _ => ∅, fun _ => isNowhereDense_empty, by simp [cover]⟩
    obtain ⟨family, rfl⟩ := countable.exists_eq_range inhabited
    rw [sUnion_range] at cover
    exact ⟨fun n => A ∩ family n, fun n =>
      IsNowhereDense.mono inter_subset_right (thin _ (mem_range_self n)),
      by rw [← inter_iUnion, inter_eq_self_of_subset_left cover]⟩
  · rintro ⟨family, thin, rfl⟩
    exact ⟨range family, by rintro _ ⟨n, rfl⟩; exact thin n, countable_range _,
      by rw [sUnion_range]⟩
abbrev FirstCategoryBySequence := @p056_l30

def p056_l32 (A : Set X) := ¬ IsMeagre A
abbrev SecondCategory (A : Set X) := p056_l32 A

theorem p057_l08 {A : Set X} (thin : IsNowhereDense A) :
    Dense (Chapter03.Exterior A) := (Chapter03.p043_l31 _).mp thin
abbrev DenseExterior := @p057_l08

theorem p057_l10 {A : Set X} (thin : IsNowhereDense A) (center : X)
    {radius : ℝ} (positive : 0 < radius) :
    ∃ point : X, ∃ margin > 0, ball point margin ⊆ ball center radius ∩ Chapter03.Exterior A ∧
      ∀ size, 0 < size → size < margin →
        closedBall point size ⊆ ball center radius ∧ Disjoint (closedBall point size) A := by
  obtain ⟨point, inside⟩ := (Chapter03.p038_l13 _ _).mp (p057_l08 thin center) radius positive
  obtain ⟨margin, valid, fits⟩ := Metric.isOpen_iff.mp (isOpen_ball.inter isOpen_interior) point inside
  refine ⟨point, margin, valid, fits, fun size _ smaller => ?_⟩
  have small := (closedBall_subset_ball smaller).trans fits
  exact ⟨small.trans inter_subset_left,
    disjoint_left.mpr fun _ member => interior_subset (small member).2⟩
abbrev ClosedSubballAvoidsThinSet := @p057_l10

-- Nested by `⊆` only because of Errata Copson-016.
theorem p057_l16_corrected (family : ℕ → Set X) (thin : ∀ n, IsNowhereDense (family n))
    (center : X) {radius : ℝ} (positive : 0 < radius) :
    ∃ (centers : ℕ → X) (sizes : ℕ → ℝ),
      closedBall (centers 0) (sizes 0) ⊆ ball center radius ∧
      (∀ n, 0 < sizes n ∧ sizes n < 1 / ((n : ℝ) + 1)) ∧
      (∀ n, closedBall (centers (n + 1)) (sizes (n + 1)) ⊆ ball (centers n) (sizes n)) ∧
      (∀ n, ∀ i ≤ n, Disjoint (closedBall (centers n) (sizes n)) (family i)) ∧
      Tendsto sizes atTop (𝓝 0) := by
  let Region := X × {r : ℝ // 0 < r}
  have step (n : ℕ) (previous : Region) :
      ∃ chosen : Region, chosen.2.val < 1 / ((n : ℝ) + 1) ∧
        closedBall chosen.1 chosen.2.val ⊆ ball previous.1 previous.2.val ∧
        Disjoint (closedBall chosen.1 chosen.2.val) (family n) := by
    obtain ⟨point, margin, valid, _, fits⟩ := p057_l10 (thin n) previous.1 previous.2.property
    obtain ⟨size, nonzero, small⟩ := exists_between
      (lt_min valid (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact ⟨(point, ⟨size, nonzero⟩), (lt_min_iff.mp small).2,
      fits size nonzero (lt_min_iff.mp small).1⟩
  choose next control using step
  let regions : ℕ → Region :=
    Nat.rec (motive := fun _ => Region) (center, ⟨radius, positive⟩) next
  let sets := fun n => closedBall (regions (n + 1)).1 (regions (n + 1)).2.val
  have nested : Antitone sets := antitone_nat_of_succ_le fun n =>
    (control (n + 1) (regions (n + 1))).2.1.trans ball_subset_closedBall
  exact ⟨fun n => (regions (n + 1)).1, fun n => (regions (n + 1)).2.val,
    (control 0 (regions 0)).2.1,
    fun n => ⟨(regions (n + 1)).2.property, (control n (regions n)).1⟩,
    fun n => (control (n + 1) (regions (n + 1))).2.1,
    fun n i earlier => Disjoint.mono_left (nested earlier) (control i (regions i)).2.2,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (regions (n + 1)).2.property.le)
      (fun n => (control n (regions n)).1.le)⟩
abbrev NestedAvoidingBalls := @p057_l16_corrected

theorem p057_l16_counterexample :
    (∀ _ : ℕ, IsNowhereDense (∅ : Set Unit)) ∧
      ¬∃ centers : ℕ → Unit, ∃ sizes, StrictNest centers sizes := by
  refine ⟨fun _ => isNowhereDense_empty, ?_⟩
  rintro ⟨centers, sizes, nest⟩
  apply (nest.2 0).2
  intro point _
  rw [Subsingleton.elim point (centers 1)]
  exact mem_closedBall_self (nest.1 1).le
abbrev NoStrictNestOnSingleton := p057_l16_counterexample

theorem p057_l24 [CompleteSpace X] (family : ℕ → Set X)
    (thin : ∀ n, IsNowhereDense (family n)) (center : X) {radius : ℝ} (positive : 0 < radius) :
    ∃ point ∈ ball center radius, point ∉ ⋃ n, family n := by
  obtain ⟨centers, sizes, first, bounds, inside, disjoint, shrinks⟩ :=
    p057_l16_corrected family thin center positive
  obtain ⟨point, singleton⟩ := p056_l23 (sets := fun n => closedBall (centers n) (sizes n))
    (fun _ => isClosed_closedBall) (fun n => ⟨_, mem_closedBall_self (bounds n).1.le⟩)
    (antitone_nat_of_succ_le fun n => (inside n).trans ball_subset_closedBall)
    (diameterVanishes centers shrinks)
  have member := mem_iInter.mp (singleton.symm ▸ mem_singleton point :
    point ∈ ⋂ n, closedBall (centers n) (sizes n))
  refine ⟨point, first (member 0), ?_⟩
  intro covered
  obtain ⟨n, belongs⟩ := mem_iUnion.mp covered
  exact disjoint_left.mp (disjoint n n le_rfl) (member n) belongs
abbrev AvoidCountablyManyThinSets := @p057_l24

theorem p057_l02_counterexample :
    CompleteSpace Empty ∧ IsMeagre (univ : Set Empty) := by
  refine ⟨Metric.complete_of_cauchySeq_tendsto fun terms _ => (terms 0).elim, ?_⟩
  rw [Set.univ_eq_empty_iff.mpr (inferInstance : IsEmpty Empty)]
  exact IsMeagre.empty
abbrev EmptySpaceIsMeagre := p057_l02_counterexample

-- `[Nonempty X]` added because of Errata Copson-017.
theorem p057_l02_corrected (X : Type*) [MetricSpace X] [CompleteSpace X] [Nonempty X] :
    SecondCategory (univ : Set X) := by
  intro meagre
  obtain ⟨family, thin, cover⟩ := (p056_l30 _).mp meagre
  obtain ⟨point, _, missed⟩ := p057_l24 family thin (Classical.arbitrary X) one_pos
  exact missed (cover ▸ mem_univ point)
abbrev BaireNonemptyCompleteSpace := p057_l02_corrected

end Copson.MetricSpaces.Chapter04
