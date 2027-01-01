import Hunter.AnIntroductionToRealAnalysis.Chapter01.Bounds
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Perfect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter01

open Set Filter Topology

theorem p007_l21_counterexample :
    (∀ s ∈ (∅ : Set (Set ℝ)), IsOpen s) ∧
    ¬ ∃ T : TopologicalSpace ℝ, {s | IsOpen[T] s} = ∅ := by
  refine ⟨by simp, ?_⟩
  rintro ⟨T, hT⟩
  have h : univ ∈ {s | IsOpen[T] s} := T.isOpen_univ
  rw [hT] at h
  exact h

abbrev EmptyFamilyObstruction := p007_l21_counterexample

theorem p007_l21_corrected (T : TopologicalSpace ℝ) :
    (∀ s : Set ℝ, IsOpen[T] s ↔ IsOpen s) ↔ T = (inferInstance : TopologicalSpace ℝ) :=
  TopologicalSpace.ext_iff.symm

abbrev FullOpenFamily := p007_l21_corrected

theorem p007_l22 (f : ℝ → ℝ) :
    Continuous f ↔ ∀ U, IsOpen U → IsOpen (f ⁻¹' U) := continuous_def

abbrev ContinuityByOpenPreimages := p007_l22

theorem definition_1_16 (x : ℝ) (U : Set ℝ) :
    U ∈ 𝓝 x ↔ ∃ r > 0, Ioo (x - r) (x + r) ⊆ U := by
  simp only [Metric.mem_nhds_iff, Real.ball_eq_Ioo]

abbrev IntervalNeighborhood := definition_1_16

theorem definition_1_12 (G : Set ℝ) :
    IsOpen G ↔ ∀ x ∈ G, ∃ r > 0, Ioo (x - r) (x + r) ⊆ G := by
  simp only [Metric.isOpen_iff, Real.ball_eq_Ioo]

abbrev IntervalOpenness := definition_1_12

theorem definition_1_13 (s : Set ℝ) (x : ℝ) :
    (x ∈ interior s ↔ ∃ r > 0, Ioo (x - r) (x + r) ⊆ s) ∧
    (x ∈ frontier s ↔ ∀ r > 0, (Ioo (x - r) (x + r) ∩ s).Nonempty ∧
      (Ioo (x - r) (x + r) ∩ sᶜ).Nonempty) := by
  refine ⟨mem_interior_iff_mem_nhds.trans (definition_1_16 x s), ?_⟩
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff, mem_closure_iff]
  constructor
  · intro h r hr
    have hn : Ioo (x - r) (x + r) ∈ 𝓝 x :=
      (definition_1_16 _ _).mpr ⟨r, hr, Subset.rfl⟩
    exact ⟨h.1 _ isOpen_Ioo (mem_of_mem_nhds hn), h.2 _ isOpen_Ioo (mem_of_mem_nhds hn)⟩
  · intro h
    constructor
    · intro U ho hx
      obtain ⟨r, hr, hU⟩ := (definition_1_12 U).mp ho x hx
      exact (h r hr).1.mono (inter_subset_inter hU Subset.rfl)
    · intro U ho hx
      obtain ⟨r, hr, hU⟩ := (definition_1_12 U).mp ho x hx
      exact (h r hr).2.mono (inter_subset_inter hU Subset.rfl)

abbrev InteriorAndFrontier := definition_1_13

theorem p007_l30 (s : Set ℝ) : IsOpen s ↔ s ⊆ interior s :=
  subset_interior_iff_isOpen.symm

abbrev OpenByInterior := p007_l30

theorem example_1_14 :
    IsOpen (Ioo (0 : ℝ) 1) ∧ ∀ x ∈ Ioo (0 : ℝ) 1,
      let d := min (x / 2) ((1 - x) / 2)
      x ∈ Ioo (x / 2) ((1 + x) / 2) ∧
      Ioo (x / 2) ((1 + x) / 2) ⊆ Ioo (0 : ℝ) 1 ∧
      0 < d ∧ Ioo (x - d) (x + d) ⊆ Ioo (0 : ℝ) 1 := by
  refine ⟨isOpen_Ioo, ?_⟩
  rintro x ⟨hx, hx'⟩
  dsimp
  refine ⟨⟨by linarith, by linarith⟩, ?_, lt_min (by linarith) (by linarith), ?_⟩
  · rintro y ⟨hy, hy'⟩
    exact ⟨by linarith, by linarith⟩
  · rintro y ⟨hy, hy'⟩
    exact ⟨by linarith [min_le_left (x / 2) ((1 - x) / 2)],
      by linarith [min_le_right (x / 2) ((1 - x) / 2)]⟩

abbrev UnitIntervalMargins := example_1_14

theorem p007_l52 (a b : ℝ) : IsOpen (Ioo a b) ∧ IsOpen (Iio b) ∧ IsOpen (Ioi a) :=
  ⟨isOpen_Ioo, isOpen_Iio, isOpen_Ioi⟩

abbrev OpenIntervalsAndRays := p007_l52

theorem p007_l53 {ι κ : Type*} [Finite κ] (U : ι → Set ℝ) (V : κ → Set ℝ)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) :
    IsOpen (⋃ i, U i) ∧ IsOpen (⋂ i, V i) :=
  ⟨isOpen_iUnion hU, isOpen_iInter_of_finite hV⟩

abbrev OpenFamilyOperations := @p007_l53

theorem p007_l54 {G : Set ℝ} (hG : IsOpen G) :
    ∃ S : Set (Set ℝ), S.Countable ∧
      (∀ I ∈ S, I.Nonempty ∧ IsOpen I ∧ I.OrdConnected) ∧ S.Pairwise Disjoint ∧ ⋃₀ S = G := by
  let S := connectedComponentIn G '' G
  have hI : ∀ I ∈ S, I.Nonempty ∧ IsOpen I ∧ I.OrdConnected := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, mem_connectedComponentIn hx⟩, (definition_1_12 _).mpr fun y hy => ?_,
      isPreconnected_connectedComponentIn.ordConnected⟩
    obtain ⟨r, hr, hs⟩ := (definition_1_12 G).mp hG y (connectedComponentIn_subset G x hy)
    rw [connectedComponentIn_eq hy]
    exact ⟨r, hr, isPreconnected_Ioo.subset_connectedComponentIn
      ⟨by linarith, by linarith⟩ hs⟩
  have hd : S.Pairwise Disjoint := by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hne
    refine Set.disjoint_left.mpr fun z hz hz' => hne ?_
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
  refine ⟨S, Set.PairwiseDisjoint.countable_of_isOpen (s := id) hd
    (fun I h => (hI I h).2.1) (fun I h => (hI I h).1), hI, hd, ?_⟩
  refine Subset.antisymm ?_ fun x hx => ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  rintro x ⟨_, ⟨y, _, rfl⟩, hx⟩
  exact connectedComponentIn_subset G y hx

abbrev DisjointOpenIntervals := @p007_l54

theorem example_1_15 :
    (∀ i, IsOpen (Ioo (-reciprocal i) (reciprocal i))) ∧
    (⋂ i, Ioo (-reciprocal i) (reciprocal i)) = {0} ∧ ¬ IsOpen ({0} : Set ℝ) := by
  refine ⟨fun _ => isOpen_Ioo, ?_, not_isOpen_singleton _⟩
  ext x
  rw [mem_iInter, mem_singleton_iff]
  constructor
  · intro hx
    by_contra h
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt (abs_pos.mpr h)
    exact hi.not_ge (abs_lt.mpr (hx i)).le
  · rintro rfl i
    exact ⟨neg_lt_zero.mpr (reciprocal_pos i), reciprocal_pos i⟩

abbrev ShrinkingIntervals := example_1_15

theorem example_1_17 {a b x : ℝ} (l : a < x) (r : x < b) :
    Icc a b ∈ 𝓝 x ∧ Icc a b ∉ 𝓝 a ∧ Icc a b ∉ 𝓝 b ∧ ¬ IsOpen (Icc a b) := by
  have hn (y : ℝ) : Icc a b ∈ 𝓝 y ↔ y ∈ Ioo a b := by
    rw [← mem_interior_iff_mem_nhds, interior_Icc]
  have ha : Icc a b ∉ 𝓝 a := by simp [hn]
  exact ⟨(hn x).mpr ⟨l, r⟩, ha, by simp [hn],
    fun h => ha (h.mem_nhds ⟨le_rfl, (l.trans r).le⟩)⟩

abbrev ClosedIntervalNeighborhoods := @example_1_17

theorem definition_1_18 (s : Set ℝ) :
    IsOpen s ↔ ∀ x ∈ s, ∃ U ∈ 𝓝 x, U ⊆ s :=
  ⟨fun h _ hx => ⟨s, h.mem_nhds hx, Subset.rfl⟩,
    fun h => isOpen_iff_mem_nhds.mpr fun x hx => by
      obtain ⟨U, hU, hUs⟩ := h x hx
      exact mem_of_superset hU hUs⟩

abbrev OpenByNeighborhoods := definition_1_18

def definition_1_19 (A B : Set ℝ) : Prop := ∃ U, IsOpen U ∧ B = A ∩ U
abbrev RelativeOpen := definition_1_19

lemma relativeOpen_iff_subtype {A B : Set ℝ} (h : B ⊆ A) :
    RelativeOpen A B ↔ IsOpen ((Subtype.val : A → ℝ) ⁻¹' B) := by
  change _ ↔ ∃ U : Set ℝ, IsOpen U ∧
    (Subtype.val : A → ℝ) ⁻¹' U = (Subtype.val : A → ℝ) ⁻¹' B
  constructor
  · rintro ⟨U, ho, rfl⟩
    refine ⟨U, ho, ?_⟩
    ext x
    exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩
  · rintro ⟨U, ho, he⟩
    refine ⟨U, ho, ?_⟩
    ext x
    have e (hx : x ∈ A) : x ∈ U ↔ x ∈ B :=
      Set.ext_iff.mp he (⟨x, hx⟩ : A)
    exact ⟨fun hx => ⟨h hx, (e (h hx)).mpr hx⟩, fun hx => (e hx.1).mp hx.2⟩

theorem example_1_20 {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 < b) (hb' : b ≤ 1) :
    Ioc a 1 = Icc (0 : ℝ) 1 ∩ Ioo a 2 ∧ Ico 0 b = Icc (0 : ℝ) 1 ∩ Ioo (-1) b ∧
    RelativeOpen (Icc 0 1) (Ioc a 1) ∧ RelativeOpen (Icc 0 1) (Ico 0 b) ∧
    ¬ IsOpen (Ioc a 1) ∧ ¬ IsOpen (Ico 0 b) := by
  have e : Ioc a 1 = Icc (0 : ℝ) 1 ∩ Ioo a 2 := by
    ext x
    exact ⟨fun h => ⟨⟨ha.trans h.1.le, h.2⟩, h.1, h.2.trans_lt (by norm_num)⟩,
      fun h => ⟨h.2.1, h.1.2⟩⟩
  have f : Ico 0 b = Icc (0 : ℝ) 1 ∩ Ioo (-1) b := by
    ext x
    exact ⟨fun h => ⟨⟨h.1, h.2.le.trans hb'⟩, lt_of_lt_of_le (by norm_num) h.1, h.2⟩,
      fun h => ⟨h.1.1, h.2.2⟩⟩
  refine ⟨e, f, ⟨_, isOpen_Ioo, e⟩, ⟨_, isOpen_Ioo, f⟩, ?_, ?_⟩
  · intro h
    have hx := subset_interior_iff_isOpen.mpr h (show (1 : ℝ) ∈ Ioc a 1 from ⟨ha', le_rfl⟩)
    simp [interior_Ioc] at hx
  · intro h
    have hx := subset_interior_iff_isOpen.mpr h (show (0 : ℝ) ∈ Ico 0 b from ⟨le_rfl, hb⟩)
    simp [interior_Ico] at hx

abbrev HalfOpenTraces := @example_1_20

def definition_1_21 (A : Set ℝ) (x : ℝ) (C : Set ℝ) : Prop :=
  x ∈ A ∧ ∃ V ∈ 𝓝 x, C = A ∩ V

abbrev RelativeNeighborhood := definition_1_21

lemma relativeNeighborhood_iff (A : Set ℝ) (x : ℝ) (C : Set ℝ) :
    RelativeNeighborhood A x C ↔ x ∈ A ∧ C ⊆ A ∧ C ∈ 𝓝[A] x := by
  constructor
  · rintro ⟨hx, V, hV, rfl⟩
    exact ⟨hx, inter_subset_left, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨V, hV, fun _ h => ⟨h.2, h.1⟩⟩⟩
  · rintro ⟨hx, hCA, hC⟩
    obtain ⟨V, hV, hVC⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hC
    refine ⟨hx, V ∪ C, mem_of_superset hV subset_union_left, ?_⟩
    exact Subset.antisymm (fun _ h => ⟨hCA h, Or.inr h⟩)
      (fun _ h => h.2.elim (fun hv => hVC ⟨hv, h.1⟩) id)

theorem p009_l03 {A B : Set ℝ} (h : RelativeOpen A B) :
    ∀ x ∈ B, RelativeNeighborhood A x B := by
  obtain ⟨U, ho, rfl⟩ := h
  exact fun _ hx => ⟨hx.1, U, ho.mem_nhds hx.2, rfl⟩

abbrev OpenTraceIsNeighborhood := @p009_l03

theorem p009_l07 {A B : Set ℝ} (hBA : B ⊆ A) (V : ℝ → Set ℝ)
    (hV : ∀ x ∈ B, IsOpen (V x) ∧ x ∈ V x ∧ A ∩ V x ⊆ B) :
    IsOpen (⋃ x ∈ B, V x) ∧ B = A ∩ (⋃ x ∈ B, V x) := by
  refine ⟨isOpen_biUnion (fun x hx => (hV x hx).1), Subset.antisymm ?_ ?_⟩
  · exact fun x hx => ⟨hBA hx, mem_iUnion₂.mpr ⟨x, hx, (hV x hx).2.1⟩⟩
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp hy.2
    exact (hV x hx).2.2 ⟨hy.1, hxy⟩

abbrev UnionOfLocalTraces := @p009_l07

theorem proposition_1_22 {A B : Set ℝ} (hBA : B ⊆ A) :
    RelativeOpen A B ↔ ∀ x ∈ B, ∃ C, RelativeNeighborhood A x C ∧ C ⊆ B := by
  refine ⟨fun h x hx => ⟨B, p009_l03 h x hx, Subset.rfl⟩, ?_⟩
  intro h
  refine ⟨interior (Aᶜ ∪ B), isOpen_interior, Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨_, ⟨_, V, hV, rfl⟩, hs⟩ := h x hx
    refine ⟨hBA hx, mem_interior_iff_mem_nhds.mpr (mem_of_superset hV ?_)⟩
    intro y hy
    by_cases ha : y ∈ A
    · exact Or.inr (hs ⟨ha, hy⟩)
    · exact Or.inl ha
  · intro y hy
    exact (interior_subset hy.2).resolve_left fun hn => hn hy.1

abbrev RelativeNeighborhoodCriterion := @proposition_1_22

end Hunter.AnIntroductionToRealAnalysis.Chapter01
