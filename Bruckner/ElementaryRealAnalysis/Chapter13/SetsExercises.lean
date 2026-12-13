import Bruckner.ElementaryRealAnalysis.Chapter11.SequencesSubsequences
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergence
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Linarith

/-! §13.5, PDF 845–847. The reciprocal space has its relative real topology.
For products we compare the book's sum distance with Mathlib's maximum distance. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Filter Set Topology

abbrev ReciprocalSpace := ↥(insert (0 : ℝ) (range unitFraction13))

def reciprocalOrigin : ReciprocalSpace := ⟨0, Or.inl rfl⟩

def reciprocalPoint (n : ℕ) : ReciprocalSpace :=
  ⟨1 / ((n : ℝ) + 1), Or.inr ⟨n, rfl⟩⟩

private theorem reciprocal_cases (x : ReciprocalSpace) :
    x = reciprocalOrigin ∨ ∃ n, reciprocalPoint n = x := by
  rcases x.property with h | ⟨n, hn⟩
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr ⟨n, Subtype.ext hn⟩

private theorem reciprocal_ne (n : ℕ) : reciprocalPoint n ≠ reciprocalOrigin := by
  intro h
  have he : 1 / ((n : ℝ) + 1) = 0 := congrArg Subtype.val h
  exact (by positivity : 0 < 1 / ((n : ℝ) + 1)).ne' he

private theorem reciprocal_limit : Tendsto reciprocalPoint atTop (𝓝 reciprocalOrigin) :=
  tendsto_subtype_rng.mpr unitFraction13_tendsto

private theorem finite_away_from_origin {S : Set ReciprocalSpace}
    (h : Sᶜ ∈ 𝓝 reciprocalOrigin) : S.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (reciprocal_limit.eventually (eventually_mem_set.mpr h))
  refine ((Set.finite_Iio N).image reciprocalPoint).subset ?_
  intro x hx
  rcases reciprocal_cases x with rfl | ⟨n, rfl⟩
  · exact (mem_of_mem_nhds h hx).elim
  · exact ⟨n, lt_of_not_ge fun hn => hN n hn hx, rfl⟩

theorem exercise_13_5_11_a (x : ReciprocalSpace) :
    IsOpen ({x} : Set ReciprocalSpace) ↔ x ≠ reciprocalOrigin := by
  constructor
  · rintro ho rfl
    obtain ⟨n, hn⟩ := (reciprocal_limit.eventually
      (eventually_mem_set.mpr (ho.mem_nhds (mem_singleton _)))).exists
    exact reciprocal_ne n hn
  · intro hx
    obtain ⟨u, v, hu, hv, hxu, h0v, hd⟩ := t2_separation hx
    apply isOpen_singleton_of_finite_mem_nhds x (hu.mem_nhds hxu)
    exact finite_away_from_origin (mem_of_superset (hv.mem_nhds h0v)
      fun _ hy hx' => Set.disjoint_left.mp hd hx' hy)

abbrev ReciprocalSpaceIsolatedPoints := exercise_13_5_11_a

theorem exercise_13_5_11_b (S : Set ReciprocalSpace) :
    (IsOpen S ↔ reciprocalOrigin ∈ S → Sᶜ.Finite) ∧
    (IsClosed S ↔ reciprocalOrigin ∉ S → S.Finite) := by
  have op (T : Set ReciprocalSpace) : IsOpen T ↔ reciprocalOrigin ∈ T → Tᶜ.Finite := by
    refine ⟨fun ht h0 => finite_away_from_origin (by simpa using ht.mem_nhds h0), ?_⟩
    intro ht
    by_cases h0 : reciprocalOrigin ∈ T
    · exact isClosed_compl_iff.mp (ht h0).isClosed
    · refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      have ho := (exercise_13_5_11_a x).mpr (fun e => h0 (e ▸ hx))
      exact mem_of_superset (ho.mem_nhds (mem_singleton _)) (singleton_subset_iff.mpr hx)
  refine ⟨op S, ?_⟩
  simpa only [isOpen_compl_iff, mem_compl_iff, compl_compl] using op Sᶜ

abbrev ReciprocalSpaceOpenAndClosedSets := exercise_13_5_11_b

theorem exercise_13_5_11_c (S : Set ReciprocalSpace) :
    IsClopen S ↔ (reciprocalOrigin ∈ S ∧ Sᶜ.Finite) ∨
      (reciprocalOrigin ∉ S ∧ S.Finite) := by
  rw [IsClopen, (exercise_13_5_11_b S).1, (exercise_13_5_11_b S).2]
  by_cases h : reciprocalOrigin ∈ S <;> simp [h]

abbrev ReciprocalSpaceClopenSets := exercise_13_5_11_c

theorem exercise_13_5_11_d : Bornology.IsBounded (Set.univ : Set ReciprocalSpace) := by
  refine reciprocal_limit.isCompact_insert_range.isBounded.subset ?_
  exact fun x _ => reciprocal_cases x

abbrev ReciprocalSpaceIsBounded := exercise_13_5_11_d

theorem exercise_13_5_11_e (S : Set ReciprocalSpace) :
    (frontier S).Nonempty ↔ (reciprocalOrigin ∈ S ∧ Sᶜ.Infinite) ∨
      (reciprocalOrigin ∉ S ∧ S.Infinite) := by
  rw [Set.nonempty_iff_ne_empty, Ne, ← isClopen_iff_frontier_eq_empty, exercise_13_5_11_c]
  change (¬ ((reciprocalOrigin ∈ S ∧ Sᶜ.Finite) ∨ (reciprocalOrigin ∉ S ∧ S.Finite))) ↔ _
  unfold Set.Infinite
  tauto

abbrev ReciprocalSpaceNonemptyBoundary := exercise_13_5_11_e

theorem exercise_13_5_11_f (x : ReciprocalSpace) :
    AccPt x (𝓟 (Set.univ : Set ReciprocalSpace)) ↔ x = reciprocalOrigin := by
  rw [accPt_iff_nhds]
  constructor
  · intro h
    by_contra hx
    obtain ⟨y, ⟨hy, _⟩, hne⟩ := h _ (((exercise_13_5_11_a x).mpr hx).mem_nhds (mem_singleton _))
    exact hne hy
  · rintro rfl U hU
    obtain ⟨n, hn⟩ := (reciprocal_limit.eventually (eventually_mem_set.mpr hU)).exists
    exact ⟨reciprocalPoint n, ⟨hn, mem_univ _⟩, reciprocal_ne n⟩

abbrev ReciprocalSpaceUniqueAccumulationPoint := exercise_13_5_11_f

theorem exercise_13_5_11_g (S : Set ReciprocalSpace) :
    Dense S ↔ ∀ n, reciprocalPoint n ∈ S := by
  constructor
  · intro h n
    have ho := (exercise_13_5_11_a _).mpr (reciprocal_ne n)
    obtain ⟨y, hy, hs⟩ := mem_closure_iff_nhds.mp (h (reciprocalPoint n)) _
      (ho.mem_nhds (mem_singleton _))
    exact (mem_singleton_iff.mp hy) ▸ hs
  · intro h x
    rcases reciprocal_cases x with rfl | ⟨n, rfl⟩
    · exact mem_closure_of_tendsto reciprocal_limit (Eventually.of_forall h)
    · exact subset_closure (h n)

abbrev ReciprocalSpaceDenseSets := exercise_13_5_11_g

theorem exercise_13_5_11_h :
    reciprocalPoint 0 ∈ Metric.closedBall reciprocalOrigin 1 ∧
      reciprocalPoint 0 ∉ closure (Metric.ball reciprocalOrigin 1) := by
  have hd : dist (reciprocalPoint 0) reciprocalOrigin = 1 := by
    change dist (1 / (↑(0 : ℕ) + (1 : ℝ))) (0 : ℝ) = 1
    norm_num [Real.dist_eq]
  refine ⟨Metric.mem_closedBall.mpr hd.le, fun h => ?_⟩
  have ho := (exercise_13_5_11_a _).mpr (reciprocal_ne 0)
  obtain ⟨y, hy, hb⟩ := mem_closure_iff_nhds.mp h _ (ho.mem_nhds (mem_singleton _))
  rw [mem_singleton_iff] at hy
  exact hd.not_lt (Metric.mem_ball.mp (hy ▸ hb))

abbrev ReciprocalBallClosureMissesEndpoint := exercise_13_5_11_h

section Operations
variable {X : Type*} [MetricSpace X]

theorem exercise_13_5_16_closure (S T : Set X) :
    (S ⊆ T → closure S ⊆ closure T) ∧ closure (S ∪ T) = closure S ∪ closure T ∧
    closure (S ∩ T) ⊆ closure S ∩ closure T ∧ closure (closure S) = closure S :=
  ⟨closure_mono, closure_union, closure_inter_subset, closure_closure⟩

abbrev MetricClosureLaws := @exercise_13_5_16_closure

theorem exercise_13_5_16_interior (S T : Set X) :
    (S ⊆ T → interior S ⊆ interior T) ∧ interior (S ∩ T) = interior S ∩ interior T ∧
    interior S ∪ interior T ⊆ interior (S ∪ T) ∧ interior (interior S) = interior S :=
  ⟨interior_mono, interior_inter, subset_interior_union, interior_interior⟩

abbrev MetricInteriorLaws := @exercise_13_5_16_interior

theorem exercise_13_5_16_d (S T : Set ℕ) :
    closure (S ∩ T) = closure S ∩ closure T ∧
    interior (S ∪ T) = interior S ∪ interior T := by
  simp [(isClosed_discrete _).closure_eq, (isOpen_discrete _).interior_eq]

abbrev DiscreteSpaceHasNoStrictExamples := exercise_13_5_16_d

end Operations

/- The sketches are given as exact loci: the four segments joining the axis
intercepts, the circle, and the four sides of the axis-aligned square. -/
theorem exercise_13_5_17_one (x : Rn 2) :
    |x 0 - (0 : Rn 2) 0| + |x 1 - (0 : Rn 2) 1| = 1 ↔
      |x 0| ≤ 1 ∧ (x 1 = 1 - |x 0| ∨ x 1 = |x 0| - 1) := by
  change |x 0 - 0| + |x 1 - 0| = 1 ↔ _
  rw [sub_zero, sub_zero]
  constructor
  · intro h
    refine ⟨by linarith [abs_nonneg (x 1)], ?_⟩
    rcases le_total 0 (x 1) with h₁ | h₁
    · rw [abs_of_nonneg h₁] at h
      exact Or.inl (by linarith)
    · rw [abs_of_nonpos h₁] at h
      exact Or.inr (by linarith)
  · rintro ⟨h, h₁ | h₁⟩
    · rw [h₁, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
    · rw [h₁, abs_of_nonpos (sub_nonpos.mpr h)]
      linarith

abbrev TaxicabUnitDiamond := exercise_13_5_17_one

theorem exercise_13_5_17_two (x : Rn 2) :
    x ∈ Metric.sphere (0 : Rn 2) 1 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sqrt_eq_iff_eq_sq (by positivity) zero_le_one, one_pow]

abbrev EuclideanUnitCircle := exercise_13_5_17_two

theorem exercise_13_5_17_infty (x : Rn 2) :
    max |x 0 - (0 : Rn 2) 0| |x 1 - (0 : Rn 2) 1| = 1 ↔
      (|x 0| = 1 ∧ |x 1| ≤ 1) ∨ (|x 1| = 1 ∧ |x 0| ≤ 1) := by
  change max |x 0 - 0| |x 1 - 0| = 1 ↔ _
  rw [sub_zero, sub_zero]
  constructor
  · intro h
    rcases le_total |x 0| |x 1| with ht | ht
    · rw [max_eq_right ht] at h
      exact Or.inr ⟨h, ht.trans h.le⟩
    · rw [max_eq_left ht] at h
      exact Or.inl ⟨h, ht.trans h.le⟩
  · rintro (⟨h, ht⟩ | ⟨h, ht⟩)
    · rw [h, max_eq_left ht]
    · rw [h, max_eq_right ht]

abbrev MaximumMetricUnitSquare := exercise_13_5_17_infty

section Product
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def SumMetricOpen (S : Set (X × Y)) : Prop :=
  ∀ p ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ q : X × Y, dist q.1 p.1 + dist q.2 p.2 < r → q ∈ S

theorem exercise_13_5_18_topology (S : Set (X × Y)) : SumMetricOpen S ↔ IsOpen S := by
  rw [Metric.isOpen_iff]
  constructor
  · intro h p hp
    obtain ⟨r, hr, hsub⟩ := h p hp
    refine ⟨r / 2, half_pos hr, fun q hq => hsub q ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
    linarith [hq.1, hq.2]
  · intro h p hp
    obtain ⟨r, hr, hsub⟩ := h p hp
    refine ⟨r, hr, fun q hq => hsub ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor <;> linarith [dist_nonneg (x := q.1) (y := p.1), dist_nonneg (x := q.2) (y := p.2)]

abbrev SumDistanceInducesProductTopology := @exercise_13_5_18_topology

theorem exercise_13_5_18_a {A : Set X} {B : Set Y} (hA : IsOpen A) (hB : IsOpen B) :
    SumMetricOpen (A ×ˢ B) :=
  (exercise_13_5_18_topology _).mpr (hA.prod hB)

abbrev OpenRectanglesForSumDistance := @exercise_13_5_18_a

theorem exercise_13_5_18_b {S : Set (X × Y)} (hs : SumMetricOpen S) :
    ∃ A : S → Set X, ∃ B : S → Set Y, (∀ p, IsOpen (A p) ∧ IsOpen (B p)) ∧
      S = ⋃ p, A p ×ˢ B p := by
  have h := isOpen_prod_iff.mp ((exercise_13_5_18_topology S).mp hs)
  choose A B ho hp hA hB hsub using fun p : S => h p.val.1 p.val.2 p.property
  refine ⟨A, B, fun p => ⟨ho p, hp p⟩, Subset.antisymm ?_ (iUnion_subset hsub)⟩
  exact fun p hps => mem_iUnion.mpr ⟨⟨p, hps⟩, hA ⟨p, hps⟩, hB ⟨p, hps⟩⟩

abbrev SumDistanceOpenSetsAreUnionsOfRectangles := @exercise_13_5_18_b

end Product

theorem exercise_13_5_19 {u : ℕ → Rn 2} (hb : Bornology.IsBounded (range u)) :
    ∃ x : Rn 2, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) :=
  Chapter11.theorem_11_19 hb

abbrev PlaneBolzanoWeierstrass := @exercise_13_5_19

abbrev note_310 := @exercise_13_5_19
abbrev PlaneSubsequenceFromTheEuclideanTheorem := @note_310

theorem note_311 {K : Set (Rn 2)} (hc : IsClosed K) (hb : Bornology.IsBounded K)
    {ι : Type*} [Nonempty ι] (U : ι → Set (Rn 2)) (ho : ∀ i, IsOpen (U i))
    (hcov : K ⊆ ⋃ i, U i) :
    ∃ f : ℕ → ι, (K ⊆ ⋃ n, U (f n)) ∧ ∃ N : ℕ, K ⊆ ⋃ n ≤ N, U (f n) := by
  obtain ⟨f, hf⟩ := hc.isLindelof.indexed_countable_subcover U ho hcov
  refine ⟨f, hf, ?_⟩
  by_contra h
  have hm (n : ℕ) : ∃ x ∈ K, x ∉ ⋃ i ≤ n, U (f i) :=
    Set.not_subset.mp fun hn => h ⟨n, hn⟩
  choose u hu hmiss using hm
  obtain ⟨x, φ, hφ, ht⟩ := exercise_13_5_19 (u := u) (hb.subset (range_subset_iff.mpr hu))
  have hx := hc.mem_of_tendsto ht (Eventually.of_forall fun n => hu (φ n))
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hf hx)
  obtain ⟨n, hn, hin⟩ := ((ht.eventually ((ho _).eventually_mem hi)).and
    (hφ.tendsto_atTop.eventually (eventually_ge_atTop i))).exists
  exact hmiss (φ n) (mem_iUnion₂.mpr ⟨i, hin, hn⟩)

abbrev PlaneCountableSubcoverHasFinitePrefix := @note_311

theorem exercise_13_5_20 (K : Set (Rn 2)) :
    IsCompact K ↔ IsClosed K ∧ Bornology.IsBounded K :=
  Metric.isCompact_iff_isClosed_bounded

abbrev PlaneHeineBorel := exercise_13_5_20

end Bruckner.ElementaryRealAnalysis.Chapter13
