import Bruckner.ElementaryRealAnalysis.Chapter13.CompactCoversExercises
import Mathlib.Topology.DiscreteSubset

/-! Note 362. Ordinary subspace discreteness is too weak in the printed
converse. The needed uniform isolation may deteriorate near the compact
core, but not outside an arbitrary open neighborhood of that core. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set
open scoped Topology

variable {X : Type*} [MetricSpace X]

theorem note_362_counterexample :
    (∃ K D : Set PositiveReciprocalSpace, IsCompact K ∧ IsDiscrete D ∧ K ∪ D = univ) ∧
    ¬ MetricLebesgueProperty (Set.univ : Set PositiveReciprocalSpace) := by
  have hd : IsDiscrete (Set.univ : Set PositiveReciprocalSpace) := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x _ => ?_
    exact ⟨{x}, (exercise_13_5_3_b _).1, inter_univ _⟩
  refine ⟨⟨∅, univ, isCompact_empty, hd, empty_union _⟩, fun h => ?_⟩
  let C := range fun x : PositiveReciprocalSpace => ({x} : Set PositiveReciprocalSpace)
  have hc : MetricOpenCover univ C := by
    refine ⟨?_, fun x _ => mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, mem_singleton x⟩⟩
    exact fun U _ => (exercise_13_5_3_b U).1
  obtain ⟨L, hL, hpair⟩ := h C hc
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hL
  have hp (i : ℕ) : 0 < unitFraction13 i := by unfold unitFraction13; positivity
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hp n)
  let x : PositiveReciprocalSpace := ⟨unitFraction13 n, mem_range_self n⟩
  let y : PositiveReciprocalSpace := ⟨unitFraction13 m, mem_range_self m⟩
  have hyx : y.val < x.val := hm
  have hxy : dist x y < L := by
    change dist x.val y.val < L
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hyx)]
    exact (sub_lt_self _ (show 0 < y.val from hp m)).trans hn
  obtain ⟨_, ⟨z, rfl⟩, hx, hy⟩ := hpair x (mem_univ _) y (mem_univ _) hxy
  exact hyx.ne (congrArg Subtype.val ((mem_singleton_iff.mp hy).trans
    (mem_singleton_iff.mp hx).symm))

abbrev DiscreteReciprocalsHaveNoSingletonLebesgueNumber := note_362_counterexample

/-- If the first endpoints never cluster, each point has a neighborhood
avoiding an entire tail. Shrinking it also separates the finitely many
remaining pairs. The resulting cover cannot have a Lebesgue number. -/
private theorem clusterOfShrinkingPairs (h : MetricLebesgueProperty (Set.univ : Set X))
    (u v : ℕ → X) (hne : ∀ n, u n ≠ v n)
    (hd : ∀ n, dist (u n) (v n) < unitFraction13 n) :
    ∃ x, MapClusterPt x atTop u := by
  by_contra hn
  let C := {U : Set X | IsOpen U ∧ ∀ n, u n ∈ U → v n ∉ U}
  have hc : MetricOpenCover univ C := by
    refine ⟨fun _ hU => hU.1, fun x _ => ?_⟩
    have htail : ∃ N, x ∉ closure (u '' Ici N) := by
      by_contra ht
      exact hn ⟨x, mapClusterPt_atTop_iff_forall_mem_closure.mpr fun i =>
        not_not.mp fun hm => ht ⟨i, hm⟩⟩
    obtain ⟨N, hN⟩ := htail
    let d := fun n => dist (u n) (v n)
    obtain ⟨i, _, hi⟩ := Set.exists_min_image (Iic N) d (finite_le_nat N)
      ⟨N, mem_Iic.mpr le_rfl⟩
    let U := (closure (u '' Ici N))ᶜ ∩ Metric.ball x (d i / 2)
    refine mem_sUnion.mpr ⟨U, ⟨isClosed_closure.isOpen_compl.inter Metric.isOpen_ball, ?_⟩,
      hN, Metric.mem_ball_self (half_pos (dist_pos.mpr (hne i)))⟩
    intro n hu hv
    rcases le_total N n with hle | hle
    · exact hu.1 (subset_closure (mem_image_of_mem u (mem_Ici.mpr hle)))
    · have hmin : d i ≤ dist (u n) (v n) := hi n (mem_Iic.mpr hle)
      linarith only [hmin, Metric.mem_ball.mp hu.2, Metric.mem_ball.mp hv.2,
        dist_triangle_right (u n) (v n) x]
  obtain ⟨L, hL, hpair⟩ := h C hc
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hL
  obtain ⟨U, hU, hu, hv⟩ := hpair _ (mem_univ _) _ (mem_univ _) ((hd n).trans hn')
  exact hU.2 n hu hv

private theorem compactNonisolatedCore (h : MetricLebesgueProperty (Set.univ : Set X)) :
    IsCompact {x : X | ¬ IsOpen ({x} : Set X)} := by
  let K := {x : X | ¬ IsOpen ({x} : Set X)}
  have hclosed : IsClosed K := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have ho : IsOpen ({x} : Set X) := not_not.mp hx
    exact mem_of_superset (ho.mem_nhds (mem_singleton x)) (singleton_subset_iff.mpr hx)
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  have near (n : ℕ) : ∃ y, u n ≠ y ∧ dist (u n) y < unitFraction13 n := by
    by_contra hn
    apply hu n
    apply Metric.isOpen_iff.mpr
    intro x hx
    have he : x = u n := mem_singleton_iff.mp hx
    subst x
    refine ⟨unitFraction13 n, by unfold unitFraction13; positivity, fun y hy => ?_⟩
    exact mem_singleton_iff.mpr (by
      by_contra hne
      exact hn ⟨y, Ne.symm hne, Metric.mem_ball'.mp hy⟩)
  choose v hne hd using near
  obtain ⟨x, hx⟩ := clusterOfShrinkingPairs h u v hne hd
  exact ⟨x, hclosed.mem_of_mapClusterPt hx (Eventually.of_forall hu), hx.tendsto_subseq⟩

theorem note_362_corrected :
    MetricLebesgueProperty (Set.univ : Set X) ↔
      ∃ K : Set X, IsCompact K ∧ ∀ O : Set X, IsOpen O → K ⊆ O →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∉ O, ∀ y, dist x y < δ → x = y := by
  constructor
  · intro h
    refine ⟨_, compactNonisolatedCore h, fun O ho hO => ?_⟩
    by_contra hn
    have bad (n : ℕ) : ∃ x ∈ Oᶜ, ∃ y, x ≠ y ∧ dist x y < unitFraction13 n := by
      by_contra hb
      refine hn ⟨unitFraction13 n, by unfold unitFraction13; positivity,
        fun x hx y hxy => ?_⟩
      exact not_not.mp fun hne => hb ⟨x, hx, y, hne, hxy⟩
    choose u hu v hne hd using bad
    obtain ⟨z, hz⟩ := clusterOfShrinkingPairs h u v hne hd
    have hout := ho.isClosed_compl.mem_of_mapClusterPt hz (Eventually.of_forall hu)
    have hiso : IsOpen ({z} : Set X) := not_not.mp fun hnz => hout (hO hnz)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hiso z (mem_singleton z)
    obtain ⟨φ, hφ, ht⟩ := hz.tendsto_subseq
    have hsmall := (unitFraction13_tendsto.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hε)
    obtain ⟨n, hun, hsn⟩ :=
      ((ht.eventually (hiso.eventually_mem (mem_singleton z))).and hsmall).exists
    have he : u (φ n) = z := mem_singleton_iff.mp hun
    have hv : v (φ n) ∈ Metric.ball z ε := by
      apply Metric.mem_ball'.mpr
      rw [← he]
      exact (hd _).trans hsn
    exact hne _ (he.trans (mem_singleton_iff.mp (hball hv)).symm)
  · rintro ⟨K, hk, hsep⟩ C hc
    obtain ⟨r, hr, hball⟩ := lebesgue_number_lemma_of_metric_sUnion hk hc.1
      ((subset_univ K).trans hc.2)
    let O := ⋃ z ∈ K, Metric.ball z (r / 2)
    have ho : IsOpen O := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hO : K ⊆ O :=
      fun z hz => mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (half_pos hr)⟩
    obtain ⟨δ, hδ, hs⟩ := hsep O ho hO
    refine ⟨min δ (r / 2), lt_min hδ (half_pos hr), fun x _ y _ hxy => ?_⟩
    by_cases hx : x ∈ O
    · obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx
      obtain ⟨U, hu, hU⟩ := hball z hz
      have hdist := Metric.mem_ball.mp hxz
      have hyz : dist y z < r := by
        linarith only [dist_triangle_left y z x, hdist, (lt_min_iff.mp hxy).2]
      exact ⟨U, hu, hU (Metric.mem_ball.mpr (hdist.trans (half_lt_self hr))),
        hU (Metric.mem_ball.mpr hyz)⟩
    · have he := hs x hx y (lt_min_iff.mp hxy).1
      subst y
      obtain ⟨U, hu, hxU⟩ := mem_sUnion.mp (hc.2 (mem_univ x))
      exact ⟨U, hu, hxU, hxU⟩

abbrev LebesguePropertyIffUniformIsolationAwayFromCompactCore := @note_362_corrected

theorem note_362_forward (h : MetricLebesgueProperty (Set.univ : Set X)) :
    ∃ K D : Set X, IsCompact K ∧ IsDiscrete D ∧ K ∪ D = univ := by
  refine ⟨{x : X | ¬ IsOpen ({x} : Set X)}, {x : X | IsOpen ({x} : Set X)},
    compactNonisolatedCore h, ?_, ?_⟩
  · refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx => ?_
    exact ⟨{x}, hx, inter_eq_left.mpr (singleton_subset_iff.mpr hx)⟩
  · exact compl_union_self {x : X | IsOpen ({x} : Set X)}

abbrev LebesguePropertyImpliesCompactPlusDiscrete := @note_362_forward

end Bruckner.ElementaryRealAnalysis.Chapter13
