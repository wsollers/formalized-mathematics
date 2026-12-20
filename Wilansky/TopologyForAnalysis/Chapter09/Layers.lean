import Wilansky.TopologyForAnalysis.Chapter09.Isolated
import Mathlib.Logic.Equiv.Option

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology Filter Chapter02

-- In the third type each row is infinite; neighborhoods of the vertex
-- must contain all but finitely many whole rows.
def LayerFan := Option (ℕ × ℕ)
private def vertex : LayerFan := none
private def row (n k : ℕ) : LayerFan := some (n,k)

private def height : LayerFan → ℝ
  | none => 0
  | some (n,_) => reciprocal n

private theorem heightNonneg (x : LayerFan) : 0 ≤ height x := by
  rcases x with _ | ⟨n,k⟩
  · exact le_rfl
  · exact (reciprocalPositive n).le

open Classical in
instance fanMetric : MetricSpace LayerFan where
  dist x y := if x = y then 0 else max (height x) (height y)
  dist_self x := if_pos rfl
  dist_comm x y := by simp [eq_comm, max_comm]
  dist_triangle x y z := by
    by_cases first : x = y
    · subst y; simp
    by_cases second : y = z
    · subst z; simp
    have left := (heightNonneg x).trans (le_max_left (height x) (height y))
    have right := (heightNonneg z).trans (le_max_right (height y) (height z))
    rw [if_neg first, if_neg second]
    split
    · exact add_nonneg left right
    · exact max_le ((le_max_left ..).trans (le_add_of_nonneg_right right))
        ((le_max_right ..).trans (le_add_of_nonneg_left left))
  eq_of_dist_eq_zero := by
    intro x y equal
    by_contra different
    rw [if_neg different] at equal
    rcases x with _ | ⟨n,k⟩
    · rcases y with _ | ⟨m,j⟩
      · exact different rfl
      · exact (reciprocalPositive m).not_ge ((le_max_right ..).trans equal.le)
    · exact (reciprocalPositive n).not_ge ((le_max_left ..).trans equal.le)

private theorem rowDistance (n k : ℕ) : dist (row n k) vertex = reciprocal n := by
  classical
  change (if row n k = vertex then 0 else max (reciprocal n) 0) = _
  exact (if_neg (by simp [row, vertex])).trans (max_eq_left (reciprocalPositive n).le)

private theorem rowOpen (n k : ℕ) : IsOpen {row n k} := by
  classical
  apply Metric.isOpen_singleton_iff.mpr
  refine ⟨reciprocal n, reciprocalPositive n, fun y close => ?_⟩
  by_contra different
  change (if y = row n k then 0 else max (height y) (reciprocal n)) < _ at close
  rw [if_neg different] at close
  exact close.not_ge (le_max_right ..)

private theorem fanOpen (U : Set LayerFan) :
    IsOpen U ↔ (vertex ∈ U → ∃ N : ℕ, ∀ n ≥ N, ∀ k, row n k ∈ U) := by
  constructor
  · intro opened center
    obtain ⟨r, pos, inside⟩ := Metric.isOpen_iff.mp opened _ center
    obtain ⟨N, small⟩ := smallReciprocal pos
    refine ⟨N, fun n later k => inside (Metric.mem_ball.mpr ?_)⟩
    rw [rowDistance]
    exact (reciprocalDecreases.antitone later).trans_lt small
  · intro tails
    apply isOpen_iff_mem_nhds.mpr
    rintro (_ | ⟨n,k⟩) member
    · obtain ⟨N, inside⟩ := tails member
      apply mem_of_superset (Metric.ball_mem_nhds vertex (reciprocalPositive N))
      rintro (_ | ⟨i,j⟩) close
      · exact member
      · change dist (row i j) vertex < reciprocal N at close
        rw [rowDistance] at close
        exact inside i (le_of_not_gt fun earlier => close.not_ge
          (reciprocalDecreases earlier).le) j
    · exact mem_of_superset ((rowOpen n k).mem_nhds rfl) (singleton_subset_iff.mpr member)

theorem problem_9_3_207_fan :
    Countable LayerFan ∧ Infinite LayerFan ∧ ¬ IsOpen {vertex} ∧
      (∀ y, y ≠ vertex → IsOpen {y}) ∧ ¬ LocallyCompactSpace LayerFan := by
  classical
  refine ⟨inferInstanceAs (Countable (Option (ℕ × ℕ))),
    inferInstanceAs (Infinite (Option (ℕ × ℕ))), ?_, ?_, ?_⟩
  · intro isolated
    obtain ⟨n, all⟩ := (fanOpen _).mp isolated rfl
    exact Option.some_ne_none _ (all n le_rfl 0)
  · rintro (_ | ⟨n,k⟩) different
    · exact (different rfl).elim
    · exact rowOpen n k
  · intro localCompact
    obtain ⟨K, compact, near⟩ := exists_compact_mem_nhds vertex
    obtain ⟨n, all⟩ := (fanOpen _).mp isOpen_interior (mem_interior_iff_mem_nhds.mpr near)
    have closed : IsClosed (range (row n)) := by
      apply isOpen_compl_iff.mp
      apply (fanOpen _).mpr
      refine fun _ => ⟨n+1, fun i later k ⟨j, same⟩ => ?_⟩
      have eq : n = i := congrArg Prod.fst (Option.some.inj same)
      omega
    have compactRow := compact.of_isClosed_subset closed (by
      rintro _ ⟨k, rfl⟩; exact interior_subset (all n le_rfl k))
    haveI : DiscreteTopology (↥(range (row n))) := by
      apply discreteTopology_iff_isOpen_singleton.mpr
      rintro ⟨_, k, rfl⟩
      simpa [Set.preimage, Subtype.ext_iff] using
        (rowOpen n k).preimage (continuous_subtype_val (p := fun z => z ∈ range (row n)))
    haveI := isCompact_iff_compactSpace.mp compactRow
    haveI : Finite (↥(range (row n))) := finite_univ_iff.mp
      (isCompact_iff_finite.mp isCompact_univ)
    exact (infinite_range_of_injective (show Function.Injective (row n) from
      fun _ _ same => congrArg Prod.snd (Option.some.inj same))) (toFinite _)
abbrev CountableSingleLimitWithoutCompactNeighborhood := problem_9_3_207_fan

variable {X : Type*} [MetricSpace X] {x : X}

private theorem infiniteLayer (bad : ∀ K ∈ 𝓝 x, ¬ IsCompact K)
    {U : Set X} (near : U ∈ 𝓝 x) (n : ℕ) :
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ V ⊆ Metric.ball x (reciprocal n) ∧ (U \ V).Infinite := by
  by_contra impossible
  have limit : Tendsto (Subtype.val : U → X) cofinite (𝓝 x) := by
    intro W around
    let V := U ∩ Metric.ball x (reciprocal n) ∩ W
    have finite : (U \ V).Finite := by
      by_contra infinite
      exact impossible ⟨V, inter_mem (inter_mem near
        (Metric.ball_mem_nhds _ (reciprocalPositive _))) around,
        inter_subset_left.trans inter_subset_left, inter_subset_left.trans inter_subset_right, infinite⟩
    apply (finite.preimage (f := (Subtype.val : U → X)) Subtype.val_injective.injOn).subset
    exact fun y outside => ⟨y.property, fun member => outside member.2⟩
  have compact := limit.isCompact_insert_range_of_cofinite
  rw [Subtype.range_coe, insert_eq_of_mem (mem_of_mem_nhds near)] at compact
  exact bad U near compact

theorem problem_9_3_207_nonlocal [Countable X] (others : ∀ y, y ≠ x → IsOpen {y})
    (nonlocal : ¬ LocallyCompactSpace X) : Nonempty (LayerFan ≃ₜ X) := by
  classical
  have bad : ∀ K ∈ 𝓝 x, ¬ IsCompact K := by
    intro K around compact
    haveI : WeaklyLocallyCompactSpace X := by
      constructor
      intro y
      by_cases same : y = x
      · subst y; exact ⟨K, compact, around⟩
      exact ⟨{y}, isCompact_singleton, (others y same).mem_nhds rfl⟩
    exact nonlocal inferInstance
  let Near := {U : Set X // U ∈ 𝓝 x}
  let shrink (n : ℕ) (U : Near) := infiniteLayer bad U.property n
  let tower : ℕ → Near := Nat.rec (motive := fun _ => Near) ⟨univ, univ_mem⟩
    (fun n U => ⟨(shrink n U).choose, (shrink n U).choose_spec.1⟩)
  let U (n : ℕ) := (tower n).val
  have decreases : Antitone U :=
    antitone_nat_of_succ_le fun n => (shrink n (tower n)).choose_spec.2.1
  have small (n : ℕ) : U (n+1) ⊆ Metric.ball x (reciprocal n) :=
    (shrink n (tower n)).choose_spec.2.2.1
  have layers (n : ℕ) : (U n \ U (n+1)).Infinite :=
    (shrink n (tower n)).choose_spec.2.2.2
  let D := {y : X // y ≠ x}
  have exits (y : D) : ∃ n, y.val ∉ U (n+1) := by
    obtain ⟨n, earlier⟩ := smallReciprocal (dist_pos.mpr y.property)
    exact ⟨n, fun inside => earlier.not_ge (Metric.mem_ball.mp (small n inside)).le⟩
  let rank (y : D) := Nat.find (exits y)
  have level (y : D) (n : ℕ) : y.val ∈ U n ↔ n ≤ rank y := by
    constructor
    · intro member
      exact le_of_not_gt fun before => Nat.find_spec (exits y)
        (decreases (Nat.succ_le_of_lt before) member)
    · intro order
      cases n with
      | zero => exact mem_univ _
      | succ n => exact not_not.mp (Nat.find_min (exits y) (Nat.lt_of_succ_le order))
  have rows (n : ℕ) : Infinite {y : D // rank y = n} := by
    let A := U n \ U (n+1)
    haveI : Infinite (↥A) := (layers n).to_subtype
    let point (z : A) : D := ⟨z.val, fun same => z.property.2
      (same.symm ▸ mem_of_mem_nhds (tower (n+1)).property)⟩
    have placed (z : A) : rank (point z) = n :=
      le_antisymm (Nat.find_min' (exits (point z)) z.property.2)
        ((level (point z) n).mp z.property.1)
    exact Infinite.of_injective (fun z : A => (⟨point z, placed z⟩ : {y : D // rank y = n}))
      fun _ _ eq => Subtype.ext (congrArg (fun y : {y : D // rank y = n} => y.val.val) eq)
  let enumerate (n : ℕ) : ℕ ≃ {y : D // rank y = n} :=
    Classical.choice (by haveI := rows n; infer_instance)
  let indexed : ℕ × ℕ ≃ D := (Equiv.sigmaEquivProd ℕ ℕ).symm.trans
    ((Equiv.sigmaCongrRight enumerate).trans (Equiv.sigmaFiberEquiv rank))
  let chart : LayerFan ≃ X := indexed.optionCongr.trans (Equiv.optionSubtypeNe x)
  have belongs (i k n : ℕ) : chart (row i k) ∈ U n ↔ n ≤ i := by
    change ((enumerate i k).val).val ∈ U n ↔ _
    rw [level, (enumerate i k).property]
  refine ⟨chart.toHomeomorph fun W => ?_⟩
  rw [fanOpen]
  constructor
  · intro tail
    apply isOpen_iff_mem_nhds.mpr
    intro y member
    by_cases same : y = x
    · subst y
      obtain ⟨N, inside⟩ := tail member
      apply mem_of_superset (tower N).property
      intro z selected
      obtain ⟨(_ | ⟨i,k⟩), rfl⟩ := chart.surjective z
      · exact member
      · exact inside i ((belongs i k N).mp selected) k
    exact mem_of_superset ((others _ same).mem_nhds rfl) (singleton_subset_iff.mpr member)
  · intro opened center
    obtain ⟨r, positive, inside⟩ := Metric.isOpen_iff.mp opened x center
    obtain ⟨n, close⟩ := smallReciprocal positive
    exact ⟨n+1, fun i later k => inside (Metric.ball_subset_ball close.le
      (small n ((belongs i k _).mpr later)))⟩
abbrev NonlocallyCompactSingleLimitClassification := @problem_9_3_207_nonlocal

theorem problem_9_3_207 [Countable X] (limit : ¬ IsOpen {x})
    (others : ∀ y, y ≠ x → IsOpen {y}) :
    Nonempty (X ≃ₜ OnePoint ℕ) ∨ Nonempty (X ≃ₜ OnePoint ℕ ⊕ ℕ) ∨
      Nonempty (X ≃ₜ LayerFan) := by
  by_cases compact : CompactSpace X
  · exact .inl (problem_9_3_107 limit others)
  by_cases localCompact : LocallyCompactSpace X
  · exact .inr (.inl (problem_9_3_108 compact limit others))
  obtain ⟨chart⟩ := problem_9_3_207_nonlocal others localCompact
  exact .inr (.inr ⟨chart.symm⟩)
abbrev ThreeCountableSingleLimitTypes := @problem_9_3_207

end Wilansky.TopologyForAnalysis.Chapter09
