import Bruckner.ElementaryRealAnalysis.Chapter13.SetsExercises
import Bruckner.ElementaryRealAnalysis.Chapter13.SetsExercisesFunctions
import Bruckner.ElementaryRealAnalysis.Chapter13.SetsExercisesSequences
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricSets
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Data.Set.Card

/-! §13.5, Exercise 21. The three answers in each case refer to the stated
ambient space. Part (e) is proved alongside the sup-norm sequence exercises. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Filter Set Topology TopologicalSpace
open scoped ENNReal

theorem exercise_13_5_21_def_a {X : Type*} [MetricSpace X] (A : Set X) :
    IsNowhereDense A ↔ ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ y : X, ∃ δ : ℝ, 0 < δ ∧
      Metric.ball y δ ⊆ Metric.ball x ε ∧ Metric.ball y δ ∩ A = ∅ :=
  p840_l07 A

abbrev NowhereDenseByDisjointSubballs := @exercise_13_5_21_def_a

abbrev exercise_13_5_21_def_b {X : Type*} [MetricSpace X] (A : Set X) := Preperfect A
abbrev DenseInItselfInMetricSpace := @exercise_13_5_21_def_b

abbrev exercise_13_5_21_def_c {X : Type*} [MetricSpace X] (A : Set X) := Perfect A
abbrev ClosedAndDenseInItself := @exercise_13_5_21_def_c

private theorem open_not_nowhere {X : Type*} [TopologicalSpace X] {S : Set X}
    (ho : IsOpen S) (hne : S.Nonempty) : ¬ IsNowhereDense S := by
  intro h
  exact (hne.mono (interior_maximal subset_closure ho)).ne_empty h

theorem exercise_13_5_21_a :
    ¬ IsNowhereDense (Ioo (0 : ℝ) 1) ∧ Preperfect (Ioo (0 : ℝ) 1) ∧
      ¬ Perfect (Ioo (0 : ℝ) 1) := by
  refine ⟨open_not_nowhere isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one), isOpen_Ioo.preperfect, ?_⟩
  intro h
  have h0 : (0 : ℝ) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩
  rw [h.closed.closure_eq] at h0
  exact lt_irrefl _ h0.1

abbrev OpenUnitIntervalInTheLine := exercise_13_5_21_a

theorem exercise_13_5_21_b :
    let U := (Set.univ : Set (Ioo (0 : ℝ) 1))
    ¬ IsNowhereDense U ∧ Preperfect U ∧ Perfect U := by
  letI : ConnectedSpace (Ioo (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Ioo zero_lt_one)
  letI : Nontrivial (Ioo (0 : ℝ) 1) := by
    refine ⟨⟨⟨1 / 3, by norm_num⟩, ⟨2 / 3, by norm_num⟩, fun e => ?_⟩⟩
    have he : (1 : ℝ) / 3 = 2 / 3 := congrArg Subtype.val e
    norm_num at he
  exact ⟨open_not_nowhere isOpen_univ univ_nonempty, PerfectSpace.univ_preperfect,
    PerfectSpace.univ_perfect _⟩

abbrev OpenUnitIntervalInItself := exercise_13_5_21_b

private theorem closed_linear_class {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (hc : IsClosed (S : Set E)) (hn : (S : Set E).Nontrivial)
    (hp : ∃ x : E, x ∉ S) :
    IsNowhereDense (S : Set E) ∧ Preperfect (S : Set E) ∧ Perfect (S : Set E) := by
  have h := S.convex.isPreconnected.preperfect_of_nontrivial hn
  refine ⟨hc.isNowhereDense_iff.mpr ?_, h, ⟨hc, h⟩⟩
  by_contra he
  haveI : NeBot (𝓝[{x : ℝ | IsUnit x}] 0) := by
    rw [show {x : ℝ | IsUnit x} = ({0} : Set ℝ)ᶜ by ext; simp [isUnit_iff_ne_zero]]
    infer_instance
  obtain ⟨x, hx⟩ := hp
  exact hx (Submodule.eq_top_iff'.mp (S.eq_top_of_nonempty_interior'
    (Set.nonempty_iff_ne_empty.mpr he)) x)

theorem exercise_13_5_21_c {a b : ℝ} (hab : a < b) :
    let A := {f : IntervalSupMaps a b | Continuous (fun t => f t)}
    IsNowhereDense A ∧ Preperfect A ∧ Perfect A := by
  let S : Submodule ℝ (IntervalSupMaps a b) :=
    { carrier := {f | Continuous (fun t => f t)}
      zero_mem' := continuous_const
      add_mem' := fun {_ _} hf hg => Continuous.add hf hg
      smul_mem' := fun c _ hf => Continuous.const_smul hf c }
  let x : Icc a b := ⟨a, le_rfl, hab.le⟩
  let y : Icc a b := ⟨b, hab.le, le_rfl⟩
  letI : Nontrivial (Icc a b) := ⟨⟨x, y, fun h => hab.ne (congrArg Subtype.val h)⟩⟩
  letI : ConnectedSpace (Icc a b) := Subtype.connectedSpace (isConnected_Icc hab.le)
  refine closed_linear_class S (exercise_13_5_12_a hab.le) ?_ ?_
  · let u : IntervalSupMaps a b :=
      (intervalBoundedEquiv a b).symm ⟨fun _ => 1, 1, fun _ => (abs_one : |(1 : ℝ)| = 1).le⟩
    refine ⟨0, S.zero_mem, u, continuous_const, fun h => ?_⟩
    exact zero_ne_one (show (0 : ℝ) = 1 from congrArg (fun f : IntervalSupMaps a b => f x) h)
  · classical
    let u : IntervalSupMaps a b := lp.single (E := fun _ : Icc a b => ℝ) ∞ x 1
    refine ⟨u, fun hu => ?_⟩
    change Continuous (fun t => u t) at hu
    have hx : 0 < u x := by
      unfold u
      rw [lp.single_apply_self]
      exact zero_lt_one
    have hs : ({x} : Set (Icc a b)) ∈ 𝓝 x := by
      refine mem_of_superset (hu.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hx)) ?_
      intro t ht
      change 0 < u t at ht
      by_contra ht'
      have he : t ≠ x := ht'
      unfold u at ht
      rw [lp.single_apply_ne _ _ _ he] at ht
      exact lt_irrefl _ ht
    exact infinite_of_mem_nhds x hs (Set.finite_singleton x)

abbrev ContinuousMapsNowhereDenseAndPerfect := @exercise_13_5_21_c

theorem exercise_13_5_21_d {a b : ℝ} (hab : a < b) :
    let A := {f : ContinuousIntervalMaps a b | ∀ x y, f x = f y}
    IsNowhereDense A ∧ Preperfect A ∧ Perfect A := by
  let S : Submodule ℝ (ContinuousIntervalMaps a b) :=
    { carrier := {f | ∀ x y, f x = f y}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {_ _} hf hg x y => congrArg₂ (· + ·) (hf x y) (hg x y)
      smul_mem' := fun c _ hf x y => congrArg (fun t : ℝ => c • t) (hf x y) }
  let x : Icc a b := ⟨a, le_rfl, hab.le⟩
  let y : Icc a b := ⟨b, hab.le, le_rfl⟩
  refine closed_linear_class S ?_ ?_ ?_
  · change IsClosed {f : ContinuousIntervalMaps a b | ∀ x y, f x = f y}
    simp_rw [Set.setOf_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun u =>
      isClosed_eq (continuous_eval_const t) (continuous_eval_const u)
  · let u : ContinuousIntervalMaps a b := ⟨fun _ => 1, continuous_const⟩
    refine ⟨0, S.zero_mem, u, fun _ _ => rfl, fun h => ?_⟩
    exact zero_ne_one (show (0 : ℝ) = 1 from congrArg (fun f : ContinuousIntervalMaps a b => f x) h)
  · exact ⟨⟨Subtype.val, continuous_subtype_val⟩, fun h => hab.ne (h x y)⟩

abbrev ConstantGraphsNowhereDenseAndPerfect := @exercise_13_5_21_d

theorem exercise_13_5_21_f :
    let A := {x : Rn 2 | x 0 ^ 2 + x 1 ^ 2 = 1}
    IsNowhereDense A ∧ Preperfect A ∧ Perfect A := by
  have he : {x : Rn 2 | x 0 ^ 2 + x 1 ^ 2 = 1} = Metric.sphere (0 : Rn 2) 1 :=
    Set.ext fun x => (exercise_13_5_17_two x).symm
  have hr : 1 < Module.rank ℝ (Rn 2) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Rn, Chapter11.p666_l15])
  have hn : (Metric.sphere (0 : Rn 2) 1).Nontrivial := by
    let x : Rn 2 := WithLp.toLp 2 ![1, 0]
    let y : Rn 2 := WithLp.toLp 2 ![0, 1]
    refine ⟨x, (exercise_13_5_17_two x).mpr ?_, y, (exercise_13_5_17_two y).mpr ?_, fun h => ?_⟩
    · change (1 : ℝ) ^ 2 + 0 ^ 2 = 1
      norm_num
    · change (0 : ℝ) ^ 2 + 1 ^ 2 = 1
      norm_num
    · exact one_ne_zero (show (1 : ℝ) = 0 from congrArg (fun z : Rn 2 => z 0) h)
  have hp := (isPreconnected_sphere hr (0 : Rn 2) 1).preperfect_of_nontrivial hn
  dsimp only
  rw [he]
  exact ⟨Metric.isClosed_sphere.isNowhereDense_iff.mpr (interior_sphere _ one_ne_zero),
    hp, ⟨Metric.isClosed_sphere, hp⟩⟩

abbrev PlanarCircleNowhereDenseAndPerfect := exercise_13_5_21_f

/- Nonempty compact and nonempty closed subsets coincide in the compact
interval. `Metric.NonemptyCompacts.dist_eq` identifies the Hausdorff metric. -/
abbrev UnitHyperspace := NonemptyCompacts (Icc (0 : ℝ) 1)

def AtMostPoints (k : ℕ) : Set UnitHyperspace :=
  {K | (K : Set (Icc (0 : ℝ) 1)).Finite ∧ (K : Set (Icc (0 : ℝ) 1)).ncard ≤ k}

private def listImage (k : ℕ) (f : Fin (k + 1) → Icc (0 : ℝ) 1) : UnitHyperspace :=
  ⟨⟨range f, (finite_range f).isCompact⟩, range_nonempty f⟩

private theorem listImage_continuous (k : ℕ) : Continuous (listImage k) := by
  letI := TopologicalSpace.vietoris (α := Icc (0 : ℝ) 1)
  apply (NonemptyCompacts.isEmbedding_coe (α := Icc (0 : ℝ) 1)).continuous_iff.mpr
  exact TopologicalSpace.vietoris.continuous_range_of_finite

private theorem points_range (k : ℕ) : AtMostPoints (k + 1) = range (listImage k) := by
  classical
  ext K
  constructor
  · rintro ⟨hf, hc⟩
    letI : Fintype (K : Set (Icc (0 : ℝ) 1)) := hf.fintype
    have hk : Fintype.card (K : Set (Icc (0 : ℝ) 1)) ≤ Fintype.card (Fin (k + 1)) := by
      rw [Set.fintypeCard_eq_ncard, Fintype.card_fin]
      exact hc
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hk
    letI : Nonempty (K : Set (Icc (0 : ℝ) 1)) := K.nonempty.to_subtype
    let f (i : Fin (k + 1)) := (Function.invFun e i).val
    refine ⟨f, NonemptyCompacts.ext ?_⟩
    change range f = (K : Set (Icc (0 : ℝ) 1))
    refine Subset.antisymm (range_subset_iff.mpr fun i => (Function.invFun e i).property) ?_
    intro x hx
    refine ⟨e ⟨x, hx⟩, ?_⟩
    unfold f
    rw [Function.leftInverse_invFun e.injective ⟨x, hx⟩]
  · rintro ⟨f, rfl⟩
    refine ⟨finite_range f, ?_⟩
    change (range f).ncard ≤ k + 1
    simpa [Nat.card_eq_fintype_card] using
      (Set.ncard_image_le (f := f) (s := univ) (finite_univ))

private theorem points_preperfect (k : ℕ) : Preperfect (AtMostPoints (k + 1)) := by
  letI : ConnectedSpace (Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  rw [points_range]
  apply (isPreconnected_range (listImage_continuous k)).preperfect_of_nontrivial
  let x : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  let y : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  refine ⟨listImage k (fun _ => x), mem_range_self _, listImage k (fun _ => y),
    mem_range_self _, fun h => ?_⟩
  have hx : x ∈ listImage k (fun _ => x) := ⟨0, rfl⟩
  rw [h] at hx
  obtain ⟨_, he⟩ := hx
  exact one_ne_zero (show (1 : ℝ) = 0 from congrArg Subtype.val he)

private theorem infinite_neighbor (K : UnitHyperspace) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : UnitHyperspace, (L : Set (Icc (0 : ℝ) 1)).Infinite ∧ dist L K < ε := by
  letI : ConnectedSpace (Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  letI : Nontrivial (Icc (0 : ℝ) 1) :=
    ⟨⟨⟨0, le_rfl, zero_le_one⟩, ⟨1, zero_le_one, le_rfl⟩,
        fun he => zero_ne_one (show (0 : ℝ) = 1 from congrArg Subtype.val he)⟩⟩
  obtain ⟨x, hx⟩ := K.nonempty
  let s := Metric.closedBall x (ε / 2)
  let L : UnitHyperspace :=
    ⟨⟨(K : Set (Icc (0 : ℝ) 1)) ∪ s, K.isCompact.union Metric.isClosed_closedBall.isCompact⟩,
      ⟨x, Or.inl hx⟩⟩
  have hs : s.Infinite := infinite_of_mem_nhds x (Metric.closedBall_mem_nhds _ (half_pos hε))
  refine ⟨L, hs.mono (fun _ h => Or.inr h), ?_⟩
  rw [Metric.NonemptyCompacts.dist_eq]
  refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le ?_ ?_)
    (half_lt_self hε)
  · rintro y (hy | hy)
    · exact ⟨y, hy, (dist_self _).trans_le (half_pos hε).le⟩
    · exact ⟨x, hx, Metric.mem_closedBall.mp hy⟩
  · exact fun y hy => ⟨y, Or.inl hy, (dist_self _).trans_le (half_pos hε).le⟩

theorem exercise_13_5_21_g (k : ℕ) :
    IsNowhereDense (AtMostPoints (k + 1)) ∧ Preperfect (AtMostPoints (k + 1)) ∧
      Perfect (AtMostPoints (k + 1)) := by
  have hc : IsClosed (AtMostPoints (k + 1)) := by
    rw [points_range]
    exact (isCompact_range (listImage_continuous k)).isClosed
  refine ⟨hc.isNowhereDense_iff.mpr ?_, points_preperfect k, ⟨hc, points_preperfect k⟩⟩
  refine Set.eq_empty_iff_forall_notMem.mpr fun K hK => ?_
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hK)
  obtain ⟨L, hL, hd⟩ := infinite_neighbor K hε
  exact hL (hsub (Metric.mem_ball.mpr hd)).1

abbrev BoundedCardinalityHyperspaceNowhereDenseAndPerfect := exercise_13_5_21_g

theorem exercise_13_5_21_h :
    let A := ⋃ k : ℕ, AtMostPoints (k + 1)
    Dense A ∧ ¬ IsNowhereDense A ∧ Preperfect A ∧ ¬ Perfect A := by
  letI : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  let A := ⋃ k : ℕ, AtMostPoints (k + 1)
  have he : A = {K : UnitHyperspace | (K : Set (Icc (0 : ℝ) 1)).Finite} := by
    ext K
    constructor
    · intro h
      obtain ⟨k, hk⟩ := mem_iUnion.mp h
      exact hk.1
    · intro hf
      exact mem_iUnion.mpr ⟨(K : Set (Icc (0 : ℝ) 1)).ncard, hf, Nat.le_succ _⟩
  have hd : Dense A := by
    rw [he]
    exact NonemptyCompacts.dense_setOf_finite
  refine ⟨hd, ?_, ?_, ?_⟩
  · intro h
    change interior (closure A) = ∅ at h
    rw [hd.closure_eq, interior_univ] at h
    exact univ_nonempty.ne_empty h
  · intro K hK
    obtain ⟨k, hk⟩ := mem_iUnion.mp hK
    exact (points_preperfect k K hk).mono (principal_mono.mpr (subset_iUnion (fun n => AtMostPoints (n + 1)) k))
  · intro hp
    obtain ⟨L, hL, _⟩ := infinite_neighbor (⊤ : UnitHyperspace) zero_lt_one
    have hm := hd L
    rw [hp.closed.closure_eq] at hm
    change L ∈ A at hm
    rw [he] at hm
    exact hL hm

abbrev AllFiniteMembersDenseAndPreperfectButNotPerfect := exercise_13_5_21_h

end Bruckner.ElementaryRealAnalysis.Chapter13
