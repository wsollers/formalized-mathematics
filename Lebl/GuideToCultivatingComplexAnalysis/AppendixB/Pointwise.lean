import Lebl.GuideToCultivatingComplexAnalysis.AppendixB.Uniform
import Mathlib.Topology.NatEmbedding

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.AppendixB
open Set Filter Metric Lebl.BasicAnalysis1.Chapter06
open scoped Topology

abbrev p268_l31 := @FirstCountableTopology
abbrev CountableLocalBases := @p268_l31

theorem p268_l33 {X : Type*} [MetricSpace X] (x : X) :
    (𝓝 x).HasBasis (fun _ => True) (fun n : ℕ => ball x (1 / (↑n + 1))) :=
  Metric.nhds_basis_ball_inv_nat_succ
abbrev ReciprocalBallBasis := @p268_l33

variable {X : Type*}

-- The filter is on the ambient functions, so it can also be the image of
-- a zero-neighborhood filter under inclusion of a class of functions.
def DetectsAtZero (P : (X → ℝ) → Prop) (L : Filter (X → ℝ)) :=
  ∀ u : ℕ → X → ℝ, (∀ n, P (u n)) →
    (Tendsto u atTop L ↔ PW u (fun _ => 0) univ)

private theorem noBasis [Uncountable X] {P : (X → ℝ) → Prop}
    (peaks : ∀ s : Set X, s.Infinite → ∃ u : ℕ → X → ℝ,
      (∀ n, P (u n) ∧ ∃ x ∈ s, u n x = 1) ∧ PW u (fun _ => 0) univ)
    (L : Filter (X → ℝ)) [L.IsCountablyGenerated] : ¬DetectsAtZero P L := by
  classical
  intro h
  obtain ⟨V,b⟩ := L.exists_antitone_basis
  let s := fun n => {x : X | ∀ f ∈ V n, P f → f x ≠ 1}
  have fin (n : ℕ) : (s n).Finite := by
    by_contra k
    obtain ⟨u,w,t⟩ := peaks _ k
    obtain ⟨m,hm⟩ := ((h u (fun m => (w m).1)).mpr t).eventually
      (show ∀ᶠ f in L, f ∈ V n from b.mem n) |>.exists
    obtain ⟨x,hx,e⟩ := (w m).2
    exact hx _ hm (w m).1 e
  have cover : univ ⊆ ⋃ n, s n := by
    intro x _
    by_contra k
    have w (n : ℕ) : ∃ f ∈ V n, P f ∧ f x = 1 := by
      have d : x ∉ s n := fun t => k (mem_iUnion.mpr ⟨n,t⟩)
      change ¬∀ f ∈ V n, P f → f x ≠ 1 at d
      push_neg at d
      exact d
    choose u hu e using w
    have t : Tendsto u atTop L := by
      intro A hA
      obtain ⟨N,t⟩ := b.mem_iff.mp hA
      exact eventually_atTop.2 ⟨N,fun n hn => t (b.antitone hn (hu n))⟩
    have z := (h u (fun n => (e n).1)).mp t x (mem_univ _)
    have o : Tendsto (fun n => u n x) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => (e n).2.symm)
    exact one_ne_zero (tendsto_nhds_unique o z)
  exact not_countable (α := X)
    (countable_univ_iff.mp ((countable_iUnion fun n => (fin n).countable).mono cover))

theorem remark_B_1_6 [Uncountable X] {P : (X → ℝ) → Prop}
    (inc : ∀ f, Bound univ f → P f)
    (L : Filter (X → ℝ)) [L.IsCountablyGenerated] : ¬DetectsAtZero P L := by
  classical
  refine noBasis ?_ L
  intro s i
  let a := Set.Infinite.natEmbedding s i
  let u := fun n (x : X) => if x = (a n).val then (1:ℝ) else 0
  refine ⟨u,fun n => ⟨inc _ ⟨1,fun x _ => by unfold u; split <;> norm_num⟩,
    (a n).val,(a n).property,by simp [u]⟩,fun x _ => ?_⟩
  have z : Tendsto (fun n => (a n).val) atTop cofinite := by
    simpa [Nat.cofinite_eq_atTop] using!
      (Subtype.val_injective.comp a.injective).tendsto_cofinite
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [z.eventually (show ∀ᶠ y in cofinite, y ≠ x from
    (finite_singleton x).compl_mem_cofinite)] with n hn
  simp [u,Ne.symm hn]
abbrev NoCountablePointwiseTestEvenForBoundedMaps := @remark_B_1_6

theorem p268_l30_corrected [MetricSpace X] [Uncountable X] {P : (X → ℝ) → Prop}
    (inc : ∀ f, Continuous f → Bound univ f → P f)
    (L : Filter (X → ℝ)) [L.IsCountablyGenerated] : ¬DetectsAtZero P L := by
  classical
  refine noBasis ?_ L
  intro s i
  letI : Infinite s := i.to_subtype
  obtain ⟨U,j,o,d⟩ := exists_seq_infinite_isOpen_pairwise_disjoint s
  choose a ha using fun n => (j n).nonempty
  choose r hr sub using fun n => Metric.isOpen_iff.mp (o n) _ (ha n)
  let u := fun n (x : X) => max 0 (1-2*dist x (a n).val/r n)
  have near (n : ℕ) {x : X} (h : u n x ≠ 0) : 2*dist x (a n).val < r n := by
    by_contra! e
    exact h (max_eq_left (sub_nonpos.mpr ((le_div_iff₀ (hr n)).mpr (by simpa using e))))
  refine ⟨u,fun n => ⟨inc _ (by unfold u; fun_prop) ⟨1,fun x _ => ?_⟩,
    (a n).val,(a n).property,by simp [u]⟩,fun x _ => ?_⟩
  · rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (div_nonneg (by positivity) (hr n).le))
  refine tendsto_const_nhds.congr' ?_
  by_cases k : ∃ n, u n x ≠ 0
  · obtain ⟨n,hn⟩ := k
    filter_upwards [eventually_gt_atTop n] with m hm
    by_contra w
    have e : dist (a n) (a m) < max (r n) (r m) := by
      change dist (a n).val (a m).val < _
      linarith [dist_triangle_left (a n).val (a m).val x,dist_comm (a n).val x,
        dist_comm (a m).val x,near n hn,near m (Ne.symm w),
        le_max_left (r n) (r m),le_max_right (r n) (r m)]
    rcases lt_max_iff.mp e with e|e
    · exact Set.disjoint_left.mp (d hm.ne) (sub n (by rw [mem_ball,dist_comm]; exact e)) (ha m)
    exact Set.disjoint_left.mp (d hm.ne) (ha n) (sub m e)
  push_neg at k
  exact Eventually.of_forall fun n => (k n).symm
abbrev NoCountablePointwiseTestEvenForContinuousMaps := @p268_l30_corrected

theorem p268_l30_counterexample [TopologicalSpace X] [IndiscreteTopology X] [Uncountable X]
    (a : X) : (∀ f : X → ℝ, Continuous f → Bound univ f) ∧
      Function.Injective (fun f : C(X,ℝ) => f a) ∧
      ∀ (u : ℕ → C(X,ℝ)) (v : C(X,ℝ)),
        Tendsto (fun n => u n a) atTop (𝓝 (v a)) ↔ PW (fun n => u n) v univ := by
  have eq (f : X → ℝ) (c : Continuous f) (x : X) : f x = f a := by
    have t := c.tendsto x
    rw [IndiscreteTopology.nhds_eq,← IndiscreteTopology.nhds_eq a] at t
    exact tendsto_nhds_unique t (c.tendsto a)
  refine ⟨fun f c => ⟨|f a|,fun x _ => (congrArg abs (eq f c x)).le⟩,?_,?_⟩
  · intro f g h
    ext x
    exact (eq f f.continuous x).trans (h.trans (eq g g.continuous x).symm)
  intro u v
  refine ⟨fun t x _ => ?_,fun k => k a (mem_univ _)⟩
  change Tendsto (fun n => u n x) atTop (𝓝 (v x))
  simp_rw [eq v v.continuous x,fun n => eq (u n) (u n).continuous x]
  exact t
abbrev IndiscreteMapsMetrizeByEvaluation := @p268_l30_counterexample

end Lebl.GuideToCultivatingComplexAnalysis.AppendixB
