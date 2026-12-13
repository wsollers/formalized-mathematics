import Bruckner.ElementaryRealAnalysis.Chapter04.PointExamples
import Mathlib.Data.Finite.Prod
import Mathlib.Tactic.Choose
import Mathlib.Topology.Order.Compact

/-! §4.7, Exercises 1–7. Relative sets are pulled back along the subtype inclusion.
In the sequences below, index zero denotes the first term. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

noncomputable section

abbrev exercise_4_7_1_definition (E : Set ℝ) := Preperfect E

abbrev DenseInItself := exercise_4_7_1_definition

theorem exercise_4_7_1 (E : Set ℝ) :
    (Preperfect E ↔ E ⊆ derivedSet E) ∧
    (Preperfect E ↔ Perfect (closure E)) ∧
    (Preperfect E → ∀ G : Set ℝ, IsOpen G → Preperfect (G ∩ E)) ∧
    Preperfect RationalPoints ∧ Preperfect (Ioo (0 : ℝ) 1) ∧ ¬ Preperfect CountingPoints := by
  refine ⟨preperfect_iff_subset_derivedSet, preperfect_iff_perfect_closure,
    fun h _ hG => h.open_inter hG, ?_, isOpen_Ioo.preperfect, ?_⟩
  · rw [preperfect_iff_subset_derivedSet, example_4_6_5]
    exact subset_univ _
  · intro h
    have h₁ := preperfect_iff_subset_derivedSet.mp h
      (show (1 : ℝ) ∈ CountingPoints from ⟨0, by simp⟩)
    rw [example_4_6_3] at h₁
    exact h₁

abbrev DenseInItselfFactsAndExamples := exercise_4_7_1

/- Approach each member of a dense sequence in `E` from the right. The sum
of the two indices controls the error, so only finitely many array entries
can lie in a sufficiently small neighborhood of a point outside `E`. -/
theorem exercise_4_7_2 {E : Set ℝ} (hE : IsClosed E) : ∃ S : Set ℝ, E = derivedSet S := by
  by_cases hne : E.Nonempty
  · letI : Nonempty E := hne.to_subtype
    obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
    let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have pos (n : ℕ) : 0 < d n := by unfold d; positivity
    have small {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ n ≥ N, d n < r := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      refine ⟨N, fun n hn => lt_of_le_of_lt ?_ hN⟩
      unfold d
      have h : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    let f (p : ℕ × ℕ) : ℝ := (u p.1 : ℝ) + d (p.1 + p.2)
    refine ⟨range f, Subset.antisymm ?_ ?_⟩
    · have hd : Dense (range u) := hu
      refine (Subtype.dense_iff.mp hd).trans (closure_minimal ?_ (isClosed_derivedSet _))
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      apply (p244_l18 _ _).mpr
      intro r hr
      obtain ⟨N, hN⟩ := small hr
      have hlt := hN (i + N) (Nat.le_add_left _ _)
      have hpos := pos (i + N)
      refine ⟨f (i, N), ⟨?_, mem_range_self _⟩, ?_⟩
      · change (u i : ℝ) + d (i + N) ∈ Ioo ((u i : ℝ) - r) ((u i : ℝ) + r)
        exact ⟨by linarith, by linarith⟩
      · exact (lt_add_of_pos_right (u i : ℝ) hpos).ne'
    · intro x hx
      by_contra hnot
      have hint : x ∈ interior Eᶜ := by rw [hE.isOpen_compl.interior_eq]; exact hnot
      obtain ⟨r, hr, hgap⟩ := (definition_4_1 Eᶜ x).mp hint
      obtain ⟨N, hN⟩ := small (half_pos hr)
      apply (definition_4_5 _ _).mp hx _ (half_pos hr)
      apply (((finite_lt_nat N).prod (finite_lt_nat N)).image f).subset
      rintro _ ⟨hy, p, rfl⟩
      have hsum : p.1 + p.2 < N := by
        apply lt_of_not_ge
        intro hge
        have hlt := hN _ hge
        have hpos := pos (p.1 + p.2)
        change (u p.1 : ℝ) + d (p.1 + p.2) ∈ Ioo (x - r / 2) (x + r / 2) at hy
        have hmem : (u p.1 : ℝ) ∈ Ioo (x - r) (x + r) :=
          ⟨by linarith [hy.1], by linarith [hy.2]⟩
        exact hgap hmem (u p.1).property
      exact ⟨p, ⟨lt_of_le_of_lt (Nat.le_add_right _ _) hsum,
        lt_of_le_of_lt (Nat.le_add_left _ _) hsum⟩, rfl⟩
  · exact ⟨E, Subset.antisymm (fun x hx => (hne ⟨x, hx⟩).elim)
      ((isClosed_iff_derivedSet_subset E).mp hE)⟩

abbrev EveryClosedRealSetIsADerivedSet := @exercise_4_7_2

/- A gap runs from the right endpoint of one interval to the left endpoint
of another. Shrinking the gap at each stage avoids the next interval, while
compactness keeps a point in all the resulting closed gaps. -/
theorem exercise_4_7_3 (a b : ℕ → ℝ)
    (hbounds : ∀ n, 0 ≤ a n ∧ a n ≤ b n ∧ b n ≤ 1)
    (hlen : ∀ n, b n - a n < 1)
    (hd : Pairwise fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) :
    (⋃ n, Icc (a n) (b n)) ≠ Icc (0 : ℝ) 1 := by
  intro heq
  have cover (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ∃ n, x ∈ Icc (a n) (b n) := by
    rw [← heq] at hx
    exact mem_iUnion.mp hx
  have hleft (i : ℕ) : 0 ≤ b i := (hbounds i).1.trans (hbounds i).2.1
  have hright (j : ℕ) : a j ≤ 1 := (hbounds j).2.1.trans (hbounds j).2.2
  obtain ⟨i₀, hi₀⟩ := cover 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨j₀, hj₀⟩ := cover 1 ⟨zero_le_one, le_rfl⟩
  have hstart : b i₀ < a j₀ := by
    have hne : i₀ ≠ j₀ := by
      intro h
      subst j₀
      linarith [hi₀.1, hj₀.2, hlen i₀]
    apply lt_of_not_ge
    intro h
    exact disjoint_left.mp (hd hne) ⟨hi₀.1.trans (hbounds j₀).1, h⟩
      (left_mem_Icc.mpr (hbounds j₀).2.1)
  let G := {p : ℕ × ℕ // b p.1 < a p.2}
  let J (g : G) := Icc (b g.val.1) (a g.val.2)
  have shrink (n : ℕ) (g : G) : ∃ g' : G, J g' ⊆ J g ∧ Disjoint (J g') (Icc (a n) (b n)) := by
    rcases g with ⟨⟨i, j⟩, hij⟩
    change b i < a j at hij
    by_cases hn : b i < a n
    · obtain ⟨p, hip, hp⟩ := exists_between (lt_min hij hn)
      obtain ⟨hpj, hpn⟩ := lt_min_iff.mp hp
      obtain ⟨k, hk⟩ := cover p ⟨(hleft i).trans hip.le, hpj.le.trans (hright j)⟩
      have hik : b i < a k := by
        have hne : i ≠ k := by
          intro h
          subst k
          exact hip.not_ge hk.2
        apply lt_of_not_ge
        intro h
        exact disjoint_left.mp (hd hne) (right_mem_Icc.mpr (hbounds i).2.1)
          ⟨h, hip.le.trans hk.2⟩
      refine ⟨⟨(i, k), hik⟩, Icc_subset_Icc le_rfl (hk.1.trans hpj.le), disjoint_left.mpr ?_⟩
      intro x hx hx'
      exact hpn.not_ge (hx'.1.trans (hx.2.trans hk.1))
    · have hni : b n ≤ b i := by
        apply le_of_not_gt
        intro h
        have hne : i ≠ n := by
          intro he
          subst n
          exact lt_irrefl _ h
        exact disjoint_left.mp (hd hne) (right_mem_Icc.mpr (hbounds i).2.1)
          ⟨le_of_not_gt hn, h.le⟩
      obtain ⟨p, hip, hpj⟩ := exists_between hij
      obtain ⟨k, hk⟩ := cover p ⟨(hleft i).trans hip.le, hpj.le.trans (hright j)⟩
      have hkj : b k < a j := by
        have hne : j ≠ k := by
          intro h
          subst k
          exact hpj.not_ge hk.1
        apply lt_of_not_ge
        intro h
        exact disjoint_left.mp (hd hne) (left_mem_Icc.mpr (hbounds j).2.1)
          ⟨hk.1.trans hpj.le, h⟩
      refine ⟨⟨(k, j), hkj⟩, Icc_subset_Icc (hip.le.trans hk.2) le_rfl, disjoint_left.mpr ?_⟩
      intro x hx hx'
      exact hip.not_ge (hk.2.trans (hx.1.trans (hx'.2.trans hni)))
  choose step hsub havoid using shrink
  let t : ℕ → G := Nat.rec (motive := fun _ => G) ⟨(i₀, j₀), hstart⟩ step
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => J (t n)) (fun n => hsub n (t n))
    (fun n => ⟨_, left_mem_Icc.mpr (t n).property.le⟩) isCompact_Icc (fun _ => isClosed_Icc)
  have hx₀ : x ∈ Icc (b i₀) (a j₀) := mem_iInter.mp hx 0
  obtain ⟨n, hn⟩ := cover x ⟨(hleft i₀).trans hx₀.1, hx₀.2.trans (hright j₀)⟩
  exact disjoint_left.mp (havoid n (t n)) (mem_iInter.mp hx (n + 1)) hn

abbrev NoDisjointShortClosedIntervalCover := exercise_4_7_3

theorem exercise_4_7_4_definition {A E : Set ℝ} (hEA : E ⊆ A) :
    (IsOpen ((Subtype.val : A → ℝ) ⁻¹' E) ↔ ∃ G, IsOpen G ∧ E = A ∩ G) ∧
    (IsClosed ((Subtype.val : A → ℝ) ⁻¹' E) ↔ ∃ F, IsClosed F ∧ E = A ∩ F) := by
  constructor
  · constructor
    · intro h
      obtain ⟨G, hG, he⟩ := h.image_val
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr hEA, inter_comm G A] at he
      exact ⟨G, hG, he⟩
    · rintro ⟨G, hG, he⟩
      rw [he, Subtype.preimage_coe_self_inter]
      exact hG.preimage continuous_subtype_val
  · constructor
    · intro h
      obtain ⟨F, hF, he⟩ := h.image_val
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr hEA, inter_comm F A] at he
      exact ⟨F, hF, he⟩
    · rintro ⟨F, hF, he⟩
      rw [he, Subtype.preimage_coe_self_inter]
      exact hF.preimage continuous_subtype_val

abbrev RelativeOpenAndClosedByIntersection := @exercise_4_7_4_definition

theorem exercise_4_7_4_a {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Ico 0 r ⊆ Icc (0 : ℝ) 1 ∧
    IsOpen ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' Ico 0 r) ∧ ¬ IsOpen (Ico 0 r) := by
  have hsub : Ico 0 r ⊆ Icc (0 : ℝ) 1 := fun _ hx => ⟨hx.1, hx.2.le.trans hr.2.le⟩
  refine ⟨hsub, (exercise_4_7_4_definition hsub).1.mpr ⟨Iio r, isOpen_Iio, ?_⟩, ?_⟩
  · exact Subset.antisymm (fun _ hx => ⟨hsub hx, hx.2⟩) (fun _ hx => ⟨hx.1.1, hx.2⟩)
  · intro h
    have hz : (0 : ℝ) ∈ interior (Ico 0 r) := by rw [h.interior_eq]; exact ⟨le_rfl, hr.1⟩
    rw [interior_Ico] at hz
    exact lt_irrefl _ hz.1

abbrev InitialHalfIntervalOpenOnlyRelatively := @exercise_4_7_4_a

theorem exercise_4_7_4_b {E : Set ℝ} (hsub : E ⊆ Icc (0 : ℝ) 1)
    (h : IsClosed ((Subtype.val : Icc (0 : ℝ) 1 → ℝ) ⁻¹' E)) : IsClosed E := by
  obtain ⟨F, hF, he⟩ := (exercise_4_7_4_definition hsub).2.mp h
  rw [he]
  exact isClosed_Icc.inter hF

abbrev RelativeClosedInClosedIntervalIsClosed := @exercise_4_7_4_b

theorem exercise_4_7_4_c {E : Set ℝ} (hsub : E ⊆ Ioo (0 : ℝ) 1)
    (h : IsOpen ((Subtype.val : Ioo (0 : ℝ) 1 → ℝ) ⁻¹' E)) : IsOpen E := by
  obtain ⟨G, hG, he⟩ := (exercise_4_7_4_definition hsub).1.mp h
  rw [he]
  exact isOpen_Ioo.inter hG

abbrev RelativeOpenInOpenIntervalIsOpen := @exercise_4_7_4_c

theorem exercise_4_7_4_d {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Ico r 1 ⊆ Ioo (0 : ℝ) 1 ∧
    IsClosed ((Subtype.val : Ioo (0 : ℝ) 1 → ℝ) ⁻¹' Ico r 1) ∧ ¬ IsClosed (Ico r 1) := by
  have hsub : Ico r 1 ⊆ Ioo (0 : ℝ) 1 := fun _ hx => ⟨hr.1.trans_le hx.1, hx.2⟩
  refine ⟨hsub, (exercise_4_7_4_definition hsub).2.mpr ⟨Ici r, isClosed_Ici, ?_⟩, ?_⟩
  · exact Subset.antisymm (fun _ hx => ⟨hsub hx, hx.1⟩) (fun _ hx => ⟨hx.2, hx.1.2⟩)
  · intro h
    have ho : (1 : ℝ) ∈ closure (Ico r 1) := by
      rw [closure_Ico hr.2.ne]
      exact ⟨hr.2.le, le_rfl⟩
    exact lt_irrefl _ (h.closure_subset ho).2

abbrev FinalHalfIntervalClosedOnlyRelatively := @exercise_4_7_4_d

theorem exercise_4_7_5 {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, r ∉ RationalPoints ∧
      IsOpen ((Subtype.val : RationalPoints → ℝ) ⁻¹' (RationalPoints ∩ Iio r)) ∧
      IsClosed ((Subtype.val : RationalPoints → ℝ) ⁻¹' (RationalPoints ∩ Iio r)) ∧
      ¬ IsOpen (RationalPoints ∩ Iio r) ∧ ¬ IsClosed (RationalPoints ∩ Iio r) := by
  have hd : Dense RationalPointsᶜ := dense_irrational
  obtain ⟨r, hr, har, hrb⟩ := hd.exists_between hab
  have hsub : RationalPoints ∩ Iio r ⊆ RationalPoints := inter_subset_left
  obtain ⟨ho, hc⟩ := exercise_4_7_4_definition hsub
  refine ⟨r, ⟨har, hrb⟩, hr, ho.mpr ⟨Iio r, isOpen_Iio, rfl⟩,
    hc.mpr ⟨Iic r, isClosed_Iic, ?_⟩, ?_, ?_⟩
  · ext x
    constructor
    · exact fun hx => ⟨hx.1, mem_Iic.mpr (le_of_lt (mem_Iio.mp hx.2))⟩
    · rintro ⟨hx, hle⟩
      exact ⟨hx, mem_Iio.mpr (lt_of_le_of_ne (mem_Iic.mp hle) (fun he => hr (he ▸ hx)))⟩
  · intro h
    obtain ⟨q, hq, _, hqr⟩ := Chapter01.theorem_1_15.exists_between (sub_lt_self r zero_lt_one)
    have hm : q ∈ interior RationalPoints := h.subset_interior_iff.mpr hsub ⟨hq, hqr⟩
    rw [example_4_2_5.1] at hm
    exact hm
  · intro h
    have hinc : Iio r ⊆ RationalPoints ∩ Iio r := by
      rw [← h.closure_eq, inter_comm]
      exact Chapter01.theorem_1_15.open_subset_closure_inter isOpen_Iio
    have hcl := closure_minimal hinc h
    rw [closure_Iio] at hcl
    exact lt_irrefl r (hcl (show r ∈ Iic r from mem_Iic.mpr le_rfl)).2

abbrev IrrationalCutsClopenOnlyInRationals := @exercise_4_7_5

theorem exercise_4_7_6 {E : Set ℝ} (_hsub : E ⊆ CountingPoints) :
    IsOpen ((Subtype.val : CountingPoints → ℝ) ⁻¹' E) ∧
    IsClosed ((Subtype.val : CountingPoints → ℝ) ⁻¹' E) := by
  letI : DiscreteTopology CountingPoints := discreteTopology_of_noAccPts (by
    intro x _ hx
    have hm : x ∈ derivedSet CountingPoints := hx
    rw [example_4_6_3] at hm
    exact hm)
  exact ⟨isOpen_discrete _, isClosed_discrete _⟩

abbrev EverySubsetOfCountingPointsIsRelativelyClopen := @exercise_4_7_6

abbrev exercise_4_7_7_definition (E : Set ℝ) := frontier E

abbrev RealBoundary := exercise_4_7_7_definition

theorem exercise_4_7_7_a (E : Set ℝ) : frontier E = closure E ∩ closure Eᶜ := by
  exact frontier_eq_closure_inter_closure

abbrev BoundaryByIntersectingClosures := exercise_4_7_7_a

theorem exercise_4_7_7_b (E : Set ℝ) : IsClosed (frontier E) := by
  exact isClosed_frontier

abbrev RealBoundaryIsClosed := exercise_4_7_7_b

theorem exercise_4_7_7_c (E : Set ℝ) : frontier E = ∅ ↔ E = ∅ ∨ E = univ := by
  exact frontier_eq_empty_iff

abbrev RealSetsWithEmptyBoundary := exercise_4_7_7_c

theorem exercise_4_7_7_d {E : Set ℝ} (hE : IsClosed E) : frontier E ⊆ E := by
  exact hE.frontier_subset

abbrev ClosedRealSetContainsItsBoundary := @exercise_4_7_7_d

theorem exercise_4_7_7_e {E : Set ℝ} (hE : IsClosed E) :
    frontier E = E ↔ interior E = ∅ := by
  constructor
  · intro h
    rw [← self_sdiff_frontier, h, sdiff_self]
  · intro h
    rw [hE.frontier_eq, h, sdiff_empty]

abbrev ClosedSetEqualsBoundaryIffEmptyInterior := @exercise_4_7_7_e

theorem exercise_4_7_7_f {E : Set ℝ} (hE : IsOpen E) :
    ∀ I : Set ℝ, I.OrdConnected → I.Nontrivial → ¬ I ⊆ frontier E := by
  have hempty : interior (frontier E) = ∅ := by
    simpa only [frontier_compl] using interior_frontier hE.isClosed_compl
  intro I hI hnt hsub
  obtain ⟨a, ha, b, hb, hab⟩ := hnt.exists_lt
  obtain ⟨x, hax, hxb⟩ := exists_between hab
  have hi : Ioo a b ⊆ frontier E := Ioo_subset_Icc_self.trans ((hI.out ha hb).trans hsub)
  have hx : x ∈ interior (frontier E) := isOpen_Ioo.subset_interior_iff.mpr hi ⟨hax, hxb⟩
  rw [hempty] at hx
  exact hx

abbrev BoundaryOfOpenSetContainsNoInterval := @exercise_4_7_7_f

end

end Bruckner.ElementaryRealAnalysis.Chapter04
