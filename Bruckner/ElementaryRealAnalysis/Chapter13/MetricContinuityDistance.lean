import Bruckner.ElementaryRealAnalysis.Chapter13.MetricSetsDistance
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Order.Compact

/-! Exercise 13.6.11. Point-to-set distance and the separating function
of Note 315. Empty closed sets are handled before forming the quotient.
The graph in (i) is specified on its zero set, rays and every gap. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Set Metric

variable {X : Type*} [MetricSpace X] {A E F : Set X}

theorem exercise_13_6_11 (hA : A.Nonempty) (x : X) :
    IsGLB ((dist x ·) '' A) (infDist x A) := p840_l09 x hA

abbrev InfimumFormulaForTheDistanceFunction := @exercise_13_6_11

theorem exercise_13_6_11_a (A : Set X) (x y : X) :
    |infDist x A - infDist y A| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (lipschitz_infDist_pt A).dist_le_mul x y

abbrev PointSetDistanceIsNonexpansive := @exercise_13_6_11_a

theorem exercise_13_6_11_b (A : Set X) : Continuous (fun x => infDist x A) :=
  continuous_infDist_pt A

abbrev PointSetDistanceIsContinuous := @exercise_13_6_11_b

theorem exercise_13_6_11_c (hA : A.Nonempty) :
    {x | infDist x A = 0} = closure A :=
  Set.ext fun _ => (mem_closure_iff_infDist_zero hA).symm

abbrev DistanceZeroSetIsTheClosure := @exercise_13_6_11_c

theorem exercise_13_6_11_d (hA : A.Nonempty) :
    {x | 0 < infDist x A} = interior Aᶜ := by
  rw [interior_compl]
  exact Set.ext fun _ => (infDist_pos_iff_notMem_closure hA).symm

abbrev PositiveDistanceSetIsTheExterior := @exercise_13_6_11_d

theorem exercise_13_6_11_e (X : Type*) [MetricSpace X] [Nontrivial X] :
    ∃ f : X → ℝ, Continuous f ∧ ∃ x y, f x ≠ f y := by
  obtain ⟨x, y, h⟩ := exists_pair_ne X
  refine ⟨fun t => infDist t {y}, exercise_13_6_11_b _, x, y, ?_⟩
  simpa only [infDist_singleton, dist_self, ne_eq, dist_eq_zero] using h

abbrev NonconstantContinuousRealFunctionOnNontrivialSpace := exercise_13_6_11_e

theorem note_315 (hE : IsClosed E) (hF : IsClosed F) (he : E.Nonempty)
    (hf : F.Nonempty) (hd : Disjoint E F) :
    let g := fun x => infDist x E / (infDist x E + infDist x F)
    Continuous g ∧ (∀ x ∈ E, g x = 0) ∧ ∀ x ∈ F, g x = 1 := by
  intro g
  have hp (x : X) : 0 < infDist x E + infDist x F := by
    by_cases hx : x ∈ E
    · have hn : x ∉ F := fun hy => Set.disjoint_left.mp hd hx hy
      exact add_pos_of_nonneg_of_pos infDist_nonneg ((hF.notMem_iff_infDist_pos hf).mp hn)
    · exact add_pos_of_pos_of_nonneg ((hE.notMem_iff_infDist_pos he).mp hx) infDist_nonneg
  refine ⟨(continuous_infDist_pt E).div
    ((continuous_infDist_pt E).add (continuous_infDist_pt F)) (fun x => (hp x).ne'), ?_, ?_⟩
  · intro x hx
    simp [g, infDist_zero_of_mem hx]
  · intro x hx
    have hn : x ∉ E := fun hy => Set.disjoint_left.mp hd hy hx
    simp only [g, infDist_zero_of_mem hx, add_zero,
      div_self ((hE.notMem_iff_infDist_pos he).mp hn).ne']

abbrev NormalizedDistanceSeparatesNonemptyClosedSets := @note_315

theorem note_315_zero_gap :
    ∃ E F : Set (Rn 2), E.Nonempty ∧ F.Nonempty ∧ IsClosed E ∧ IsClosed F ∧
      Disjoint E F ∧ IsGLB (Set.image2 dist E F) 0 := exercise_13_5_4_sets

abbrev SeparationDoesNotRequireAPositiveUniformGap := note_315_zero_gap

theorem exercise_13_6_11_g (hE : IsClosed E) (hF : IsClosed F) (hd : Disjoint E F) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x ∈ E, g x = 0) ∧ ∀ x ∈ F, g x = 1 := by
  rcases E.eq_empty_or_nonempty with rfl | he
  · exact ⟨fun _ => 1, continuous_const, fun _ h => False.elim h, fun _ _ => rfl⟩
  rcases F.eq_empty_or_nonempty with rfl | hf
  · exact ⟨fun _ => 0, continuous_const, fun _ _ => rfl, fun _ h => False.elim h⟩
  exact ⟨_, note_315 hE hF he hf hd⟩

abbrev ContinuousSeparationOfTwoClosedSets := @exercise_13_6_11_g

theorem exercise_13_6_11_f (hE : IsClosed E) {x₀ : X} (hx : x₀ ∉ E) :
    ∃ g : X → ℝ, Continuous g ∧ g x₀ = 1 ∧ ∀ x ∈ E, g x = 0 := by
  obtain ⟨g, hg, h₀, h₁⟩ := exercise_13_6_11_g hE (isClosed_singleton (x := x₀))
    (by simpa using hx)
  exact ⟨g, hg, h₁ x₀ rfl, h₀⟩

abbrev ContinuousSeparationOfPointAndClosedSet := @exercise_13_6_11_f

theorem exercise_13_6_11_h (hE : IsClosed E) (hF : IsClosed F) (hd : Disjoint E F) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ E ⊆ U ∧ F ⊆ V := by
  obtain ⟨g, hg, h₀, h₁⟩ := exercise_13_6_11_g hE hF hd
  refine ⟨g ⁻¹' Iio (1 / 2), g ⁻¹' Ioi (1 / 2), isOpen_Iio.preimage hg,
    isOpen_Ioi.preimage hg, Set.disjoint_left.mpr (fun x hu hv => lt_asymm (show g x < 1 / 2 from hu) (show 1 / 2 < g x from hv)), ?_, ?_⟩
  · intro x hx
    change g x < 1 / 2
    rw [h₀ x hx]
    norm_num
  · intro x hx
    change 1 / 2 < g x
    rw [h₁ x hx]
    norm_num

abbrev DisjointOpenNeighborhoodsByHalfLevelSets := @exercise_13_6_11_h

private theorem cantorOne13 : (1 : ℝ) ∈ cantorSet := by
  apply mem_iInter.mpr
  intro n
  induction n with
  | zero => exact ⟨zero_le_one, le_rfl⟩
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

theorem exercise_13_6_11_i_gaps {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hn : x ∉ cantorSet) :
    ∃ a ∈ cantorSet, ∃ b ∈ cantorSet, x ∈ Ioo a b ∧ Disjoint (Ioo a b) cantorSet := by
  obtain ⟨a, ⟨ha, hax⟩, hmax⟩ :=
    (isCompact_cantorSet.inter_right (isClosed_Iic (a := x))).exists_isGreatest
      ⟨0, zero_mem_cantorSet, hx.1⟩
  obtain ⟨b, ⟨hb, hxb⟩, hmin⟩ :=
    (isCompact_cantorSet.inter_right (isClosed_Ici (a := x))).exists_isLeast
      ⟨1, cantorOne13, hx.2⟩
  refine ⟨a, ha, b, hb, ⟨lt_of_le_of_ne hax (fun e => hn (e ▸ ha)),
    lt_of_le_of_ne hxb (fun e => hn (e.symm ▸ hb))⟩, Set.disjoint_left.mpr ?_⟩
  intro y hy hK
  rcases le_total y x with h | h
  · exact hy.1.not_ge (hmax ⟨hK, h⟩)
  · exact hy.2.not_ge (hmin ⟨hK, h⟩)

abbrev EveryInteriorCantorOmissionLiesInAnEndpointGap := @exercise_13_6_11_i_gaps

theorem exercise_13_6_11_i :
    (∀ x : ℝ, infDist x cantorSet = 0 ↔ x ∈ cantorSet) ∧
    (∀ x : ℝ, x ≤ 0 → infDist x cantorSet = -x) ∧
    (∀ x : ℝ, 1 ≤ x → infDist x cantorSet = x - 1) ∧
    ∀ a ∈ cantorSet, ∀ b ∈ cantorSet, Disjoint (Ioo a b) cantorSet →
      ∀ x ∈ Icc a b, infDist x cantorSet = min (x - a) (b - x) := by
  have hn : cantorSet.Nonempty := ⟨0, zero_mem_cantorSet⟩
  refine ⟨fun _ => (isClosed_cantorSet.mem_iff_infDist_zero hn).symm, ?_, ?_, ?_⟩
  · intro x hx
    refine le_antisymm ((infDist_le_dist_of_mem zero_mem_cantorSet).trans ?_)
      ((le_infDist hn).mpr ?_)
    · exact (show dist x 0 = -x by rw [Real.dist_eq, sub_zero, abs_of_nonpos hx]).le
    · intro y hy
      rw [Real.dist_eq, abs_sub_comm]
      exact le_trans (by linarith [(cantorSet_subset_unitInterval hy).1]) (le_abs_self (y - x))
  · intro x hx
    refine le_antisymm ((infDist_le_dist_of_mem cantorOne13).trans ?_) ((le_infDist hn).mpr ?_)
    · exact (show dist x 1 = x - 1 by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx)]).le
    · intro y hy
      rw [Real.dist_eq]
      exact (sub_le_sub_left (cantorSet_subset_unitInterval hy).2 x).trans (le_abs_self _)
  · intro a ha b hb hd x hx
    refine le_antisymm (le_min ((infDist_le_dist_of_mem ha).trans ?_)
      ((infDist_le_dist_of_mem hb).trans ?_)) ((le_infDist hn).mpr ?_)
    · exact (show dist x a = x - a by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]).le
    · exact (show dist x b = b - x by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)]).le
    · intro y hy
      rw [Real.dist_eq]
      rcases le_or_gt y a with h | h
      · exact (min_le_left _ _).trans ((sub_le_sub_left h x).trans (le_abs_self _))
      · have hyb : b ≤ y := le_of_not_gt fun h' => Set.disjoint_left.mp hd ⟨h, h'⟩ hy
        rw [abs_sub_comm]
        exact (min_le_right _ _).trans ((sub_le_sub_right hyb x).trans (le_abs_self _))

abbrev CantorDistanceGraphTwoRaysAndTriangularTents := exercise_13_6_11_i

theorem exercise_13_6_11_j :
    (Ioi (1 : ℝ)).Nonempty ∧ infDist (0 : ℝ) (Ioi 1) = 1 ∧
      ∀ x ∈ Ioi (1 : ℝ), dist x 0 ≠ 1 := by
  have hn : (Ioi (1 : ℝ)).Nonempty := ⟨2, by norm_num⟩
  have he (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) : dist x 0 = x := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (zero_lt_one.trans hx)]
  refine ⟨hn, le_antisymm ?_ ((le_infDist hn).mpr ?_), ?_⟩
  · by_contra! h
    obtain ⟨x, hx, hx'⟩ := exists_between h
    have hle := infDist_le_dist_of_mem (x := (0 : ℝ)) (show x ∈ Ioi (1 : ℝ) from hx)
    rw [dist_comm, he x hx] at hle
    exact hx'.not_ge hle
  · intro x hx
    rw [dist_comm, he x hx]
    exact le_of_lt hx
  · intro x hx
    rw [he x hx]
    exact ne_of_gt hx

abbrev DistanceOneWithoutANearestPoint := exercise_13_6_11_j

end Bruckner.ElementaryRealAnalysis.Chapter13
