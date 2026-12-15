import Bartle.RealAnalysis.Chapter11.Compact

namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Filter Topology Bornology Chapter04 Chapter05
variable {A B K : Set ℝ} {a b c : ℝ}

theorem exercise_11_2_6 (h : IsBounded K) (i : K.Infinite) : ∃ x, Accum K x := by
  by_contra! e
  have cl := theorem_11_1_8.mpr (fun x hx => (e x hx).elim)
  obtain ⟨x,_,p⟩ := i.exists_accPt_of_subset_isCompact
    (theorem_11_2_5.mpr ⟨cl,h⟩) Subset.rfl
  exact e x p

theorem exercise_11_2_7 :
    (∀ n, IsCompact (Icc 0 (idx n))) ∧ (⋃ n, Icc 0 (idx n)) = Ici 0 ∧
      ¬ IsCompact (⋃ n, Icc 0 (idx n)) := by
  have E : (⋃ n, Icc 0 (idx n)) = Ici 0 := by
    ext x
    constructor
    · intro h
      obtain ⟨n,p⟩ := mem_iUnion.mp h
      exact p.1
    · intro h
      obtain ⟨n,p⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n,h,by unfold idx; linarith⟩
  exact ⟨fun _ => isCompact_Icc,E,by rw [E]; exact example_11_2_3_b.2⟩

theorem exercise_11_2_8_counterexample :
    (∀ s ∈ (∅ : Set (Set ℝ)), IsCompact s) ∧
    ¬ IsCompact (⋂₀ (∅ : Set (Set ℝ))) := by
  rw [sInter_empty]
  exact ⟨by simp,fun h => example_11_2_3_b.2 (h.of_isClosed_subset isClosed_Ici (subset_univ _))⟩

theorem exercise_11_2_8_corrected {S : Set (Set ℝ)} (e : S.Nonempty)
    (h : ∀ s ∈ S, IsCompact s) : IsCompact (⋂₀ S) := by
  obtain ⟨s,hs⟩ := e
  exact (h s hs).of_isClosed_subset (isClosed_sInter fun t ht => (h t ht).isClosed)
    (sInter_subset_of_mem hs)

theorem hint_11_2_10 (k : IsCompact K) (e : K.Nonempty) :
    let A := fun n => K ∩ Iic (sInf K + invIdx n)
    (∀ n, IsCompact (A n)) ∧ (⋂ n, A n).Nonempty ∧ ∀ x ∈ ⋂ n, A n, x = sInf K := by
  intro A
  have C (n : ℕ) : IsCompact (A n) := k.inter_right isClosed_Iic
  have N (n : ℕ) : (A n).Nonempty := by
    obtain ⟨x,hx,p⟩ := exists_lt_of_csInf_lt e (lt_add_of_pos_right (sInf K) (invPos n))
    exact ⟨x,hx,p.le⟩
  refine ⟨C,exercise_11_2_9 A C N (fun n y hy =>
    ⟨hy.1,(show y ≤ sInf K + invIdx (n+1) from hy.2).trans
      (add_le_add le_rfl (invAnti (Nat.le_succ n)))⟩),fun x hx => ?_⟩
  have m := mem_iInter.mp hx
  refine le_antisymm (le_of_not_gt fun h => ?_) (csInf_le k.bddBelow (m 0).1)
  obtain ⟨n,p⟩ := invSmall (sub_pos.mpr h)
  linarith [show x ≤ sInf K + invIdx n from (m n).2]

theorem exercise_11_2_10 (k : IsCompact K) (e : K.Nonempty) :
    IsLeast K (sInf K) ∧ IsGreatest K (sSup K) :=
  ⟨k.isLeast_sInf e,k.isGreatest_sSup e⟩

abbrev radii (K : Set ℝ) (c : ℝ) := (fun x => |c-x|) '' K

theorem exercise_11_2_11 (k : IsCompact K) (e : K.Nonempty) (c : ℝ) :
    ∃ a ∈ K, |c-a| = sInf (radii K c) :=
  (k.image (continuous_const.sub continuous_id).abs).sInf_mem (e.image (fun x => |c-x|))

theorem hint_11_2_12 (k : IsCompact K) (e : K.Nonempty) (c : ℝ) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ K ∧ sSup (radii K c) - invIdx n < |c-u n|) ∧
    ∃ a ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a) := by
  have H (n : ℕ) : ∃ x ∈ K, sSup (radii K c) - invIdx n < |c-x| := by
    obtain ⟨_,⟨x,hx,rfl⟩,p⟩ := exists_lt_of_lt_csSup
      (show (radii K c).Nonempty from e.image _) (sub_lt_self _ (invPos n))
    exact ⟨x,hx,p⟩
  choose u hu v using H
  exact ⟨u,fun n => ⟨hu n,v n⟩,k.tendsto_subseq hu⟩

theorem exercise_11_2_12 (k : IsCompact K) (e : K.Nonempty) (c : ℝ) :
    ∃ b ∈ K, |c-b| = sSup (radii K c) :=
  (k.image (continuous_const.sub continuous_id).abs).sSup_mem (e.image (fun x => |c-x|))

theorem exercise_11_2_13 {f : ℝ → ℝ} (h : ∀ x ∈ Icc a b, definition_4_2_1 (Icc a b) x f) :
    Bounded f (Icc a b) := by
  choose d hd M hm p using fun x : Icc a b => h x x.property
  let U (x : Icc a b) := Metric.ball (x:ℝ) (d x)
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => Metric.isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (hd _)⟩)
  have m : 0 ≤ ∑ i ∈ s, M i := Finset.sum_nonneg fun i _ => (hm i).le
  refine ⟨(∑ i ∈ s, M i)+1,by linarith,fun x hx => ?_⟩
  obtain ⟨i,u⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hi,v⟩ := mem_iUnion.mp u
  exact (p i _ hx (by simpa [U,Metric.mem_ball,Real.dist_eq] using v)).trans
    ((Finset.single_le_sum (f := M) (fun j _ => (hm j).le) hi).trans (by linarith))

def distances (A B : Set ℝ) := (fun p : ℝ × ℝ => |p.1-p.2|) '' (A ×ˢ B)

theorem exercise_11_2_14 (a : IsCompact A) (b : IsCompact B) (e : A.Nonempty)
    (f : B.Nonempty) (d : Disjoint A B) :
    ∃ x ∈ A, ∃ y ∈ B, 0 < |x-y| ∧ |x-y| = sInf (distances A B) := by
  have k : IsCompact (distances A B) := (a.prod b).image (continuous_fst.sub continuous_snd).abs
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,p⟩ := k.sInf_mem ((e.prod f).image _)
  exact ⟨x,hx,y,hy,abs_pos.mpr (sub_ne_zero.mpr fun h =>
    disjoint_left.mp d hx (h.symm ▸ hy)),p⟩

def offsets := (fun n : ℕ => (n:ℝ)+reciprocal n) '' Ici 2

theorem hint_11_2_15 : IsClosed offsets ∧ Disjoint naturals offsets := by
  constructor
  · apply theorem_11_1_8.mpr
    intro x h
    obtain ⟨N,p⟩ := exists_nat_gt x
    apply False.elim
    refine finiteNear (gt_mem_nhds p) ?_ h
    apply ((finite_Iio N).image (fun n : ℕ => (n:ℝ)+reciprocal n)).subset
    rintro _ ⟨m,n,hn,rfl⟩
    have q : 0 < reciprocal n := (reciprocalPath.2 n (le_trans (by decide : 1 ≤ 2) hn)).1
    change (n:ℝ)+reciprocal n < N at m
    exact ⟨n,Nat.cast_lt.mp (show (n:ℝ) < N by linarith),rfl⟩
  · apply disjoint_left.mpr
    rintro _ ⟨m,_,rfl⟩ ⟨n,hn,e⟩
    have t : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hn)
    have u : reciprocal n < 1 := (one_div_lt_one_div_of_lt zero_lt_one t).trans_eq (by norm_num)
    have v : 0 < reciprocal n := by unfold reciprocal; positivity
    have l : n < m := by exact_mod_cast (show (n:ℝ) < m by linarith)
    have r : m < n+1 := by exact_mod_cast (show (m:ℝ) < (n:ℝ)+1 by linarith)
    omega

theorem exercise_11_2_15 : IsClosed naturals ∧ IsClosed offsets ∧ Disjoint naturals offsets ∧
    (distances naturals offsets).Nonempty ∧ sInf (distances naturals offsets) = 0 := by
  let D := distances naturals offsets
  have p (n : ℕ) (h : 2 ≤ n) : reciprocal n ∈ D := by
    refine ⟨(n,(n:ℝ)+reciprocal n),⟨⟨n,by change 1 ≤ n; omega,rfl⟩,⟨n,h,rfl⟩⟩,?_⟩
    have v : 0 < reciprocal n := (reciprocalPath.2 n (by omega)).1
    simp [abs_of_pos v]
  have e : D.Nonempty := ⟨_,p 2 le_rfl⟩
  have b : 0 ∈ lowerBounds D := by rintro _ ⟨_,_,rfl⟩; exact abs_nonneg _
  refine ⟨exercise_11_1_5,hint_11_2_15.1,hint_11_2_15.2,e,
    le_antisymm (le_of_not_gt fun h => ?_) (le_csInf e b)⟩
  obtain ⟨n,hn,q⟩ := ((eventually_ge_atTop 2).and (reciprocalPath.1.eventually
    (gt_mem_nhds h))).exists
  exact q.not_ge (csInf_le ⟨0,b⟩ (p n hn))

abbrev BoundedInfiniteHasCluster := @exercise_11_2_6
abbrev CompactUnionEscapes := @exercise_11_2_7
abbrev EmptyFamilyIntersection := @exercise_11_2_8_counterexample
abbrev NonemptyCompactIntersection := @exercise_11_2_8_corrected
abbrev NarrowingMinimumSlices := @hint_11_2_10
abbrev CompactOrderExtrema := @exercise_11_2_10
abbrev NearestPoint := @exercise_11_2_11
abbrev ApproximateFarthestSequence := @hint_11_2_12
abbrev FarthestPoint := @exercise_11_2_12
abbrev LocalBoundsByFiniteCover := @exercise_11_2_13
abbrev PositiveCompactSeparation := @exercise_11_2_14
abbrev ShiftedIntegersClosedDisjoint := @hint_11_2_15
abbrev ZeroDistanceClosedPair := @exercise_11_2_15

end
end Bartle.RealAnalysis.Chapter11
