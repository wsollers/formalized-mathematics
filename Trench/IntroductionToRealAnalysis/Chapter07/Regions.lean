import Trench.IntroductionToRealAnalysis.Chapter07.Content
import Mathlib.MeasureTheory.Integral.MeanValue

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Set Filter Bornology
open scoped Topology Classical
variable {ι : Type} [Fintype ι] {s t u : Set (X ι)} {a b : X ι} {f g : X ι → ℝ}

theorem p465_l29 (r : OnRegion s f) : IsBounded s := by
  obtain ⟨a,b,k,_⟩ := r
  exact isCompact_Icc.isBounded.subset k
abbrev regionBound := @p465_l29

lemma transfer (k : s ⊆ Icc a b) {g : X ι → ℝ} (r : Riemann (Icc a b) g)
    (e : s.indicator f = g) : OnRegion s f ∧ RegionInt s f = RInt (Icc a b) g := by
  subst g
  exact ⟨⟨a,b,k,r⟩,wholeValue r (supportBox k f)⟩

theorem theorem_7_1_23 (r : OnRegion s f) (q : OnRegion s g) :
    OnRegion s (f+g) ∧ RegionInt s (f+g) = RegionInt s f + RegionInt s g := by
  obtain ⟨a,b,k⟩ := enclose (regionBound r)
  obtain ⟨i,l⟩ := p125_l10 r k
  obtain ⟨j,w⟩ := p125_l10 q k
  obtain ⟨d,v⟩ := (proposition_10_1_10 i j 1).2
  rw [l,w,← v]
  exact transfer k d (by ext x; by_cases h : x ∈ s <;> simp [h])

theorem theorem_7_1_24 (r : OnRegion s f) (c : ℝ) :
    OnRegion s (fun x => c*f x) ∧ RegionInt s (fun x => c*f x) = c*RegionInt s f := by
  obtain ⟨a,b,k⟩ := enclose (regionBound r)
  obtain ⟨i,l⟩ := p125_l10 r k
  obtain ⟨d,v⟩ := (proposition_10_1_10 i i c).1
  rw [l,← v]
  exact transfer k d (by ext x; by_cases h : x ∈ s <;> simp [h])

theorem theorem_7_1_25 (r : OnRegion s f) (q : OnRegion s g) (p : ∀ x ∈ s, f x ≤ g x) :
    RegionInt s f ≤ RegionInt s g := by
  obtain ⟨a,b,k⟩ := enclose (regionBound r)
  obtain ⟨i,l⟩ := p125_l10 r k
  obtain ⟨j,w⟩ := p125_l10 q k
  rw [l,w]
  exact proposition_10_1_11 i j fun x _ => by by_cases h : x ∈ s <;> simp [h,p]

theorem theorem_7_1_26 (r : OnRegion s f) :
    OnRegion s (fun x => |f x|) ∧ |RegionInt s f| ≤ RegionInt s (fun x => |f x|) := by
  obtain ⟨a,b,k⟩ := enclose (regionBound r)
  obtain ⟨i,l⟩ := p125_l10 r k
  have j := exercise_10_4_7 i
  obtain ⟨w,e⟩ := transfer (f := fun x => |f x|) k j
    (by ext x; by_cases h : x ∈ s <;> simp [h])
  refine ⟨w,?_⟩
  rw [e,l,bridge i,bridge j]
  simpa using norm_integral_le_integral_norm (μ := volume.restrict (Icc a b)) (s.indicator f)

theorem theorem_7_1_27 (r : OnRegion s f) (q : OnRegion s g) :
    OnRegion s (fun x => f x*g x) := by
  obtain ⟨a,b,k⟩ := enclose (regionBound r)
  have j := (exercise_10_4_2 (p125_l10 r k).1 (p125_l10 q k).1 1).2.2
  exact (transfer (f := fun x => f x*g x) k j
    (by ext x; by_cases h : x ∈ s <;> simp [h])).1

theorem theorem_7_1_28 (k : a ≤ b) (c : ContinuousOn f (Icc a b)) (r : Riemann (Icc a b) g)
    (h : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∃ x ∈ Icc a b, RInt (Icc a b) (fun y => f y*g y) = f x*RInt (Icc a b) g := by
  have j := (exercise_10_4_2 (theorem_10_1_15 isCompact_Icc c) r 1).2.2
  rw [bridge j,bridge r]
  exact exists_eq_const_mul_setIntegral_of_nonneg
    ((convex_Icc a b).isConnected (nonempty_Icc.mpr k)) measurableSet_Icc c
    (integrable r) (integrable j) h

theorem lemma_7_1_29 (k : s ⊆ t) (b : IsBounded t) (r : OnRegion s f) :
    OnRegion t (s.indicator f) ∧ RegionInt t (s.indicator f) = RegionInt s f := by
  obtain ⟨a,b,h⟩ := enclose b
  obtain ⟨i,l⟩ := p125_l10 r (k.trans h)
  rw [l]
  apply transfer h i
  ext x
  by_cases z : x ∈ s
  · simp [z,k z]
  by_cases w : x ∈ t <;> simp [w,z]

theorem theorem_7_1_30 (r : OnRegion s f) (q : OnRegion t f) (d : Disjoint s t) :
    OnRegion (s ∪ t) f ∧ RegionInt (s ∪ t) f = RegionInt s f + RegionInt t f := by
  obtain ⟨a,b,k⟩ := enclose ((regionBound r).union (regionBound q))
  obtain ⟨i,l⟩ := p125_l10 r (subset_union_left.trans k)
  obtain ⟨j,w⟩ := p125_l10 q (subset_union_right.trans k)
  obtain ⟨z,v⟩ := (proposition_10_1_10 i j 1).2
  rw [l,w,← v]
  exact transfer k z (indicator_union_of_disjoint d f)

theorem exercise_7_1_26 (r : Riemann s f) (c : IsCompact t) (k : t ⊆ s) : Riemann t f := by
  apply (proposition_10_1_12 c (r.2.1.mono k)).mpr
  intro ε e
  obtain ⟨P,h⟩ := (proposition_10_1_12 r.1 r.2.1).mp r ε e
  exact ⟨P,(p097_l08 r.1 r.2.1 c k P).trans_lt h⟩

theorem exercise_7_1_27_a (k : Icc a b ⊆ s) (c : IsCompact s)
    (z : ∀ x ∈ s \ Icc a b, f x = 0) :
    (Riemann s f ↔ Riemann (Icc a b) f) ∧ (Riemann s f → RInt s f = RInt (Icc a b) f) := by
  have v := fun r : Riemann (Icc a b) f => carryValue r (boxNull a b) c k z
  have w := fun r : Riemann s f => exercise_7_1_26 r isCompact_Icc k
  exact ⟨⟨w,fun r => (v r).1⟩,fun r => (v (w r)).2.symm⟩

theorem exercise_7_1_27_b {c d : X ι} (k : s ⊆ Icc a b) (l : s ⊆ Icc c d) (f : X ι → ℝ) :
    let g := s.indicator f
    (Riemann (Icc a b) g ↔ Riemann (Icc c d) g) ∧
    (Riemann (Icc a b) g → RInt (Icc a b) g = RInt (Icc c d) g) := by
  let T := Icc a b ∪ Icc c d
  have h : IsCompact T := isCompact_Icc.union isCompact_Icc
  have u := exercise_7_1_27_a (f := s.indicator f) subset_union_left h
    (fun _ hx => indicator_of_notMem (fun p => hx.2 (k p)) _)
  have v := exercise_7_1_27_a (f := s.indicator f) subset_union_right h
    (fun _ hx => indicator_of_notMem (fun p => hx.2 (l p)) _)
  exact ⟨u.1.symm.trans v.1,fun r => (u.2 (u.1.mpr r)).symm.trans (v.2 (u.1.mpr r))⟩

theorem exercise_7_1_19 (r : OnRegion s f) (k : t ⊆ s) (z : Small (frontier t)) : OnRegion t f := by
  obtain ⟨a,b,h,i⟩ := r
  have j := (p125_l14 (fromBoundary (isCompact_Icc.isBounded.subset (k.trans h)) z.null)
    (k.trans h) i).1
  have e : t.indicator (s.indicator f) = t.indicator f := by
    ext x; by_cases v : x ∈ t
    · simp [v,k v]
    simp [v]
  obtain ⟨c,d,l,w⟩ := j
  exact ⟨c,d,l,e ▸ w⟩

theorem exercise_7_1_17_a (k : t ⊆ s ∩ frontier s) (z : ¬ Small t)
    {ρ : ℝ} (p : 0 < ρ) (q : ∀ x ∈ t, ρ ≤ f x) : ¬ OnRegion s f := by
  intro r
  letI : Nonempty ι := by
    by_contra! e
    have : frontier s = ∅ := by
      rcases s.eq_empty_or_nonempty with u|⟨x,hx⟩
      · simp [u]
      have : s = univ := eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
      simp [this]
    have : t = ∅ := eq_empty_of_subset_empty (by simpa [this] using k)
    exact z (by subst t; exact fun ε h => ⟨0,0,∅,by simp,by simp,by simpa⟩)
  apply z
  refine small_iff.mpr ⟨(regionBound r).subset (k.trans inter_subset_left),?_⟩
  suffices h : ∀ᵐ x, x ∉ closure t by simpa [ae_iff] using h
  filter_upwards [globally r] with x hx h
  have l : ρ ≤ s.indicator f x := by
    by_contra! u
    obtain ⟨y,hy,ey⟩ := mem_closure_iff_nhds.mp h _ (hx.eventually (gt_mem_nhds u))
    have b : s.indicator f y < ρ := hy
    rw [indicator_of_mem (k ey).1] at b
    exact b.not_ge (q _ ey)
  have a := closure_minimal (k.trans inter_subset_right) isClosed_frontier h
  rw [frontier_eq_closure_inter_closure] at a
  obtain ⟨y,hy,ey⟩ := mem_closure_iff_nhds.mp a.2 _ (hx.eventually (lt_mem_nhds (p.trans_le l)))
  have b : 0 < s.indicator f y := hy
  simp [show y ∉ s from ey] at b

theorem exercise_7_1_17_b (z : ¬ Small (s ∩ frontier s)) : ¬ Jordan s :=
  exercise_7_1_17_a (f := fun _ => 1) Subset.rfl z one_pos (fun _ _ => le_rfl)

theorem exercise_7_1_18_a (b : IsBounded s) (h : Limited s f) (z : Small t)
    (k : ∀ x ∈ s \ t, f x = 0) : OnRegion s f ∧ RegionInt s f = 0 := by
  obtain ⟨a,b,l⟩ := enclose b
  obtain ⟨M,m,v⟩ := h
  have i : Limited (Icc a b) (s.indicator f) := ⟨M,m,fun x _ => by
    by_cases e : x ∈ s
    · simpa [e] using v x e
    simp [e,m]⟩
  have u := exercise_10_4_3 isCompact_Icc i isClosed_closure z.data.2 (by
    intro x hx
    by_cases e : x ∈ s
    · simpa [e] using k x ⟨e,fun p => hx.2 (subset_closure p)⟩
    simp [e])
  rw [← u.2]
  exact transfer l u.1 rfl

theorem exercise_7_1_18_b (r : OnRegion s f) (h : Limited s g) (z : Small t)
    (k : EqOn f g (s \ t)) : OnRegion s g ∧ RegionInt s g = RegionInt s f := by
  obtain ⟨M,m,v⟩ := h
  obtain ⟨a,b,l⟩ := enclose (regionBound r)
  obtain ⟨N,n,w⟩ := (p125_l10 r l).1.2.1
  have e : Limited s (g-f) := ⟨M+N,by positivity,fun x hx =>
    (abs_sub _ _).trans (add_le_add (v x hx) (by simpa [hx] using w x (l hx)))⟩
  obtain ⟨d,u⟩ := exercise_7_1_18_a (regionBound r) e z (fun x hx => sub_eq_zero.mpr (k hx).symm)
  simpa [u] using theorem_7_1_23 d r

theorem exercise_7_1_31_a (r : OnRegion s f) (z : Small t) :
    OnRegion (s \ t) f ∧ RegionInt (s \ t) f = RegionInt s f := by
  obtain ⟨a,b,k⟩ := enclose (regionBound r)
  obtain ⟨i,l⟩ := p125_l10 r k
  obtain ⟨M,m,h⟩ := i.2.1
  have v : Limited s ((s \ t).indicator f) := ⟨M,m,fun x hx => by
    by_cases w : x ∈ t
    · simp [w,m]
    simpa [hx,w] using h x (k hx)⟩
  obtain ⟨d,e⟩ := exercise_7_1_18_b r v z (fun x hx => (indicator_of_mem hx f).symm)
  obtain ⟨j,o⟩ := p125_l10 d k
  rw [← e,o]
  exact transfer (sdiff_subset.trans k) j (by
    ext x; by_cases w : x ∈ s <;> by_cases u : x ∈ t <;> simp [w,u])

theorem corollary_7_1_31 (r : OnRegion s f) (q : OnRegion t f) (z : Small (s ∩ t)) :
    OnRegion (s ∪ t) f ∧ RegionInt (s ∪ t) f = RegionInt s f + RegionInt t f := by
  obtain ⟨v,e⟩ := exercise_7_1_31_a r z
  have d : Disjoint (s \ (s ∩ t)) t := disjoint_left.mpr fun _ x y => x.2 ⟨x.1,y⟩
  have w : (s \ (s ∩ t)) ∪ t = s ∪ t := by ext; simp <;> tauto
  simpa only [w,e] using theorem_7_1_30 v q d

abbrev exercise_7_1_20 := @theorem_7_1_23
abbrev exercise_7_1_21 := @theorem_7_1_24
abbrev exercise_7_1_22 := @theorem_7_1_25
abbrev exercise_7_1_23 := @theorem_7_1_26
abbrev exercise_7_1_24 := @theorem_7_1_27
abbrev exercise_7_1_25 := @theorem_7_1_28
abbrev exercise_7_1_31_b := @corollary_7_1_31

abbrev RegionIntegrabilityForcesBoundedDomain := @p465_l29 -- 465:29-30
abbrev RegionLinearity := @theorem_7_1_23 -- 466:3-14
abbrev RegionScaling := @theorem_7_1_24 -- 466:15-24
abbrev RegionComparison := @theorem_7_1_25 -- 466:25-33
abbrev RegionAbsoluteBound := @theorem_7_1_26 -- 466:34-44
abbrev RegionProducts := @theorem_7_1_27 -- 466:45-47
abbrev WeightedBoxMean := @theorem_7_1_28 -- 466:48-58
abbrev ExtendToLargerRegion := @lemma_7_1_29 -- 466:59-467:31
abbrev DisjointUnionRule := @theorem_7_1_30 -- 467:32-468:8
abbrev NegligibleOverlapRule := @corollary_7_1_31 -- 468:10-20
abbrev PositiveFrontierTraceObstruction := @exercise_7_1_17_a -- 471:6-10
abbrev FrontierTracePreventsContent := @exercise_7_1_17_b -- 471:11-12
abbrev SupportedOnNegligibleSubset := @exercise_7_1_18_a -- 471:13-16
abbrev ChangeOnNegligibleSubset := @exercise_7_1_18_b -- 471:17-27
abbrev RestrictToJordanSubset := @exercise_7_1_19 -- 471:28-30
abbrev AddOnSameSet := @exercise_7_1_20 -- 471:31-32
abbrev MultiplyByConstant := @exercise_7_1_21 -- 471:33-34
abbrev ComparePointwise := @exercise_7_1_22 -- 471:35-36
abbrev IntegrateAbsoluteValue := @exercise_7_1_23 -- 471:37-38
abbrev MultiplyTwoIntegrands := @exercise_7_1_24 -- 471:39-40
abbrev ContinuousFactorAtMeanPoint := @exercise_7_1_25 -- 471:41-42
abbrev RestrictionByGapTest := @exercise_7_1_26 -- 471:43-45
abbrev NestedBoxEquivalence := @exercise_7_1_27_a -- 471:46-62
abbrev CommonEnclosureIdentity := @exercise_7_1_27_b -- 471:63-67
abbrev DeleteSmallSubset := @exercise_7_1_31_a -- 472:46-51
abbrev OverlapByDeletion := @exercise_7_1_31_b -- 472:52-53
end Trench.IntroductionToRealAnalysis.Chapter07
