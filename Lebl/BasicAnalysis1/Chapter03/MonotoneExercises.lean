import Lebl.BasicAnalysis1.Chapter03.Jumps
import Mathlib.Order.Interval.Set.OrdConnectedComponent
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Filter Set
open scoped Topology Interval
variable {S I J : Set ℝ} {f g : ℝ → ℝ} {a b c d : ℝ}

theorem exercise_3_6_1 (h : eitherOrder f (Icc 0 1)) : BoundedOn f (Icc 0 1) := by
  refine ⟨|f 0|+|f 1|,fun x hx => abs_le.mpr ?_⟩
  have m := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have n := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  rcases h with h|h <;> have l := h m hx hx.1 <;> have r := h hx n hx.2 <;>
    constructor <;> linarith [neg_le_abs (f 0),neg_le_abs (f 1),le_abs_self (f 0),le_abs_self (f 1)]
abbrev EndpointBound := @exercise_3_6_1
abbrev exercise_3_6_2 := @proposition_3_6_2
abbrev AllMonotoneLimits := @exercise_3_6_2
abbrev p153_l08 := @p149_l15
abbrev ReverseOrderHint := @p153_l08
abbrev exercise_3_6_3 := @corollary_3_6_3
abbrev IntervalRangeIncludingEndpoints := @exercise_3_6_3
abbrev exercise_3_6_5 := @proposition_3_6_6
abbrev OneSidedInverseCases := @exercise_3_6_5

theorem exercise_3_6_6_a (u : MonotoneOn f S) (r : Cluster (S ∩ Ioi c) c) :
    ((∃ L, SideLimit .right S f c L) ∨ Tendsto f (punct (S ∩ Ioi c) c) atBot) ∧
    ¬Tendsto f (punct (S ∩ Ioi c) c) atTop := by
  have k := ((proposition_3_6_2 u (p149_l15.1.mp u) c).2.1 r).1
  constructor
  · by_cases h : BddBelow (f '' (S ∩ Ioi c))
    · exact .inl ⟨_,r,k.1 h⟩
    · exact .inr (k.2 h)
  intro t
  haveI := accPt_principal_iff_nhdsWithin.mp r
  obtain ⟨y,hy,l⟩ := (inPunct (S ∩ Ioi c) c).exists
  have w : ∀ᶠ x in punct (S ∩ Ioi c) c, x < y := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds l)
  obtain ⟨x,⟨m,d⟩,e⟩ := (((inPunct _ _).and w).and (strictTop.mp t (f y))).exists
  exact e.not_ge (u m.1 hy d.le)
abbrev RightLimitNotPositiveInfinity := @exercise_3_6_6_a
theorem exercise_3_6_6_b (u : MonotoneOn f S) (l : Cluster (S ∩ Iio c) c)
    (t : Tendsto f (punct (S ∩ Iio c) c) atTop) : S ⊆ Iio c := by
  haveI := accPt_principal_iff_nhdsWithin.mp l
  intro y hy
  obtain ⟨x,⟨m,d⟩,e⟩ := ((inPunct (S ∩ Iio c) c).and (strictTop.mp t (f y))).exists
  exact lt_of_not_ge fun h => e.not_ge (u m hy ((le_of_lt d).trans h))
abbrev LeftBlowupEndsDomain := @exercise_3_6_6_b
theorem exercise_3_6_7 (s : ∀ x ∈ I, ∃ a b : ℝ, 0 < a ∧
    (∀ y ∈ I, a*y+b ≤ f y) ∧ f x = a*x+b) : StrictMonoOn f I := by
  intro x hx y hy e
  obtain ⟨a,b,p,k,w⟩ := s x hx
  linarith [mul_lt_mul_of_pos_left e p,k y hy]
abbrev PositiveSupportingLines := @exercise_3_6_7

theorem exercise_3_6_8 (i : Chapter01.BookInterval I) (_ : Chapter01.BookInterval J)
    (h : ContinuousOn f I) (v : BijOn f I J) : eitherStrict f I := by
  by_cases m : StrictMonoOn f I
  · exact .inl m
  right
  unfold StrictMonoOn at m
  push Not at m
  obtain ⟨a,ma,b,mb,e,l⟩ := m
  intro x mx y my d
  let p := min a x
  let q := max b y
  have hp : p ∈ I := by unfold p; rcases min_choice a x with h|h <;> simp [h,ma,mx]
  have hq : q ∈ I := by unfold q; rcases max_choice b y with h|h <;> simp [h,mb,my]
  have s : Icc p q ⊆ I := (intervalOrd.mp i).2.out hp hq
  have pa : p ≤ a := min_le_left ..
  have px : p ≤ x := min_le_right ..
  have bq : b ≤ q := le_max_left ..
  have yq : y ≤ q := le_max_right ..
  rcases (h.mono s).strictMonoOn_of_injOn_Icc' (pa.trans (e.le.trans bq)) (v.2.1.mono s) with r|r
  · exact (l.not_gt (r ⟨pa,e.le.trans bq⟩ ⟨pa.trans e.le,bq⟩ e)).elim
  · exact r ⟨px,d.le.trans yq⟩ ⟨px.trans d.le,yq⟩ d
abbrev ContinuousBijectionOrientation := @exercise_3_6_8

theorem leftRegularization (i : I.OrdConnected) (u : MonotoneOn f I) :
    ∃ g, (∀ c ∈ I, (∃ a ∈ I, a < c) → SideLimit .left I g c (g c)) ∧
      {x ∈ I | g x ≠ f x}.Countable := by
  classical
  let g := fun x => if ∃ a ∈ I, a < x then Function.leftLim f x else f x
  have m {x : ℝ} (hx : x ∈ I) (p : ∃ a ∈ I, a < x) : I ∈ 𝓝[<] x := by
    obtain ⟨a,ha,e⟩ := p
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds e)] with y l r
    exact i.out ha hx ⟨le_of_lt r,le_of_lt l⟩
  refine ⟨g,?_,(corollary_3_6_4 (.inl u)).mono ?_⟩
  · intro x hx p
    obtain ⟨a,ha,e⟩ := p
    have k := m hx ⟨a,ha,e⟩
    have t : ∃ b, Tendsto f (𝓝[<] x) (𝓝 b) := by
      refine ⟨_,(upperApproach (f := f) (S := I ∩ Iio x)
        (l := 𝓝[<] x) (inter_mem k self_mem_nhdsWithin) ?_).1 ⟨f x,?_⟩⟩
      · intro y hy
        filter_upwards [k,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hy.2)] with z hz h
        exact u hy.1 hz (le_of_lt h)
      · rintro _ ⟨y,hy,rfl⟩
        exact u hy.1 hx (le_of_lt hy.2)
    have z := continuousWithinAt_leftLim_Iic (tendsto_leftLim_of_tendsto t)
    refine ⟨clusterMono (A := Ioo a x) (fun _ h => ⟨i.out ha hx ⟨h.1.le,h.2.le⟩,h.2⟩)
      (clusterIoo e ⟨e.le,le_rfl⟩),punctContinuous.mp ?_⟩
    apply (z.mono (show I ∩ Iio x ⊆ Iic x from fun _ h => mem_Iic.mpr (mem_Iio.mp h.2).le)).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds e)] with y h
      exact if_pos ⟨a,ha,h⟩
    · exact if_pos ⟨a,ha,e⟩
  · rintro x ⟨hx,ne⟩
    refine ⟨hx,fun h => ne ?_⟩
    unfold g
    split_ifs with p
    · exact leftLim_eq_of_tendsto (h.tendsto.mono_left
        (nhdsWithin_le_of_mem (m hx p)))
    · rfl

theorem exercise_3_6_9 (i : Chapter01.BookInterval I) (u : eitherOrder f I) :
    ∃ g, (∀ c ∈ I, (∃ a ∈ I, a < c) → SideLimit .left I g c (g c)) ∧
      {x ∈ I | g x ≠ f x}.Countable := by
  rcases u with h|h
  · exact leftRegularization (intervalOrd.mp i).2 h
  obtain ⟨g,m,k⟩ := leftRegularization (intervalOrd.mp i).2 (p149_l15.2.mp h)
  refine ⟨-g,fun x hx p => ⟨(m x hx p).1,(m x hx p).2.neg⟩,k.mono ?_⟩
  rintro x ⟨hx,ne⟩
  exact ⟨hx,fun e => ne (by simp [e])⟩
abbrev LeftContinuousModification := @exercise_3_6_9

theorem exercise_3_6_10_a (u : MonotoneOn f S) (h : BoundedOn f S) :
    ∃ g, Monotone g ∧ EqOn f g S := by
  obtain ⟨K,k⟩ := h
  apply u.exists_monotone_extension
  · exact ⟨-K,by rintro _ ⟨x,hx,rfl⟩; exact (abs_le.mp (k x hx)).1⟩
  · exact ⟨K,by rintro _ ⟨x,hx,rfl⟩; exact (abs_le.mp (k x hx)).2⟩
abbrev BoundedOrderExtension := @exercise_3_6_10_a
theorem exercise_3_6_10_b :
    ∃ S f, StrictMonoOn f S ∧ BoundedOn f S ∧ ¬∃ g, StrictMono g ∧ EqOn f g S := by
  let S : Set ℝ := Ico (-1) 0 ∪ {1}
  let f := fun x : ℝ => if x < 0 then x else 0
  refine ⟨S,f,?_,⟨1,?_⟩,?_⟩
  · rintro a (ha|ha) b (hb|hb) e
    · simpa [f,ha.2,hb.2] using e
    · change b = 1 at hb
      subst b
      norm_num [f,ha.2]
    · change a = 1 at ha
      linarith [hb.2]
    · change a = 1 at ha
      change b = 1 at hb
      linarith
  · rintro x (hx|hx)
    · rw [abs_le]
      simp only [f,if_pos hx.2]
      exact ⟨hx.1,hx.2.le.trans zero_le_one⟩
    · change x = 1 at hx
      norm_num [f,hx]
  · rintro ⟨g,h,e⟩
    have p := h (show (0:ℝ) < 1 by norm_num)
    rw [← e (show (1:ℝ) ∈ S from .inr rfl)] at p
    norm_num [f] at p
    obtain ⟨x,l,r⟩ := exists_between (max_lt (by norm_num : (-1:ℝ) < 0) p)
    have m := h r
    rw [← e (show x ∈ S from .inl ⟨(max_lt_iff.mp l).1.le,r⟩)] at m
    exact m.not_ge (by simpa [f,r] using (max_lt_iff.mp l).2.le)
abbrev StrictExtensionBlocked := exercise_3_6_10_b

theorem rangeHole (i : I.OrdConnected) (u : MonotoneOn f I) (h : c ∉ f '' I) :
    (ordConnectedComponent (f '' I)ᶜ c).Nontrivial := by
  have k := self_mem_ordConnectedComponent.mpr (show c ∈ (f '' I)ᶜ from h)
  have left (a : ℝ) (e : a < c) (s : ∀ x ∈ I, f x < c → f x ≤ a) :
      (ordConnectedComponent (f '' I)ᶜ c).Nontrivial := by
    obtain ⟨t,l,r⟩ := exists_between e
    refine ⟨c,k,t,mem_ordConnectedComponent.mpr ?_,r.ne'⟩
    rw [uIcc_of_ge r.le]
    rintro _ m ⟨x,hx,rfl⟩
    exact l.not_ge (m.1.trans (s x hx (lt_of_le_of_ne m.2 (fun z => h ⟨x,hx,z⟩))))
  have right (b : ℝ) (e : c < b) (s : ∀ x ∈ I, c < f x → b ≤ f x) :
      (ordConnectedComponent (f '' I)ᶜ c).Nontrivial := by
    obtain ⟨t,l,r⟩ := exists_between e
    refine ⟨c,k,t,mem_ordConnectedComponent.mpr ?_,l.ne⟩
    rw [uIcc_of_le l.le]
    rintro _ m ⟨x,hx,rfl⟩
    exact r.not_ge ((s x hx (lt_of_le_of_ne m.1 (fun z => h ⟨x,hx,z.symm⟩))).trans m.2)
  let A := {x ∈ I | f x < c}
  by_cases p : ∃ x ∈ I, f x < c
  swap
  · exact left (c-1) (by linarith) fun x hx e => (p ⟨x,hx,e⟩).elim
  by_cases q : ∃ y ∈ I, c < f y
  swap
  · exact right (c+1) (by linarith) fun y hy e => (q ⟨y,hy,e⟩).elim
  obtain ⟨x,hx,l⟩ := p
  obtain ⟨y,hy,r⟩ := q
  have n : A.Nonempty := ⟨x,hx,l⟩
  have b {t} (ht : t ∈ I) (d : c < f t) : t ∈ upperBounds A :=
    fun _ m => le_of_not_gt fun e => d.not_ge ((u ht m.1 e.le).trans m.2.le)
  have w : BddAbove A := ⟨y,b hy r⟩
  have m := i.out hx hy (show sSup A ∈ Icc x y from
    ⟨le_csSup w ⟨hx,l⟩,csSup_le n (b hy r)⟩)
  rcases lt_or_gt_of_ne (show f (sSup A) ≠ c from fun z => h ⟨_,m,z⟩) with z|z
  · exact left _ z fun _ ht t => u ht m (le_csSup w ⟨ht,t⟩)
  · exact right _ z fun _ ht t => u m ht (csSup_le n (b ht t))

theorem exercise_3_6_12 (i : Chapter01.BookInterval I) (u : eitherOrder f I) :
    ∃ A : Set (Set ℝ), A.Countable ∧ A.PairwiseDisjoint id ∧
      (∀ J ∈ A, Chapter01.BookInterval J) ∧ ⋃₀ A = (f '' I)ᶜ := by
  let C := (f '' I)ᶜ
  let A := ordConnectedComponent C '' C
  have m : ∀ J ∈ A, Chapter01.BookInterval J := by
    rintro _ ⟨x,hx,rfl⟩
    refine intervalOrd.mpr ⟨?_,inferInstance⟩
    rcases u with h|h
    · exact rangeHole (intervalOrd.mp i).2 h hx
    let v := fun t : ℝ => f (-t)
    have z : MonotoneOn v (Neg.neg '' I) := by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ e
      simpa [v] using h hb ha (neg_le_neg_iff.mp e)
    have eq : v '' (Neg.neg '' I) = f '' I := by
      rw [image_image]; simp [v]
    have r := rangeHole ((intervalOrd.mp i).2.isPreconnected.image Neg.neg
      continuous_neg.continuousOn).ordConnected z (c := x)
    rw [eq] at r
    exact r hx
  have d : A.PairwiseDisjoint id := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ ne
    exact disjoint_left.mpr fun _ hx hy =>
      ne ((ordConnectedComponent_eq hx).trans (ordConnectedComponent_eq hy).symm)
  refine ⟨A,d.countable_of_nonempty_interior ?_,d,m,?_⟩
  · intro J h
    obtain ⟨n,o⟩ := intervalOrd.mp (m J h)
    obtain ⟨a,ha,b,hb,e⟩ := n.exists_lt
    exact (nonempty_Ioo.mpr e).mono (interior_maximal
      (Ioo_subset_Icc_self.trans (o.out ha hb)) isOpen_Ioo)
  · ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,h⟩
      exact ordConnectedComponent_subset h
    · exact fun h => ⟨_,mem_image_of_mem (ordConnectedComponent C) h,
        self_mem_ordConnectedComponent.mpr h⟩
abbrev MissingRangeComponents := @exercise_3_6_12

theorem exercise_3_6_13 (u : MonotoneOn f (Icc 0 1)) (m : MapsTo f (Icc 0 1) (Ioo 0 1))
    {ε : ℝ} (p : 0 < ε) : ∃ g : ℝ → ℝ, StrictMonoOn g (Icc 0 1) ∧
    MapsTo g (Icc 0 1) (Ioo 0 1) ∧ g 0 = f 0 ∧ (∀ x ∈ Icc 0 1, f x ≤ g x) ∧ g 1-f 1 < ε := by
  have a := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨t,h,e⟩ := exists_between (lt_min p (sub_pos.mpr (m a).2))
  obtain ⟨v,w⟩ := lt_min_iff.mp e
  refine ⟨fun x => f x+t*x,fun _ hx _ hy l => add_lt_add_of_le_of_lt (u hx hy l.le)
    (mul_lt_mul_of_pos_left l h),?_,by simp,fun _ hx => le_add_of_nonneg_right
      (mul_nonneg h.le hx.1),by simpa using v⟩
  intro x hx
  exact ⟨add_pos_of_pos_of_nonneg (m hx).1 (mul_nonneg h.le hx.1),by
    nlinarith [u hx a hx.2,hx.2]⟩
abbrev TinyIncreasingTilt := @exercise_3_6_13

theorem exercise_3_6_14 : ¬∃ g h : ℝ → ℝ, MonotoneOn g (Icc 0 1) ∧
    MonotoneOn h (Icc 0 1) ∧ EqOn dirichlet (g-h) (Icc 0 1) := by
  rintro ⟨g,h,u,v,e⟩
  have p := u.countable_not_continuousWithinAt.union v.countable_not_continuousWithinAt
  obtain ⟨x,w,m⟩ := (p.dense_compl ℝ).exists_between (zero_lt_one : (0:ℝ) < 1)
  have a := Ioo_subset_Icc_self m
  have l : ContinuousWithinAt g (Icc 0 1) x := by
    by_contra k
    exact w (.inl ⟨a,k⟩)
  have r : ContinuousWithinAt h (Icc 0 1) x := by
    by_contra k
    exact w (.inr ⟨a,k⟩)
  exact example_3_2_11 x (((l.sub r).congr (fun _ hx => e hx) (e a)).continuousAt
    (Icc_mem_nhds m.1 m.2))
abbrev DirichletNotMonotoneDifference := exercise_3_6_14

theorem exercise_3_6_15 (e : a < b) (p : c < d) (h : StrictMonoOn f (Ioo a b))
    (m : MapsTo f (Ioo a b) (Ioo c d)) (s : SurjOn f (Ioo a b) (Ioo c d)) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (Ioo a b) ∧ MapsTo g (Ioo a b) (Ioo c d) ∧
      SurjOn g (Ioo a b) (Ioo c d) ∧ ∀ x ∈ Ioo a b, g x < f x := by
  let k := fun x : ℝ => c+(x-c)^2/(d-c)
  have q := sub_pos.mpr p
  have z (x : ℝ) (hx : x ∈ Ioo c d) : k x ∈ Ioo c x := by
    have w := sub_pos.mpr hx.1
    exact ⟨lt_add_of_pos_right _ (div_pos (pow_pos w _) q),
      by
        have a : (x-c)^2/(d-c) < x-c := (div_lt_iff₀ q).mpr (by
          nlinarith [mul_pos w (sub_pos.mpr hx.2)])
        unfold k; linarith⟩
  refine ⟨k ∘ f,?_,fun _ hx => ⟨(z _ (m hx)).1,(z _ (m hx)).2.trans (m hx).2⟩,?_,
    fun x hx => (z _ (m hx)).2⟩
  · intro x hx y hy l
    have t := h hx hy l
    have l' := div_lt_div_of_pos_right
      (by nlinarith [mul_pos (sub_pos.mpr t) (sub_pos.mpr (m hx).1)] :
        (f x-c)^2 < (f y-c)^2) q
    simp only [Function.comp_apply,k]
    linarith
  · intro y hy
    have t : Continuous k := by unfold k; fun_prop
    have kc : k c = c := by simp [k]
    have kd : k d = d := by unfold k; field_simp; ring
    obtain ⟨x,hx,v⟩ := theorem_3_3_8 (y := y) p t.continuousOn
      (.inl (by simpa only [kc,kd,mem_Ioo] using hy))
    obtain ⟨u,hu,rfl⟩ := s hx
    exact ⟨u,hu,v⟩
abbrev SmallerOntoMap := @exercise_3_6_15

end Lebl.BasicAnalysis1.Chapter03
