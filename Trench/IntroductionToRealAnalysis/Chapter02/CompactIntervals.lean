import Trench.IntroductionToRealAnalysis.Chapter02.ContinuousMaps

/-! §2.2. Ranges, uniformity, inverse functions and the exponential law. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology Real Lebl.BasicAnalysis1.Chapter03
variable {a b c L : ℝ} {f g : ℝ → ℝ} {S T : Set ℝ}

-- @69:4-15 LowerBoundAndAttainment
theorem p069_l04_lower (n : S.Nonempty) (l : BddBelow (f '' S)) :
    IsGLB (f '' S) (sInf (f '' S)) ∧
    (sInf (f '' S) ∈ f '' S ↔ IsLeast (f '' S) (sInf (f '' S))) := by
  have i := isGLB_csInf (n.image f) l
  exact ⟨i,fun h => ⟨h,i.1⟩,And.left⟩

-- @69:16-24 UpperBoundAndAttainment
theorem p069_l16 (n : S.Nonempty) (u : BddAbove (f '' S)) :
    IsLUB (f '' S) (sSup (f '' S)) ∧
    (sSup (f '' S) ∈ f '' S ↔ IsGreatest (f '' S) (sSup (f '' S))) := by
  have j := isLUB_csSup (n.image f) u
  exact ⟨j,fun h => ⟨h,j.1⟩,And.left⟩

-- @69:4-30 NarrowestBoundingStrip
theorem p069_l04 (n : S.Nonempty) (l : BddBelow (f '' S)) (u : BddAbove (f '' S)) :
    f '' S ⊆ Icc (sInf (f '' S)) (sSup (f '' S)) ∧
    ∀ m M, f '' S ⊆ Icc m M → Icc (sInf (f '' S)) (sSup (f '' S)) ⊆ Icc m M := by
  have i := (p069_l04_lower n l).1
  have j := (p069_l16 n u).1
  exact ⟨fun _ h => ⟨i.1 h,j.1 h⟩,fun _ _ h =>
    Icc_subset_Icc (i.2 fun _ hx => (h hx).1) (j.2 fun _ hx => (h hx).2)⟩

-- @70:3-30 EndpointReassignmentRemovesBothExtrema
theorem example_2_2_10 :
    let u := fun x : ℝ => if x = 0 ∨ x = 1 then 1/2 else 1-x
    u '' Icc 0 1 = Ioo 0 1 ∧ (fun x : ℝ => 1-x) '' Icc 0 1 = Icc 0 1 ∧
      IsGLB (u '' Icc 0 1) 0 ∧ IsLUB (u '' Icc 0 1) 1 ∧
      (¬ ∃ m, IsLeast (u '' Icc 0 1) m) ∧ (¬ ∃ M, IsGreatest (u '' Icc 0 1) M) ∧
      IsMaxOn (fun x : ℝ => 1-x) (Icc 0 1) 0 ∧ IsMinOn (fun x : ℝ => 1-x) (Icc 0 1) 1 := by
  intro u
  have e : u '' Icc 0 1 = Ioo 0 1 := by
    unfold u
    ext x
    constructor
    · rintro ⟨y,⟨h,k⟩,rfl⟩; dsimp only; split <;> rw [mem_Ioo] <;> grind
    · rintro ⟨h,k⟩
      exact ⟨1-x,⟨by linarith,by linarith⟩,by dsimp only; split <;> grind⟩
  rw [e]
  refine ⟨rfl,?_,isGLB_Ioo zero_lt_one,isLUB_Ioo zero_lt_one,?_,?_,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨y,⟨h,k⟩,rfl⟩; exact ⟨by linarith,by linarith⟩
    · rintro ⟨h,k⟩; exact ⟨1-x,⟨by linarith,by linarith⟩,by ring⟩
  · rintro ⟨m,⟨p,q⟩,l⟩
    obtain ⟨v,u,w⟩ := exists_between p
    exact w.not_ge (l ⟨u,w.trans q⟩)
  · rintro ⟨M,⟨p,q⟩,l⟩
    obtain ⟨v,u,w⟩ := exists_between q
    exact u.not_ge (l ⟨p.trans u,w⟩)
  · exact fun _ h => sub_le_sub_left h.1 _
  · exact fun _ h => sub_le_sub_left h.2 _

-- @71:3-4 CompactIntervalBoundedness
abbrev theorem_2_2_8 := @Lebl.BasicAnalysis1.Chapter03.lemma_3_3_1

-- @71:44-57 AttainedCompactExtrema
abbrev theorem_2_2_9 := @Lebl.BasicAnalysis1.Chapter03.theorem_3_3_2

-- @72:28-45 TwoNoncompactMissingExtrema
theorem example_2_2_12 :
    let u := fun x : ℝ => 1-(1-x)*sin (1/x)
    ContinuousOn u (Ioc 0 1) ∧ IsLUB (u '' Ioc 0 1) 2 ∧ 2 ∉ u '' Ioc 0 1 ∧
    ContinuousOn (fun x => exp (-x)) (Ioi 0) ∧ IsGLB ((fun x => exp (-x)) '' Ioi 0) 0 ∧
    0 ∉ (fun x => exp (-x)) '' Ioi 0 := by
  intro u
  have h (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : u x < 2 := by
    dsimp [u]; nlinarith [hx.1,hx.2,neg_one_le_sin (1/x)]
  refine ⟨continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).mul
    (Real.continuous_sin.comp_continuousOn (continuousOn_const.div continuousOn_id fun _ hx => hx.1.ne'))),
    ⟨?_,?_⟩,?_,by fun_prop,⟨?_,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩; exact (h x hx).le
  · intro y hy
    by_contra! e
    obtain ⟨x,hx,t⟩ := example_2_1_6.2.2 (-1) (by norm_num) _
      (Ioo_mem_nhdsGT (lt_min one_pos (show 0 < 2-y by linarith)))
    have w : u x ≤ y := hy (mem_image_of_mem u (show x ∈ Ioc (0:ℝ) 1 from
      ⟨hx.1,(lt_min_iff.mp hx.2).1.le⟩))
    dsimp [u] at w; rw [t] at w; linarith [(lt_min_iff.mp hx.2).2]
  · rintro ⟨x,hx,e⟩; exact (h x hx).ne e
  · rintro _ ⟨x,_,rfl⟩; exact (exp_pos _).le
  · intro y hy
    exact ge_of_tendsto tendsto_exp_neg_atTop_nhds_zero
      ((eventually_gt_atTop 0).mono fun x hx => hy (mem_image_of_mem _ hx))
  · rintro ⟨x,_,e⟩; exact (exp_pos _).ne' e

-- @72:48-50 StrictIntermediateValues
theorem theorem_2_2_10 (p : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    Ioo (f a) (f b) ∪ Ioo (f b) (f a) ⊆ f '' Ioo a b :=
  union_subset (intermediate_value_Ioo p h) (intermediate_value_Ioo' p h)

-- @73:25-32 ContinuityFromAmbientDomainTest
theorem p073_l25 (s : S ⊆ T) (h : ∀ x ∈ S, ContinuousWithinAt f T x) :
    ContinuousOn f S := fun x hx => (h x hx).mono s

-- @73:34-38 UniformRadiusOnSet
abbrev definition_2_2_11 := @Lebl.BasicAnalysis1.Chapter03.definition_3_4_1

-- @73:39-74:6 DoubleIsUniform
theorem example_2_2_13 : UniformContinuous (fun x : ℝ => 2*x) := by
  simpa [two_mul] using (uniformContinuous_id.add uniformContinuous_id :
    UniformContinuous (fun x : ℝ => x+x))

-- @74:7-16 SquareOnSymmetricSegment
theorem example_2_2_14 (r : ℝ) : UniformContinuousOn (fun x : ℝ => x^2) (Icc (-r) r) :=
  isCompact_Icc.uniformContinuousOn_of_continuous (by fun_prop)

-- @74:17-22 UniformFailureCriterion
abbrev p074_l17 := @Lebl.BasicAnalysis1.Chapter03.p139_l08

-- @74:23-38 SquareNotUniformOnLine
theorem example_2_2_15 : ¬ UniformContinuous (fun x : ℝ => x^2) := example_3_4_2.2.2

-- @74:39-53 ReciprocalCosineNotUniform
theorem example_2_2_16 : ¬ UniformContinuousOn (fun x => cos (1/x)) (Ioc 0 1) := by
  apply p139_l08.mpr
  refine ⟨1,one_pos,fun δ d => ?_⟩
  have p := lt_min d (one_pos : (0:ℝ)<1)
  have pick (a : ℝ) := ((tendsto_inv_atTop_nhdsGT_zero.comp (phase a)).eventually
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 (min δ 1) from Ioo_mem_nhdsGT p)).exists
  obtain ⟨n,u⟩ := pick 0
  obtain ⟨m,v⟩ := pick π
  refine ⟨_,⟨u.1,(lt_min_iff.mp u.2).2.le⟩,_,⟨v.1,(lt_min_iff.mp v.2).2.le⟩,?_,?_⟩
  · rw [abs_lt]; constructor <;> linarith [u.1,v.1,(lt_min_iff.mp u.2).1,(lt_min_iff.mp v.2).1]
  · simp only [Function.comp_apply,one_div,inv_inv,cos_add_nat_mul_two_pi,cos_zero,cos_pi]
    norm_num

-- @75:3-4 CompactUniformity
abbrev theorem_2_2_12 := @Lebl.BasicAnalysis1.Chapter03.theorem_3_4_4

-- @75:51-52 UniformityOnSubsegments
theorem corollary_2_2_13 (h : ContinuousOn f S) (s : Icc a b ⊆ S) :
    UniformContinuousOn f (Icc a b) := theorem_2_2_12 (h.mono s)

-- @76:3-4 CosineAwayFromZero
theorem p076_l03 (p : 0 < a) : UniformContinuousOn (fun x => cos (1/x)) (Icc a 1) :=
  theorem_2_2_12 fun x hx => (exercise_2_2_23_i (p.trans_le hx.1).ne').continuousWithinAt

-- @76:9-12 MonotoneRangeCriterion
theorem theorem_2_2_14 (p : a ≤ b) (u : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    ContinuousOn f (Icc a b) ↔ f '' Icc a b = uIcc (f a) (f b) := by
  constructor
  · intro h
    rcases u with m|m
    · rw [uIcc_of_le (m (left_mem_Icc.mpr p) (right_mem_Icc.mpr p) p)]
      exact h.image_Icc_of_monotoneOn p m
    · rw [uIcc_of_ge (m (left_mem_Icc.mpr p) (right_mem_Icc.mpr p) p)]
      exact h.image_Icc_of_antitoneOn p m
  · intro e; exact orderContinuous u (by rw [e]; exact ordConnected_Icc)

-- @76:14-21 PlateauRefutesOpenRange
theorem p076_l14_counterexample :
    let u := fun x : ℝ => max x 1
    Monotone u ∧ u 0 ≠ u 2 ∧ Tendsto u (𝓝[>] 0) (𝓝 1) ∧ Tendsto u (𝓝[<] 2) (𝓝 2) ∧
      ¬ u '' Ioo 0 2 ⊆ Ioo 1 2 := by
  intro u
  have h : Continuous u := by unfold u; fun_prop
  refine ⟨fun _ _ e => max_le_max e le_rfl,by norm_num [u],?_,?_,?_⟩
  · simpa [u] using (h.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  · simpa [u] using (h.continuousAt (x := 2)).continuousWithinAt (s := Iio 2) |>.tendsto
  · intro e; have := e (mem_image_of_mem u (show (1:ℝ) ∈ Ioo 0 2 by norm_num)); norm_num [u] at this

-- @76:34-43 UniqueContinuousIncreasingInverse
theorem theorem_2_2_15 (p : a ≤ b) (u : StrictMonoOn f (Icc a b)) (h : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, InvOn g f (Icc a b) (Icc (f a) (f b)) ∧
      MapsTo g (Icc (f a) (f b)) (Icc a b) ∧ StrictMonoOn g (Icc (f a) (f b)) ∧
      ContinuousOn g (Icc (f a) (f b)) ∧
      ∀ k, LeftInvOn k f (Icc a b) → EqOn g k (Icc (f a) (f b)) := by
  rw [← h.image_Icc_of_monotoneOn p u.monotoneOn]
  obtain ⟨g,v,m⟩ := (p152_l05 (Or.inl u)).2
  have t := p152_l11 v.1
  refine ⟨g,v,m,t.1 u,orderContinuous (.inl (t.1 u).monotoneOn)
    (by rw [t.2.2]; exact ordConnected_Icc),?_⟩
  rintro k w _ ⟨x,hx,rfl⟩; exact (v.1 hx).trans (w hx).symm

-- @77:37-39 InverseSymmetry
theorem p077_l37 (h : InvOn g f S T) : InvOn f g T S := ⟨h.2,h.1⟩

-- @78:3-8 RootInvertsSquare
theorem example_2_2_17 (R : ℝ) (p : 0 ≤ R) :
    InvOn sqrt (fun x => x^2) (Icc 0 R) (Icc 0 (R^2)) ∧
    MapsTo sqrt (Icc 0 (R^2)) (Icc 0 R) ∧ MapsTo (fun x => x^2) (Icc 0 R) (Icc 0 (R^2)) :=
  ⟨⟨fun _ h => sqrt_sq h.1,fun _ h => sq_sqrt h.1⟩,
    fun y h => ⟨sqrt_nonneg _,(sqrt_le_iff.mpr ⟨p,h.2⟩)⟩,
    fun x h => ⟨sq_nonneg _,pow_le_pow_left₀ h.1 h.2 2⟩⟩

-- @78:9-16 AffineInverse
theorem example_2_2_18 :
    InvOn (fun y : ℝ => (y-4)/2) (fun x => 2*x+4) (Icc 0 2) (Icc 4 8) ∧
    MapsTo (fun y : ℝ => (y-4)/2) (Icc 4 8) (Icc 0 2) ∧
    MapsTo (fun x : ℝ => 2*x+4) (Icc 0 2) (Icc 4 8) := by
  refine ⟨⟨fun _ _ => by ring,fun _ _ => by ring⟩,?_,?_⟩ <;>
    rintro x ⟨h,k⟩ <;> constructor <;> linarith

-- @80:67-69 MaximumAttainment
theorem exercise_2_2_24 (e : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    ∃ x ∈ Icc a b, IsMaxOn f (Icc a b) x := (theorem_2_2_9 e h).2

-- @81:3-7 IntervalImages
theorem exercise_2_2_25 (i : OrdConnected S) (h : ContinuousOn f S) :
    OrdConnected (f '' S) ∧ (IsCompact S → IsCompact (f '' S)) :=
  ⟨(i.isPreconnected.image f h).ordConnected,fun k => k.image_of_continuousOn h⟩

-- @81:8-10 CancelIncreasingOuterFunction
theorem exercise_2_2_26 (m : StrictMono f) (h : Continuous (f ∘ g)) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact tendsto_order.mpr ⟨fun y hy => (h.continuousAt.eventually
    (lt_mem_nhds (m hy))).mono fun _ e => m.lt_iff_lt.mp e,
    fun y hy => (h.continuousAt.eventually (gt_mem_nhds (m hy))).mono fun _ e => m.lt_iff_lt.mp e⟩

-- @81:19-20 UniformSumAndDifference
theorem exercise_2_2_28_a (u : UniformContinuousOn f S) (v : UniformContinuousOn g S) :
    UniformContinuousOn (f+g) S ∧ UniformContinuousOn (f-g) S := by
  simp only [uniformContinuousOn_iff_restrict] at *
  exact ⟨u.add v,u.sub v⟩

-- @81:21-22 CompactUniformProduct
theorem exercise_2_2_28_b (k : IsCompact S) (u : UniformContinuousOn f S) (v : UniformContinuousOn g S) :
    UniformContinuousOn (f*g) S := k.uniformContinuousOn_of_continuous (u.continuousOn.mul v.continuousOn)

-- @81:23-25 CompactUniformQuotient
theorem exercise_2_2_28_c (k : IsCompact S) (u : UniformContinuousOn f S) (v : UniformContinuousOn g S)
    (p : ∀ x ∈ S, g x ≠ 0) : UniformContinuousOn (f/g) S :=
  k.uniformContinuousOn_of_continuous (u.continuousOn.div v.continuousOn p)

-- @81:26-28 NoncompactProductAndQuotientFailures
theorem exercise_2_2_28_d : UniformContinuous (id : ℝ → ℝ) ∧ UniformContinuous (fun _ : ℝ => (1:ℝ)) ∧
    (∀ x ∈ Ioo (0:ℝ) 1, x ≠ 0) ∧ ¬ UniformContinuous (fun x : ℝ => x*x) ∧
    ¬ UniformContinuousOn (fun x : ℝ => 1/x) (Ioo 0 1) :=
  ⟨uniformContinuous_id,uniformContinuous_const,fun _ h => h.1.ne',
    by simpa [sq] using example_2_2_15,example_3_4_3⟩

-- @81:29-31 CompactRangeControlForProductsAndRatios
theorem exercise_2_2_28_e (u : UniformContinuousOn f S) (v : UniformContinuousOn g S)
    (k : IsCompact T) (m : MapsTo f S T) {U : Set ℝ} (l : IsCompact U) (n : MapsTo g S U) :
    UniformContinuousOn (f*g) S ∧ (0 ∉ U → UniformContinuousOn (f/g) S) := by
  have w : UniformContinuousOn (fun x => (f x,g x)) S := by
    apply Metric.uniformContinuousOn_iff.mpr
    intro ε p
    obtain ⟨δ,d,h⟩ := Metric.uniformContinuousOn_iff.mp u ε p
    obtain ⟨η,e,k⟩ := Metric.uniformContinuousOn_iff.mp v ε p
    refine ⟨min δ η,lt_min d e,fun x hx y hy q => ?_⟩
    rw [Prod.dist_eq,max_lt_iff]
    exact ⟨h x hx y hy (lt_min_iff.mp q).1,k x hx y hy (lt_min_iff.mp q).2⟩
  have r : MapsTo (fun x => (f x,g x)) S (T ×ˢ U) := fun _ hx => ⟨m hx,n hx⟩
  exact ⟨((k.prod l).uniformContinuousOn_of_continuous (continuous_fst.mul continuous_snd).continuousOn).comp w r,
    fun z => ((k.prod l).uniformContinuousOn_of_continuous (continuous_fst.continuousOn.div
      continuous_snd.continuousOn fun x hx e => z (e ▸ hx.2))).comp w r⟩

-- @81:32-35 UniformComposition
abbrev exercise_2_2_29 := @UniformContinuousOn.comp

theorem closedIntervalGap (s : IsClosed S) (t : IsClosed T) (i : S.OrdConnected)
    (j : T.OrdConnected) (p : Disjoint S T) (x : a ∈ S) (y : b ∈ T) (e : a ≤ b) :
    ∃ δ > 0, ∀ u ∈ S, ∀ v ∈ T, δ ≤ v-u := by
  have l (u : ℝ) (hu : u ∈ S) : u < b :=
    lt_of_not_ge fun w => disjoint_left.mp p (i.out x hu ⟨e,w⟩) y
  have r (v : ℝ) (hv : v ∈ T) : a < v :=
    lt_of_not_ge fun w => disjoint_left.mp p x (j.out hv y ⟨w,e⟩)
  have U : BddAbove S := ⟨b,fun u hu => (l u hu).le⟩
  have V : BddBelow T := ⟨a,fun v hv => (r v hv).le⟩
  have m := s.csSup_mem ⟨a,x⟩ U
  have n := t.csInf_mem ⟨b,y⟩ V
  have w : sSup S < sInf T :=
    lt_of_not_ge fun h => disjoint_left.mp p (i.out x m ⟨(r _ n).le,h⟩) n
  exact ⟨_,sub_pos.mpr w,fun _ hu _ hv => sub_le_sub (csInf_le V hv) (le_csSup U hu)⟩

-- @81:37-39 UniformGluingOfSeparatedClosedIntervals
theorem exercise_2_2_30_a {ι : Type*} [Finite ι] (I : ι → Set ℝ)
    (c : ∀ i, IsClosed (I i)) (o : ∀ i, (I i).OrdConnected)
    (p : Pairwise (fun i j => Disjoint (I i) (I j))) (h : ∀ i, UniformContinuousOn f (I i)) :
    UniformContinuousOn f (⋃ i, I i) := by
  refine definition_3_4_1.mpr fun ε e => ?_
  have pair (i j : ι) : ∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ x ∈ I i, ∀ y ∈ I j, |x-y| < δ → |f x-f y| < ε := by
    by_cases eq : i = j
    · subst j
      obtain ⟨r,w,v⟩ := definition_3_4_1.mp (h i) ε e
      filter_upwards [Ioo_mem_nhdsGT w] with δ hd
      exact fun x hx y hy z => v x hx y hy (z.trans hd.2)
    rcases (I i).eq_empty_or_nonempty with z|⟨u,hu⟩
    · simp [z]
    rcases (I j).eq_empty_or_nonempty with z|⟨v,hv⟩
    · simp [z]
    rcases le_total u v with w|w
    · obtain ⟨r,k,l⟩ := closedIntervalGap (c i) (c j) (o i) (o j) (p eq) hu hv w
      filter_upwards [Ioo_mem_nhdsGT k] with δ hd
      intro x hx y hy z
      linarith [l x hx y hy,neg_le_abs (x-y),hd.2]
    · obtain ⟨r,k,l⟩ := closedIntervalGap (c j) (c i) (o j) (o i) (p (Ne.symm eq)) hv hu w
      filter_upwards [Ioo_mem_nhdsGT k] with δ hd
      intro x hx y hy z
      linarith [l y hy x hx,le_abs_self (x-y),hd.2]
  obtain ⟨δ,d,m⟩ := (eventually_mem_nhdsWithin.and
    (eventually_all.mpr fun i => eventually_all.mpr (pair i))).exists
  refine ⟨δ,d,fun x hx y hy => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  exact m i j x hi y hj

-- @81:40-41 OpenPiecesFailToGlue
theorem exercise_2_2_30_b :
    let u := fun x : ℝ => if x < 0 then (0:ℝ) else 1
    UniformContinuousOn u (Ioo (-1) 0) ∧ UniformContinuousOn u (Ioo 0 1) ∧
      ¬ UniformContinuousOn u (Ioo (-1) 0 ∪ Ioo 0 1) := by
  intro u
  refine ⟨(uniformContinuous_const (b := (0:ℝ))).uniformContinuousOn.congr
      (fun _ h => (if_pos h.2).symm),
    (uniformContinuous_const (b := (1:ℝ))).uniformContinuousOn.congr
      (fun _ h => (if_neg h.1.not_gt).symm),p139_l08.mpr ?_⟩
  refine ⟨1,one_pos,fun δ d => ?_⟩
  obtain ⟨x,p,q⟩ := exists_between (lt_min one_pos (half_pos d))
  rw [lt_min_iff] at q
  exact ⟨-x,Or.inl ⟨by linarith,by linarith⟩,x,Or.inr ⟨p,q.1⟩,
    by rw [abs_lt]; constructor <;> linarith,by norm_num [u,p,p.not_gt]⟩

-- @81:43-44 UniformFiniteEndpointLimits
theorem exercise_2_2_31_a (p : a < b) (u : UniformContinuousOn f (Ioo a b)) :
    (∃ l, Tendsto f (𝓝[>] a) (𝓝 l)) ∧ ∃ r, Tendsto f (𝓝[<] b) (𝓝 r) := by
  obtain ⟨g,_,l,r,_⟩ := (proposition_3_4_6 p).mp u
  refine ⟨⟨_,l.mono_left (nhdsWithin_le_iff.mpr ?_)⟩,⟨_,r.mono_left (nhdsWithin_le_iff.mpr ?_)⟩⟩
  · exact mem_of_superset (Ioo_mem_nhdsGT p) fun _ h => ⟨h,h.1.ne'⟩
  · exact mem_of_superset (Ioo_mem_nhdsLT p) fun _ h => ⟨h,h.2.ne⟩

-- @81:45-46 IdentityAtUnboundedEndpoint
theorem exercise_2_2_31_b : UniformContinuousOn (id : ℝ → ℝ) (Ioi 0) ∧
    ¬ ∃ l : ℝ, Tendsto id atTop (𝓝 l) := ⟨uniformContinuous_id.uniformContinuousOn,noFinite tendsto_id⟩

-- @81:47-49 UniformRayFromFiniteTail
theorem exercise_2_2_32 (h : ContinuousOn f (Ici a)) (t : Tendsto f atTop (𝓝 L)) :
    UniformContinuousOn f (Ici a) := by
  refine definition_3_4_1.mpr fun ε e => ?_
  obtain ⟨B,w⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp t _ (half_pos e))
  obtain ⟨δ,d,k⟩ := definition_3_4_1.mp (corollary_2_2_13 h
    (show Icc a (B+1) ⊆ Ici a from fun _ z => z.1)) ε e
  refine ⟨min δ 1,lt_min d one_pos,fun x hx y hy p => ?_⟩
  have q := abs_lt.mp (lt_min_iff.mp p).2
  by_cases z : B ≤ x ∧ B ≤ y
  · rw [← Real.dist_eq]
    exact (dist_triangle_right _ _ L).trans_lt (by linarith [w x z.1,w y z.2])
  · exact k x ⟨hx,by grind⟩ y ⟨hy,by grind⟩ (lt_min_iff.mp p).1

section Character
variable (u : Tendsto f (𝓝[≠] 0) (𝓝 1)) (h : ∀ x y, f (x+y) = f x*f y)
include u h

-- @81:58-59 CharacterPositivity
theorem exercise_2_2_33_a (x : ℝ) : 0 < f x := by
  have z := tendsto_nhds_unique ((exercise_2_2_12 u h).continuousAt.continuousWithinAt
    (s := ({0} : Set ℝ)ᶜ) (x := 0)).tendsto u
  have ne : f (x/2) ≠ 0 := by
    intro e; have t := h (x/2) (-(x/2)); simp [e,z] at t
  rw [← add_halves x,h]; exact mul_self_pos.mpr ne

theorem character (x : ℝ) : f x = exp (log (f 1)*x) := by
  have p := exercise_2_2_33_a u h
  obtain ⟨k,w⟩ := exercise_3_2_16 (f := fun y => log (f y))
    ((exercise_2_2_12 u h).continuousAt.log (p 0).ne')
    (fun y z => by rw [h,log_mul (p y).ne' (p z).ne'])
  rw [w 1,mul_one,← w x,exp_log (p x)]

-- @81:60-61 CharacterRationalScaling
theorem exercise_2_2_33_b (x : ℝ) (q : ℚ) : f (q*x) = f x ^ (q:ℝ) := by
  rw [character u h (q*x),rpow_def_of_pos (exercise_2_2_33_a u h x),character u h x,log_exp]
  congr 1; ring

-- @81:62-63 UnitCharacterConstant
theorem exercise_2_2_33_c (v : f 1 = 1) (x : ℝ) : f x = 1 := by
  rw [character u h x,v,log_one,zero_mul,exp_zero]

-- @82:3-11 ExpandingCharacter
theorem exercise_2_2_33_d (v : 1 < f 1) : StrictMono f ∧ Tendsto f atTop atTop ∧
    Tendsto f atBot (𝓝 0) := by
  have p := log_pos v
  have t : f = fun x => exp (log (f 1)*x) := funext (character u h)
  rw [t]
  exact ⟨fun _ _ e => exp_lt_exp.mpr (mul_lt_mul_of_pos_left e p),
    tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos p).mpr tendsto_id),
    tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos p).mpr tendsto_id)⟩
end Character

-- @82:12-13 DecreasingRangeCriterion
theorem exercise_2_2_34 (p : a ≤ b) (u : AntitoneOn f (Icc a b)) :
    ContinuousOn f (Icc a b) ↔ f '' Icc a b = uIcc (f a) (f b) :=
  theorem_2_2_14 p (Or.inr u)

abbrev LowerBoundAndAttainment := @p069_l04_lower
abbrev UpperBoundAndAttainment := @p069_l16
abbrev NarrowestBoundingStrip := @p069_l04
abbrev EndpointReassignmentRemovesBothExtrema := @example_2_2_10
abbrev CompactIntervalBoundedness := @theorem_2_2_8
abbrev AttainedCompactExtrema := @theorem_2_2_9
abbrev TwoNoncompactMissingExtrema := @example_2_2_12
abbrev StrictIntermediateValues := @theorem_2_2_10
abbrev ContinuityFromAmbientDomainTest := @p073_l25
abbrev UniformRadiusOnSet := @definition_2_2_11
abbrev DoubleIsUniform := @example_2_2_13
abbrev SquareOnSymmetricSegment := @example_2_2_14
abbrev UniformFailureCriterion := @p074_l17
abbrev SquareNotUniformOnLine := @example_2_2_15
abbrev ReciprocalCosineNotUniform := @example_2_2_16
abbrev CompactUniformity := @theorem_2_2_12
abbrev UniformityOnSubsegments := @corollary_2_2_13
abbrev CosineAwayFromZero := @p076_l03
abbrev MonotoneRangeCriterion := @theorem_2_2_14
abbrev PlateauRefutesOpenRange := @p076_l14_counterexample
abbrev UniqueContinuousIncreasingInverse := @theorem_2_2_15
abbrev InverseSymmetry := @p077_l37
abbrev RootInvertsSquare := @example_2_2_17
abbrev AffineInverse := @example_2_2_18
abbrev MaximumAttainment := @exercise_2_2_24
abbrev IntervalImages := @exercise_2_2_25
abbrev CancelIncreasingOuterFunction := @exercise_2_2_26
abbrev UniformSumAndDifference := @exercise_2_2_28_a
abbrev CompactUniformProduct := @exercise_2_2_28_b
abbrev CompactUniformQuotient := @exercise_2_2_28_c
abbrev NoncompactProductAndQuotientFailures := @exercise_2_2_28_d
abbrev CompactRangeControlForProductsAndRatios := @exercise_2_2_28_e
abbrev UniformComposition := @exercise_2_2_29
abbrev UniformGluingOfSeparatedClosedIntervals := @exercise_2_2_30_a
abbrev OpenPiecesFailToGlue := @exercise_2_2_30_b
abbrev UniformFiniteEndpointLimits := @exercise_2_2_31_a
abbrev IdentityAtUnboundedEndpoint := @exercise_2_2_31_b
abbrev UniformRayFromFiniteTail := @exercise_2_2_32
abbrev CharacterPositivity := @exercise_2_2_33_a
abbrev CharacterRationalScaling := @exercise_2_2_33_b
abbrev UnitCharacterConstant := @exercise_2_2_33_c
abbrev ExpandingCharacter := @exercise_2_2_33_d
abbrev DecreasingRangeCriterion := @exercise_2_2_34

end
end Trench.IntroductionToRealAnalysis.Chapter02
