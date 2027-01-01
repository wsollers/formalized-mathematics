import Trench.IntroductionToRealAnalysis.Chapter05.Profiles
import Trench.IntroductionToRealAnalysis.Chapter05.Regions
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Metric Real Bornology
open scoped Topology
variable {n m : ℕ} {D S : Set (E n)} {x : E n} {f g : E n → ℝ} {l b : ℝ}

theorem p312_l25 (x : E n) :
    (0 ≤ 1-∑ i, x i ^ 2 ↔ x ∈ closedBall 0 1) ∧
    (1-∑ i, x i ^ 2 ≠ 0 ↔ ‖x‖ ≠ 1) := by
  rw [← EuclideanSpace.real_norm_sq_eq,mem_closedBall,dist_zero_right]
  have := norm_nonneg x
  constructor
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h e <;> apply h <;> nlinarith

abbrev puncture (D : Set (E n)) (x : E n) := 𝓝[D \ {x}] x

def definition_5_2_1 (D : Set (E n)) (f : E n → ℝ) (x : E n) (b : ℝ) :=
  (puncture D x).NeBot ∧ Tendsto f (puncture D x) (𝓝 b)

theorem p312_l59 : definition_5_2_1 D f x b ↔ AccPt x (𝓟 D) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ y ∈ D, y ≠ x → ‖y-x‖ < δ → |f y-b| < ε := by
  rw [accPt_principal_iff_nhdsWithin,definition_5_2_1,puncture,Metric.tendsto_nhdsWithin_nhds]
  simp only [dist_eq_norm,Real.norm_eq_abs,Set.mem_sdiff,mem_singleton_iff,and_imp]

theorem theorem_5_2_2 (a : definition_5_2_1 D f x l) (c : definition_5_2_1 D f x b) : l=b := by
  letI := a.1; exact tendsto_nhds_unique a.2 c.2

theorem theorem_5_2_3 {F : Filter (E n)} (a : Tendsto f F (𝓝 l)) (c : Tendsto g F (𝓝 b)) :
    Tendsto (f+g) F (𝓝 (l+b)) ∧ Tendsto (f-g) F (𝓝 (l-b)) ∧
    Tendsto (f*g) F (𝓝 (l*b)) ∧ (b ≠ 0 → (∀ᶠ y in F, g y ≠ 0) ∧ Tendsto (f/g) F (𝓝 (l/b))) :=
  ⟨a.add c,a.sub c,a.mul c,fun h => ⟨c.eventually (eventually_ne_nhds h),a.div c h⟩⟩

def definition_5_2_4 (D : Set (E n)) (f : E n → ℝ) (x : E n) (positive : Bool) :=
  (puncture D x).NeBot ∧ Tendsto f (puncture D x) (if positive then atTop else atBot)

abbrev far (D : Set (E n)) := cobounded (E n) ⊓ 𝓟 D

def definition_5_2_5 (D : Set (E n)) (f : E n → ℝ) (l : ℝ) :=
  ¬ IsBounded D ∧ Tendsto f (far D) (𝓝 l)

theorem p317_l59 : definition_5_2_5 D f l ↔ ¬IsBounded D ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ D, R ≤ ‖x‖ → |f x-l| < ε := by
  rw [definition_5_2_5,Metric.tendsto_nhds]
  refine and_congr_right fun _ => forall_congr' fun ε => forall_congr' fun _ => ?_
  rw [Filter.Eventually,far,mem_inf_principal,Filter.hasBasis_cobounded_norm.mem_iff]
  simp only [true_and,subset_def,mem_setOf_eq,Real.dist_eq]
  exact exists_congr fun _ => forall_congr' fun _ => ⟨fun h a b => h b a,fun h a b => h b a⟩

abbrev p319_l13 := @theorem_5_2_3

def definition_5_2_6 (D : Set (E n)) (f : E n → ℝ) (x : E n) :=
  x ∈ D ∧ definition_5_2_1 D f x (f x)

theorem p319_l20 :
    definition_5_2_6 D f x ↔ x ∈ D ∧ AccPt x (𝓟 D) ∧ ContinuousWithinAt f D x := by
  rw [definition_5_2_6,definition_5_2_1,accPt_principal_iff_nhdsWithin,
    ← continuousWithinAt_sdiff_self]
  rfl

theorem theorem_5_2_7 (h : x ∈ D) (a : AccPt x (𝓟 D)) :
    definition_5_2_6 D f x ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ y ∈ D, ‖y-x‖ < δ → |f y-f x| < ε := by
  rw [definition_5_2_6,and_iff_right h,definition_5_2_1,
    and_iff_right (accPt_principal_iff_nhdsWithin.mp a)]
  change ContinuousWithinAt f (D \ {x}) x ↔ _
  rw [continuousWithinAt_sdiff_self,Metric.continuousWithinAt_iff]
  simp only [dist_eq_norm,Real.norm_eq_abs]

def p320_l13 (f : E n → ℝ) (D S : Set (E n)) := ∀ x ∈ S, definition_5_2_6 D f x

theorem theorem_5_2_8_corrected {T : Set (E n)} (a : p320_l13 f D S) (c : p320_l13 g T S)
    (u : ∀ x ∈ S, AccPt x (𝓟 (D ∩ T))) :
    p320_l13 (f+g) (D ∩ T) S ∧ p320_l13 (f-g) (D ∩ T) S ∧
    p320_l13 (f*g) (D ∩ T) S ∧ p320_l13 (f/g) ((D ∩ T) ∩ {x | g x ≠ 0}) (S ∩ {x | g x ≠ 0}) := by
  have m (x) (hx : x ∈ S) : x ∈ D ∩ T := ⟨(a x hx).1,(c x hx).1⟩
  have p (x) (hx : x ∈ S) : ContinuousWithinAt f (D ∩ T) x :=
    (p319_l20.mp (a x hx)).2.2.mono inter_subset_left
  have q (x) (hx : x ∈ S) : ContinuousWithinAt g (D ∩ T) x :=
    (p319_l20.mp (c x hx)).2.2.mono inter_subset_right
  refine ⟨fun x h => p319_l20.mpr ⟨m x h,u x h,(p x h).add (q x h)⟩,
    fun x h => p319_l20.mpr ⟨m x h,u x h,(p x h).sub (q x h)⟩,
    fun x h => p319_l20.mpr ⟨m x h,u x h,(p x h).mul (q x h)⟩,?_⟩
  rintro x ⟨hx,hg⟩
  refine p319_l20.mpr ⟨⟨m x hx,hg⟩,?_,((p x hx).div (q x hx) hg).mono inter_subset_left⟩
  have v : {z | g z ≠ 0} ∈ 𝓝[(D ∩ T) \ {x}] x :=
    ((q x hx).mono sdiff_subset).tendsto.eventually (eventually_ne_nhds hg)
  rw [accPt_principal_iff_nhdsWithin,
    show ((D ∩ T) ∩ {z | g z ≠ 0}) \ {x} = ((D ∩ T) \ {x}) ∩ {z | g z ≠ 0} by
      ext; simp [and_assoc,and_left_comm,and_comm],nhdsWithin_inter_of_mem' v]
  exact accPt_principal_iff_nhdsWithin.mp (u x hx)

theorem p321_l07 (_h : AccPt x (𝓟 S)) (G : E n → E m) (y : E m) :
    Tendsto G (𝓝[S \ {x}] x) (𝓝 y) ↔ ∀ i, Tendsto (fun z => G z i) (𝓝[S \ {x}] x) (𝓝 (y i)) := by
  rw [(PiLp.homeomorph 2 (fun _ : Fin m => ℝ)).isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds

theorem p321_l17 {G : E n → E m} :
    ContinuousWithinAt G D x ↔ ∀ i, ContinuousWithinAt (fun y => G y i) D x := by
  rw [ContinuousWithinAt,(PiLp.homeomorph 2 (fun _ : Fin m => ℝ)).isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds

theorem theorem_5_2_9_corrected (G : E n → E m) (y : E m) (h : AccPt x (𝓟 D)) :
    ((∀ i, definition_5_2_1 D (fun z => G z i) x (y i)) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ D, z ≠ x → ‖z-x‖ < δ → ‖G z-y‖ < ε) ∧
    (x ∈ D → ((∀ i, definition_5_2_6 D (fun z => G z i) x) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ D, ‖z-x‖ < δ → ‖G z-G x‖ < ε)) := by
  constructor
  · simp only [definition_5_2_1,and_iff_right (accPt_principal_iff_nhdsWithin.mp h),puncture]
    rw [← p321_l07 h G y,
      Metric.tendsto_nhdsWithin_nhds]
    simp only [Set.mem_sdiff,mem_singleton_iff,and_imp,dist_eq_norm]
  · intro hx
    simp only [p319_l20,hx,h,true_and]
    rw [← p321_l17,Metric.continuousWithinAt_iff]
    simp only [dist_eq_norm]

theorem theorem_5_2_9_counterexample (x : E 2) :
    let G := fun _ : E 2 => (0 : E 2)
    (∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ z ∈ ({x} : Set (E 2)), ‖z-x‖ < δ → ‖G z-G x‖ < ε) ∧
    ¬definition_5_2_1 {x} (fun z => G z 0) x 0 ∧ ¬definition_5_2_6 {x} (fun z => G z 0) x := by
  intro G
  have a : ¬ AccPt x (𝓟 ({x} : Set (E 2))) :=
    fun h => Set.Infinite.of_accPt h (finite_singleton x)
  exact ⟨fun ε e => ⟨1,one_pos,fun z _ _ => by simpa [G] using e⟩,
    fun h => a (p312_l59.mp h).1,fun h => a (p319_l20.mp h).2.1⟩

theorem theorem_5_2_10 {G : E m → E n} {U : Set (E m)} {z : E m}
    (hz : z ∈ U ∩ G ⁻¹' D) (h : AccPt z (𝓟 (U ∩ G ⁻¹' D)))
    (a : ∀ i, definition_5_2_6 U (fun w => G w i) z) (c : definition_5_2_6 D f (G z)) :
    definition_5_2_6 (U ∩ G ⁻¹' D) (f ∘ G) z := by
  have q : ContinuousWithinAt G U z := p321_l17.mpr fun i => (p319_l20.mp (a i)).2.2
  exact p319_l20.mpr ⟨hz,h,(p319_l20.mp c).2.2.comp (q.mono inter_subset_left) fun _ w => w.2⟩

def p323_l41 (f : E n → ℝ) (S : Set (E n)) := (BddBelow (f '' S),BddAbove (f '' S))

theorem p323_l43 (s : S.Nonempty) (b : BddBelow (f '' S)) (a : BddAbove (f '' S)) :
    IsGLB (f '' S) (sInf (f '' S)) ∧ IsLUB (f '' S) (sSup (f '' S)) :=
  ⟨isGLB_csInf (s.image f) b,isLUB_csSup (s.image f) a⟩

theorem theorem_5_2_11 (k : IsCompact S) (h : ContinuousOn f S) :
    BddBelow (f '' S) ∧ BddAbove (f '' S) :=
  ⟨(k.image_of_continuousOn h).bddBelow,(k.image_of_continuousOn h).bddAbove⟩

theorem theorem_5_2_12_counterexample :
    IsCompact (∅ : Set (E 2)) ∧ ContinuousOn (fun _ : E 2 => (0:ℝ)) ∅ ∧
    ¬∃ x : E 2, x ∈ (∅ : Set (E 2)) := by simp

theorem theorem_5_2_12_corrected (k : IsCompact S) (h : ContinuousOn f S) (s : S.Nonempty) :
    (∃ x ∈ S, f x = sInf (f '' S)) ∧ ∃ y ∈ S, f y = sSup (f '' S) := by
  have c := k.image_of_continuousOn h
  exact ⟨c.isClosed.csInf_mem (s.image f) c.bddBelow,c.isClosed.csSup_mem (s.image f) c.bddAbove⟩

theorem theorem_5_2_13 {a b : E n} {u : ℝ} (r : definition_5_1_21 S)
    (h : ContinuousOn f S) (ha : a ∈ S) (hb : b ∈ S) (l : f a < u) (k : u < f b) :
    ∃ c ∈ S, f c = u := (exercise_5_1_30 r).intermediate_value ha hb h ⟨l.le,k.le⟩

abbrev p324_l14 := @Metric.uniformContinuousOn_iff

abbrev theorem_5_2_14 := @IsCompact.uniformContinuousOn_of_continuous

abbrev exercise_5_2_2 := @theorem_5_2_2

def exercise_5_2_6_a (D : Set (E n)) (f : E n → ℝ) :=
  ¬IsBounded D ∧ ∀ M : ℝ, ∃ R, ∀ x ∈ D, R < ‖x‖ → M < f x

def exercise_5_2_6_b (D : Set (E n)) (f : E n → ℝ) :=
  ¬IsBounded D ∧ ∀ M : ℝ, ∃ R, ∀ x ∈ D, R < ‖x‖ → f x < M

abbrev exercise_5_2_12 := @theorem_5_2_11

abbrev exercise_5_2_13_corrected := @theorem_5_2_12_corrected

abbrev exercise_5_2_14 := @theorem_5_2_14

theorem exercise_5_2_15 (hx : x ∈ D) (a : AccPt x (𝓟 D)) :
    definition_5_2_6 D f x ↔ ∀ u : ℕ → E n, (∀ j, u j ∈ D) →
      Tendsto u atTop (𝓝 x) → Tendsto (f ∘ u) atTop (𝓝 (f x)) := by
  rw [definition_5_2_6,and_iff_right hx,definition_5_2_1,
    and_iff_right (accPt_principal_iff_nhdsWithin.mp a)]
  change ContinuousWithinAt f (D \ {x}) x ↔ _
  rw [continuousWithinAt_sdiff_self]
  constructor
  · exact fun h u hu t => h.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨t,Eventually.of_forall hu⟩)
  · intro h
    rw [ContinuousWithinAt,tendsto_nhdsWithin_iff_subtype hx,tendsto_nhds_iff_seq_tendsto]
    intro u hu
    exact h (fun j => (u j).val) (fun j => (u j).property)
      ((continuous_subtype_val.tendsto _).comp hu)

abbrev NaturalRootAndReciprocalDomains := @p312_l25 -- 312:25-51
abbrev LimitRelativeToTheActualDomain := @definition_5_2_1 -- 312:55-62
abbrev DeletedRadiusTest := @p312_l59 -- 312:59-62
abbrev RelativeLimitUniqueness := @theorem_5_2_2 -- 315:5-5
abbrev ArithmeticOnACommonApproach := @theorem_5_2_3 -- 315:35-63
abbrev RelativeInfiniteLimits := @definition_5_2_4 -- 316:4-18
abbrev RadialLimitWithinDomain := @definition_5_2_5 -- 317:55-64
abbrev WeakOuterRadiusCriterion := @p317_l59 -- 317:59-64
abbrev ArithmeticOutsideLargeBalls := @p319_l13 -- 319:13-16
abbrev RelativeContinuityAtAccumulationPoints := @definition_5_2_6 -- 319:20-23
abbrev DomainMembershipAndTheAccumulationConvention := @p319_l20 -- 319:20-320:12
abbrev ContinuityRadiusTest := @theorem_5_2_7 -- 320:3-12
abbrev ContinuityOnASubsetOfTheDomain := @p320_l13 -- 320:13-13
abbrev ArithmeticAtCommonAccumulationPoints := @theorem_5_2_8_corrected -- 321:3-4
abbrev VectorLimitsCoordinatewise := @p321_l07 -- 321:7-17
abbrev ComponentwiseRelativeContinuity := @p321_l17 -- 321:10-17
abbrev VectorNormTestsAtDomainAccumulationPoints := @theorem_5_2_9_corrected -- 321:20-34
abbrev VacuousVectorTestOnASingleton := @theorem_5_2_9_counterexample -- 321:20-34
abbrev CompositeOnItsNaturalDomain := @theorem_5_2_10 -- 321:37-322:31
abbrev BoundsOfTheImage := @p323_l41 -- 323:41-45
abbrev ImageExtremaAsBounds := @p323_l43 -- 323:42-44
abbrev CompactBoundedImage := @theorem_5_2_11 -- 323:46-47
abbrev EmptyImageCannotAttainBounds := @theorem_5_2_12_counterexample -- 323:48-58
abbrev NonemptyCompactExtrema := @theorem_5_2_12_corrected -- 323:48-58
abbrev IntermediateValuesOnRegions := @theorem_5_2_13 -- 323:60-324:13
abbrev UniformRadiusTest := @p324_l14 -- 324:14-20
abbrev UniformContinuityOnCompactSets := @theorem_5_2_14 -- 324:23-24
abbrev RelativeUniquenessProof := @exercise_5_2_2 -- 325:15-16
abbrev PositiveRadialEscape := @exercise_5_2_6_a -- 326:13-14
abbrev NegativeRadialEscape := @exercise_5_2_6_b -- 326:13-14
abbrev BoundednessProof := @exercise_5_2_12 -- 326:38-39
abbrev AttainmentWithNonemptySet := @exercise_5_2_13_corrected -- 326:40-41
abbrev UniformContinuityProof := @exercise_5_2_14 -- 326:42-43
abbrev SequentialRelativeContinuity := @exercise_5_2_15 -- 326:44-47

end Trench.IntroductionToRealAnalysis.Chapter05
