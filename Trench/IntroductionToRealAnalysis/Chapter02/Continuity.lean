import Trench.IntroductionToRealAnalysis.Chapter02.Escape
import Trench.IntroductionToRealAnalysis.Chapter02.Envelopes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! §2.2. Continuity includes existence of the indicated domain germ. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Filter Topology Real
variable {f g : ℝ → ℝ} {a b c L : ℝ} {D S : Set ℝ}

-- @63:16-18 InteriorContinuity
def definition_2_2_1_a (D : Set ℝ) (f : ℝ → ℝ) (c : ℝ) := D ∈ 𝓝 c ∧ ContinuousAt f c

-- @63:19-21 LeftContinuity
def definition_2_2_1_b (D : Set ℝ) (f : ℝ → ℝ) (c : ℝ) :=
  D ∈ 𝓝[≤] c ∧ ContinuousWithinAt f (Iic c) c

-- @63:22-24 RightContinuity
def definition_2_2_1_c (D : Set ℝ) (f : ℝ → ℝ) (c : ℝ) :=
  D ∈ 𝓝[≥] c ∧ ContinuousWithinAt f (Ici c) c

-- @63:29-34 InteriorRadius
theorem theorem_2_2_2_a : definition_2_2_1_a D f c ↔ D ∈ 𝓝 c ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x⦄, |x-c| < δ → |f x-f c| < ε := by
  simp only [definition_2_2_1_a,Metric.continuousAt_iff,Real.dist_eq]

-- @63:35-38 RightRadius
theorem theorem_2_2_2_b : definition_2_2_1_c D f c ↔ D ∈ 𝓝[≥] c ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x⦄, c ≤ x → |x-c| < δ → |f x-f c| < ε := by
  simp only [definition_2_2_1_c,Metric.continuousWithinAt_iff,mem_Ici,Real.dist_eq]

-- @63:39-42 LeftRadius
theorem theorem_2_2_2_c : definition_2_2_1_b D f c ↔ D ∈ 𝓝[≤] c ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x⦄, x ≤ c → |x-c| < δ → |f x-f c| < ε := by
  simp only [definition_2_2_1_b,Metric.continuousWithinAt_iff,mem_Iic,Real.dist_eq]

-- @78:18-19 AllRelativeRadii
theorem exercise_2_2_1 : ContinuousWithinAt f S c ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x⦄, x ∈ S → |x-c| < δ → |f x-f c| < ε := by
  simp only [Metric.continuousWithinAt_iff,Real.dist_eq]

-- @78:20-25 JoinContinuousSides
theorem exercise_2_2_2 : ContinuousAt f c ↔
    Tendsto f (𝓝[<] c) (𝓝 (f c)) ∧ Tendsto f (𝓝[>] c) (𝓝 (f c)) :=
  continuousAt_iff_punctured_nhds.trans theorem_2_1_6

-- @63:43-46 ContinuityFromBothDomainGerms
theorem p063_l43 : definition_2_2_1_a D f c ↔
    definition_2_2_1_b D f c ∧ definition_2_2_1_c D f c := by
  unfold definition_2_2_1_a definition_2_2_1_b definition_2_2_1_c ContinuousWithinAt ContinuousAt
  rw [← nhdsLE_sup_nhdsGE c,mem_sup,tendsto_sup]
  tauto

def broken (x : ℝ) := if x < 1 then x^2 else x+1

-- @63:47-64:20 QuadraticAndLineTraces
theorem example_2_2_1 :
    ContinuousOn broken (Iio 1) ∧ ContinuousOn broken (Ici 1) ∧
    Tendsto broken (𝓝[<] 1) (𝓝 1) ∧ broken 1 = 2 ∧ broken 0 = 0 ∧ broken 2 = 3 := by
  refine ⟨(continuous_id.pow 2).continuousOn.congr fun x hx => if_pos hx,
    (continuous_id.add continuous_const).continuousOn.congr fun x hx => if_neg (not_lt.mpr hx),
    ?_,by norm_num [broken],by norm_num [broken],by norm_num [broken]⟩
  have t := ((theorem_2_1_6.mp (approach 1)).1.pow 2)
  rw [one_pow] at t
  exact t.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun x h => (if_pos h).symm)

-- @64:31-65:7 ComponentwiseIntervalContinuity
def definition_2_2_3 {ι : Type*} (I : ι → Set ℝ) (f : ℝ → ℝ) :=
  ∀ i, ContinuousOn f (I i)

-- @65:8-21 RootOnClosedRay
theorem example_2_2_2 : ContinuousOn sqrt (Ici 0) := continuous_sqrt.continuousOn

-- @65:22-28 ReciprocalSineOnNonintegers
theorem example_2_2_3 (x : ℝ) : (sin (π*x) ≠ 0 ↔ ∀ n : ℤ, x ≠ n) ∧
    (sin (π*x) ≠ 0 → ContinuousAt (fun t => 1/sin (π*t)) x) := by
  refine ⟨?_,fun h => continuousAt_const.div (Real.continuous_sin.continuousAt.comp (continuousAt_const.mul continuousAt_id)) h⟩
  rw [(p040_l31 _).2,mul_comm π]
  exact forall_congr' fun _ => not_congr (mul_left_inj' Real.pi_ne_zero)

-- @65:29-31 JumpPreventsContinuityAcrossTheJoin
theorem p065_l29 {I : Set ℝ} (h : I ∈ 𝓝 (1:ℝ)) : ¬ ContinuousOn broken I := by
  intro t
  have u := (t 1 (mem_of_mem_nhds h)).continuousAt h
  have e := tendsto_nhds_unique (u.tendsto.mono_left nhdsWithin_le_nhds)
    example_2_2_1.2.2.1
  norm_num [broken] at e

-- @65:32-38 PiecewiseContinuous
def definition_2_2_4 (f : ℝ → ℝ) (a b : ℝ) :=
  (∀ c ∈ Ico a b, ∃ l, Tendsto f (𝓝[>] c) (𝓝 l)) ∧
  (∀ c ∈ Ioc a b, ∃ l, Tendsto f (𝓝[<] c) (𝓝 l)) ∧
  {c ∈ Ioo a b | ¬ ContinuousAt f c}.Finite

-- @65:39-40 JumpIncludingEndpointDefect
def p065_l39 (f : ℝ → ℝ) (a b c : ℝ) :=
  c ∈ Icc a b ∧ (a < c → ∃ l, Tendsto f (𝓝[<] c) (𝓝 l)) ∧
    (c < b → ∃ l, Tendsto f (𝓝[>] c) (𝓝 l)) ∧ ¬ ContinuousWithinAt f (Icc a b) c

-- @66:16-29 OscillationIsNotAJump
theorem example_2_2_5 :
    let u := fun x : ℝ => sin (1/x)
    ContinuousOn u {0}ᶜ ∧ (¬ ∃ l, Tendsto u (𝓝[<] 0) (𝓝 l)) ∧
      (¬ ∃ l, Tendsto u (𝓝[>] 0) (𝓝 l)) ∧ ∀ r : ℝ, 0 < r →
        ¬ definition_2_2_4 u (-r) 0 ∧ ¬ definition_2_2_4 u (-r) r ∧ ¬ definition_2_2_4 u 0 r := by
  have l : ¬ ∃ t, Tendsto (fun x : ℝ => sin (1/x)) (𝓝[<] 0) (𝓝 t) := by
    rintro ⟨t,h⟩
    exact exercise_2_1_17_c ⟨t,by simpa [Function.comp_def,one_div] using h.comp tendsto_inv_atBot_nhdsLT_zero⟩
  exact ⟨Real.continuous_sin.comp_continuousOn (continuousOn_const.div continuousOn_id fun _ h => h),l,sinNoRight,
    fun r h => ⟨fun t => l (t.2.1 0 ⟨neg_lt_zero.mpr h,le_rfl⟩),
      fun t => sinNoRight (t.1 0 ⟨neg_nonpos.mpr h.le,h⟩),
      fun t => sinNoRight (t.1 0 ⟨le_rfl,h⟩)⟩⟩

theorem arithmeticOnPiece (u : ContinuousOn f S) (v : ContinuousOn g S) :
    ContinuousOn (f+g) S ∧ ContinuousOn (f-g) S ∧ ContinuousOn (f*g) S ∧
    ContinuousOn (f/g) {x ∈ S | g x ≠ 0} :=
  ⟨u.add v,u.sub v,u.mul v,(u.mono (fun _ e => e.1)).div (v.mono fun _ e => e.1) fun _ e => e.2⟩

-- @66:31-32 ContinuousArithmeticOnSet
theorem theorem_2_2_5 {ι : Type*} {I : ι → Set ℝ} (u : definition_2_2_3 I f)
    (v : definition_2_2_3 I g) :
    definition_2_2_3 I (f+g) ∧ definition_2_2_3 I (f-g) ∧ definition_2_2_3 I (f*g) ∧
    definition_2_2_3 (fun i => {x ∈ I i | g x ≠ 0}) (f/g) :=
  ⟨fun i => (arithmeticOnPiece (u i) (v i)).1,
    fun i => (arithmeticOnPiece (u i) (v i)).2.1,
    fun i => (arithmeticOnPiece (u i) (v i)).2.2.1,
    fun i => (arithmeticOnPiece (u i) (v i)).2.2.2⟩

-- @66:33-67:3 RationalWithPoleAtNegativeOne
theorem example_2_2_6 (e : c ≠ -1) :
    ContinuousAt (fun x : ℝ => (9-x^2)/(x+1)) c := by fun_prop (disch := intro h; apply e; linarith)

-- @67:12-14 RemovableDefect
def p067_l12_defect (D : Set ℝ) (f : ℝ → ℝ) (c : ℝ) :=
  ¬ definition_2_2_1_a D f c ∧ ∃ L, definition_2_1_2 D f c L

-- @67:12-23 FillRemovableDefect
theorem p067_l12 (h : Tendsto f (𝓝[≠] c) (𝓝 L)) :
    ContinuousAt (fun x => if x = c then L else f x) c := by
  rw [continuousAt_iff_punctured_nhds,if_pos rfl]
  exact h.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun x e => (if_neg e).symm)

-- @67:24-33 OnlyDampedSineIsRemovable
theorem example_2_2_7 :
    ContinuousAt (fun x : ℝ => x*sin (1/x)) 0 ∧
      ¬ ∃ l, Tendsto (fun x : ℝ => sin (1/x)) (𝓝[≠] 0) (𝓝 l) :=
  ⟨continuousAt_iff_punctured_nhds.mpr (by simpa using example_2_1_6.1),example_2_1_6.2.1⟩

-- @67:39-42 CompositeWithNaturalDomain
def definition_2_2_6 (D E : Set ℝ) (f g : ℝ → ℝ) := (E ∩ g ⁻¹' D, f ∘ g)

-- @68:3-21 LogarithmAndReciprocalCompositions
theorem example_2_2_8 (x : ℝ) :
    (0 < 1/(1-x^2) ↔ x ∈ Ioo (-1) 1) ∧
    (0 < x ∧ 1-(log x)^2 ≠ 0 ↔ 0 < x ∧ x ≠ 1/exp 1 ∧ x ≠ exp 1) := by
  have z (r : ℝ) : 1-r^2 = 0 ↔ r = -1 ∨ r = 1 := by
    rw [show 1-r^2 = (1+r)*(1-r) by ring,mul_eq_zero]; grind
  constructor
  · rw [one_div,inv_pos,mem_Ioo]; constructor
    · intro; constructor <;> nlinarith
    · rintro ⟨u,v⟩; nlinarith
  · apply and_congr_right; intro h
    have eq (y : ℝ) : log x = y ↔ x = exp y := by
      constructor
      · rintro rfl; exact (exp_log h).symm
      · intro e; rw [e,log_exp]
    simp [Ne,z,eq,exp_neg,one_div]

-- @68:23-24 CompositionAtInteriorImage
theorem theorem_2_2_7 (h : ContinuousAt g c) (u : definition_2_2_1_a D f (g c)) :
    definition_2_2_1_a (g ⁻¹' D) (f ∘ g) c := ⟨h u.1,u.2.comp h⟩

-- @68:43-54 RootOfRatioWithLeftEndpoints
theorem example_2_2_9 :
    let D := Iic (-3:ℝ) ∪ Ioc (-1) 3
    (∀ x ∈ D, 0 ≤ (9-x^2)/(x+1)) ∧ ContinuousOn (fun x : ℝ => √((9-x^2)/(x+1))) D := by
  constructor
  · rintro x (h|⟨u,v⟩)
    · change x ≤ -3 at h; exact div_nonneg_of_nonpos (by nlinarith) (by linarith)
    · exact div_nonneg (by nlinarith) (by linarith)
  · intro x hx
    have ne : x ≠ -1 := by simp only [mem_union,mem_Iic,mem_Ioc] at hx; grind
    exact (example_2_2_6 ne).sqrt.continuousWithinAt

-- @68:43-54 ExactRadicalRatioDomain
theorem p068_l43 (x : ℝ) :
    (x ≠ -1 ∧ 0 ≤ (9-x^2)/(x+1)) ↔ x ∈ Iic (-3:ℝ) ∪ Ioc (-1) 3 := by
  constructor
  · rintro ⟨ne,h⟩
    rcases ne.lt_or_gt with p|p
    · rw [le_div_iff_of_neg (by linarith : x+1 < 0)] at h
      exact Or.inl (show x ≤ -3 by nlinarith)
    · rw [le_div_iff₀ (by linarith : 0 < x+1)] at h
      exact Or.inr ⟨p,by nlinarith⟩
  · intro h
    exact ⟨by rintro rfl; norm_num at h,example_2_2_9.1 x h⟩

-- @78:28-29 RootOnlyRightAtZero
theorem exercise_2_2_3_a : definition_2_2_1_c (Ici 0) sqrt 0 ∧
    ¬ definition_2_2_1_b (Ici 0) sqrt 0 :=
  ⟨⟨self_mem_nhdsWithin,continuous_sqrt.continuousAt.continuousWithinAt⟩,
    fun h => noLeftRoot (nhdsWithin_mono _ Iio_subset_Iic_self h.1)⟩

-- @78:30-31 RootAtPositivePoint
theorem exercise_2_2_3_b (p : 0 < c) : definition_2_2_1_a (Ici 0) sqrt c :=
  ⟨Ici_mem_nhds p,continuous_sqrt.continuousAt⟩

-- @78:32-34 NeitherSideForMissingReciprocal
theorem exercise_2_2_3_c : ¬ definition_2_2_1_b {0}ᶜ (fun x => 1/x) 0 ∧
    ¬ definition_2_2_1_c {0}ᶜ (fun x => 1/x) 0 :=
  ⟨fun h => (mem_of_mem_nhdsWithin (mem_Iic.mpr le_rfl) h.1) rfl,fun h => (mem_of_mem_nhdsWithin (mem_Ici.mpr le_rfl) h.1) rfl⟩

-- @78:35-36 SquareEverywhere
theorem exercise_2_2_3_d : Continuous (fun x : ℝ => x^2) := continuous_id.pow 2

theorem wrongPatch {u : ℝ → ℝ} {F : Filter ℝ} [F.NeBot] (m : {0}ᶜ ∈ F)
    (h : Tendsto u F (𝓝 0)) : ¬ Tendsto (fun x => if x ≠ 0 then u x else 1) F (𝓝 1) := by
  intro t
  exact zero_ne_one (tendsto_nhds_unique h (t.congr' (eventuallyEq_of_mem m fun _ e => if_pos e)))

-- @78:37-42 WrongDampedSinePatch
theorem exercise_2_2_3_e :
    let u := fun x : ℝ => if x ≠ 0 then x*sin (1/x) else 1
    ¬ ContinuousWithinAt u (Iio 0) 0 ∧ ¬ ContinuousWithinAt u (Ioi 0) 0 := by
  intro u
  have e : u 0 = 1 := by simp [u]
  rw [ContinuousWithinAt,ContinuousWithinAt,e]
  obtain ⟨l,r⟩ := theorem_2_1_6.mp example_2_1_6.1
  exact ⟨wrongPatch (mem_of_superset self_mem_nhdsWithin fun _ h => ne_of_lt h) l,
    wrongPatch (mem_of_superset self_mem_nhdsWithin fun _ h => ne_of_gt h) r⟩

-- @78:43-48 CorrectDampedSinePatch
theorem exercise_2_2_3_f :
    ContinuousAt (fun x : ℝ => if x ≠ 0 then x*sin (1/x) else 0) 0 := by
  simpa only [ite_not] using p067_l12 example_2_1_6.1

-- @78:49-60 NeitherSideForAsymmetricPatch
theorem exercise_2_2_3_g :
    let u := fun x : ℝ => if x ≠ 0 then (x+|x| * (1+x))/x * sin (1/x) else 1
    ¬ ContinuousWithinAt u (Iio 0) 0 ∧ ¬ ContinuousWithinAt u (Ioi 0) 0 := by
  intro u
  have e : u 0 = 1 := by simp [u]
  rw [ContinuousWithinAt,ContinuousWithinAt,e]
  refine ⟨wrongPatch (mem_of_superset self_mem_nhdsWithin fun _ h => ne_of_lt h)
    example_2_1_9.1,fun h => example_2_1_9.2 ⟨_,h.congr' ?_⟩⟩
  filter_upwards [self_mem_nhdsWithin] with x (e : 0 < x) using if_pos e.ne'

-- @561:87-87 LeftTraceDiffersFromAssignedValue
theorem answer_2_2_3_g_counterexample :
    let u := fun x : ℝ => if x ≠ 0 then (x+|x| * (1+x))/x * sin (1/x) else 1
    Tendsto u (𝓝[<] 0) (𝓝 0) ∧ u 0 ≠ 0 := by
  intro u
  refine ⟨example_2_1_9.1.congr' ?_,by simp [u]⟩
  filter_upwards [self_mem_nhdsWithin] with x (h : x < 0) using (if_pos h.ne).symm

-- @78:61-69 EightIntervalsForBrokenGraph
theorem exercise_2_2_4 :
    ContinuousOn broken (Ico 0 1) ∧ ContinuousOn broken (Ioo 0 1) ∧
    ¬ ContinuousOn broken (Ioc 0 1) ∧ ¬ ContinuousOn broken (Icc 0 1) ∧
    ContinuousOn broken (Ico 1 2) ∧ ContinuousOn broken (Ioo 1 2) ∧
    ContinuousOn broken (Ioc 1 2) ∧ ContinuousOn broken (Icc 1 2) := by
  obtain ⟨u,v,t,e,_⟩ := example_2_2_1
  have n : ¬ ContinuousOn broken (Ioc 0 1) := by
    intro h
    have q := (h 1 ⟨zero_lt_one,le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Ioc_mem_nhdsLT zero_lt_one) :
        𝓝[<] (1:ℝ) ≤ 𝓝[Ioc 0 1] 1)
    linarith [tendsto_nhds_unique q t]
  exact ⟨u.mono fun _ h => h.2,u.mono fun _ h => h.2,n,fun h => n (h.mono Ioc_subset_Icc_self),
    v.mono fun _ h => h.1,v.mono fun _ h => h.1.le,v.mono fun _ h => h.1.le,v.mono fun _ h => h.1⟩

-- @78:70-76 FiveIntervalsForRootQuotient
theorem exercise_2_2_5 :
    let D := {x : ℝ | 0 ≤ x ∧ x ≠ 1}
    let u := fun x : ℝ => √x/(x-1)
    ContinuousOn u (Ico 0 1) ∧ ContinuousOn u (Ioo 0 1) ∧ ¬ Ioc 0 1 ⊆ D ∧
      ¬ Ici 1 ⊆ D ∧ ContinuousOn u (Ioi 1) := by
  have t : ContinuousOn (fun x : ℝ => √x/(x-1)) {x | x ≠ 1} :=
    continuous_sqrt.continuousOn.div (continuousOn_id.sub continuousOn_const)
      fun _ e => sub_ne_zero.mpr e
  exact ⟨t.mono fun _ e => e.2.ne,t.mono fun _ e => e.2.ne,
    fun h => (h (show (1:ℝ) ∈ Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)).2 rfl,
    fun h => (h (show (1:ℝ) ∈ Ici 1 from mem_Ici.mpr le_rfl)).2 rfl,t.mono fun _ e => ne_of_gt e⟩

abbrev InteriorContinuity := @definition_2_2_1_a
abbrev LeftContinuity := @definition_2_2_1_b
abbrev RightContinuity := @definition_2_2_1_c
abbrev InteriorRadius := @theorem_2_2_2_a
abbrev RightRadius := @theorem_2_2_2_b
abbrev LeftRadius := @theorem_2_2_2_c
abbrev AllRelativeRadii := @exercise_2_2_1
abbrev JoinContinuousSides := @exercise_2_2_2
abbrev ContinuityFromBothDomainGerms := @p063_l43
abbrev QuadraticAndLineTraces := @example_2_2_1
abbrev ComponentwiseIntervalContinuity := @definition_2_2_3
abbrev RootOnClosedRay := @example_2_2_2
abbrev ReciprocalSineOnNonintegers := @example_2_2_3
abbrev JumpPreventsContinuityAcrossTheJoin := @p065_l29
abbrev PiecewiseContinuous := @definition_2_2_4
abbrev JumpIncludingEndpointDefect := @p065_l39
abbrev OscillationIsNotAJump := @example_2_2_5
abbrev ContinuousArithmeticOnSet := @theorem_2_2_5
abbrev RationalWithPoleAtNegativeOne := @example_2_2_6
abbrev RemovableDefect := @p067_l12_defect
abbrev FillRemovableDefect := @p067_l12
abbrev OnlyDampedSineIsRemovable := @example_2_2_7
abbrev CompositeWithNaturalDomain := @definition_2_2_6
abbrev LogarithmAndReciprocalCompositions := @example_2_2_8
abbrev CompositionAtInteriorImage := @theorem_2_2_7
abbrev RootOfRatioWithLeftEndpoints := @example_2_2_9
abbrev ExactRadicalRatioDomain := @p068_l43
abbrev RootOnlyRightAtZero := @exercise_2_2_3_a
abbrev RootAtPositivePoint := @exercise_2_2_3_b
abbrev NeitherSideForMissingReciprocal := @exercise_2_2_3_c
abbrev SquareEverywhere := @exercise_2_2_3_d
abbrev WrongDampedSinePatch := @exercise_2_2_3_e
abbrev CorrectDampedSinePatch := @exercise_2_2_3_f
abbrev NeitherSideForAsymmetricPatch := @exercise_2_2_3_g
abbrev LeftTraceDiffersFromAssignedValue := @answer_2_2_3_g_counterexample
abbrev EightIntervalsForBrokenGraph := @exercise_2_2_4
abbrev FiveIntervalsForRootQuotient := @exercise_2_2_5

end
end Trench.IntroductionToRealAnalysis.Chapter02
