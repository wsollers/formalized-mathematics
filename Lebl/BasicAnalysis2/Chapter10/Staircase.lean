import Lebl.BasicAnalysis2.Chapter10.Cantor
import Mathlib.Topology.Order.MonotoneContinuity

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Real Filter MeasureTheory
open scoped Topology ENNReal Classical

abbrev Tail3 (a : ℕ → Fin 3) := fun i => a (i+1)
def bits (a : ℕ → Fin 3) (i : ℕ) : Fin 2 :=
  if (∃ j < i, a j = 1) ∨ a i = 0 then 0 else 1

lemma binaryValue (a : ℕ → Fin 3) : StairValue a = ofDigits (bits a) := by
  apply tsum_congr
  intro i
  by_cases h : ∃ j < i, a j = 1
  · simp [ofDigitsTerm,bits,StairDigit,p116_l12,h]
  generalize e : a i = w
  fin_cases w <;> norm_num [ofDigitsTerm,bits,StairDigit,p116_l12,h,e,div_eq_mul_inv]

lemma stepThree (a : ℕ → Fin 3) :
    3 * ofDigits a = (a 0).val + ofDigits (Tail3 a) := by
  rw [ofDigits_eq_sum_add_ofDigits a 1]
  simp [ofDigitsTerm,Tail3]; ring

theorem p113_l05 : Set.SurjOn (ofDigits (b := 3)) univ (Icc 0 1) :=
  ofDigits_SurjOn (by decide : 1 < 3)
abbrev TernaryExpansion := p113_l05 -- 113:5-13 Each point in the closed unit interval has a ternary expansion, including one.

def prependTrit (j : Fin 3) (a : ℕ → Fin 3) : ℕ → Fin 3
  | 0 => j
  | i+1 => a i

theorem p113_l25 (n : ℕ) (x : ℝ) :
    x ∈ CantorStage n ↔ ∃ a : ℕ → Fin 3, ofDigits a = x ∧ ∀ i < n, a i ≠ 1 := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro h
      obtain ⟨a,_,e⟩ := p113_l05 h
      exact ⟨a,e,by simp⟩
    rintro ⟨a,rfl,_⟩
    exact ⟨ofDigits_nonneg _,ofDigits_le_one _⟩
  | succ n ih =>
    constructor
    · have add (j : Fin 3) (hj : j ≠ 1) (y : ℝ) (hy : y ∈ CantorStage n) :
          ∃ a : ℕ → Fin 3, ofDigits a = ((j.val:ℝ)+y)/3 ∧ ∀ i < n+1, a i ≠ 1 := by
        obtain ⟨a,rfl,h⟩ := (ih y).mp hy
        refine ⟨prependTrit j a,?_,?_⟩
        · have z : 3 * ofDigits (prependTrit j a) = j.val + ofDigits a :=
            stepThree (prependTrit j a)
          linarith
        rintro (_|i) hi
        · exact hj
        exact h i (Nat.lt_of_succ_lt_succ hi)
      rintro (⟨y,hy,rfl⟩|⟨y,hy,rfl⟩)
      · simpa using add 0 (by decide) y hy
      simpa using add 2 (by decide) y hy
    rintro ⟨a,rfl,h⟩
    have k := (ih (ofDigits (Tail3 a))).mpr ⟨_,rfl,fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
    have e := stepThree a
    have d := h 0 (Nat.zero_lt_succ _)
    generalize a 0 = j at e d
    fin_cases j
    · left; exact ⟨_,k,by norm_num at e; linarith⟩
    · exact False.elim (d rfl)
    right; exact ⟨_,k,by norm_num at e; linarith⟩
abbrev CantorPrefix := p113_l25 -- 113:24-33 Membership in the geometric stage is equivalent to avoiding the middle digit for the first n places of some ternary expansion.

lemma stepTwo (a : ℕ → Fin 3) :
    2 * StairValue a = if a 0 = 0 then StairValue (Tail3 a)
      else if a 0 = 1 then 1 else 1 + StairValue (Tail3 a) := by
  have t : (fun i => bits a (i+1)) =
      if a 0 = 1 then fun _ => 0 else bits (Tail3 a) := by
    funext i
    have eq : (∃ j < i+1, a j = 1) ↔ a 0 = 1 ∨ ∃ j < i, Tail3 a j = 1 := by
      constructor
      · rintro ⟨_|j,h,k⟩
        · exact Or.inl k
        exact Or.inr ⟨j,Nat.lt_of_succ_lt_succ h,k⟩
      rintro (h|⟨j,h,k⟩)
      · exact ⟨0,Nat.succ_pos _,h⟩
      exact ⟨j+1,Nat.succ_lt_succ h,k⟩
    by_cases h : a 0 = 1 <;> simp only [bits,eq,h] <;> simp [bits,Tail3]
  rw [binaryValue,binaryValue,ofDigits_eq_sum_add_ofDigits (bits a) 1,t]
  have z : ofDigits (fun _ => (0:Fin 2)) = 0 := by simp [ofDigits,ofDigitsTerm]
  have b : bits a 0 = if a 0 = 0 then 0 else 1 := by simp [bits]
  generalize e : a 0 = w at b ⊢
  fin_cases w <;> norm_num [ofDigitsTerm,b,e,z] <;> ring

lemma stairBounds (a : ℕ → Fin 3) : StairValue a ∈ Icc 0 1 := by
  rw [binaryValue]; exact ⟨ofDigits_nonneg _,ofDigits_le_one _⟩

lemma digitEnds (a : ℕ → Fin 3) :
    (ofDigits a = 0 → StairValue a = 0) ∧ (ofDigits a = 1 → StairValue a = 1) := by
  have e (i : ℕ) (x : ℝ) (hx : x = 0 ∨ x = 1) (h : ofDigits a = x) :
      ((a i).val : ℝ) = 2*x := by
    induction i generalizing a with
    | zero =>
      have l := stepThree a
      have n := ofDigits_nonneg (Tail3 a)
      have m := ofDigits_le_one (Tail3 a)
      generalize a 0 = w at l ⊢
      fin_cases w <;> norm_num at l ⊢ <;> rcases hx with rfl|rfl <;> linarith
    | succ i ih =>
      apply ih (a := Tail3 a)
      have l := stepThree a
      have n := ofDigits_nonneg (Tail3 a)
      have m := ofDigits_le_one (Tail3 a)
      generalize a 0 = w at l
      fin_cases w <;> norm_num at l <;> rcases hx with rfl|rfl <;> linarith
  constructor
  · intro h
    have z (i) : a i = 0 := by simpa using e i 0 (Or.inl rfl) h
    simp [StairValue,p116_l16,StairDigit,p116_l12,z]
  intro h
  have z (i) : a i = 2 := Fin.ext (by exact_mod_cast (by simpa using e i 1 (Or.inr rfl) h :
    ((a i).val : ℝ) = 2))
  rw [binaryValue,show bits a = fun _ => 1 by funext i; simp [bits,z]]
  exact ofDigits_const_last_eq_one' (by decide : 1 < 2)

lemma stairOrder {a b : ℕ → Fin 3} (h : ofDigits a ≤ ofDigits b) :
    StairValue a ≤ StairValue b := by
  have est (n : ℕ) : StairValue a ≤ StairValue b + (1/2:ℝ)^n := by
    induction n generalizing a b with
    | zero => rw [pow_zero]; linarith [(stairBounds a).2,(stairBounds b).1]
    | succ n ih =>
      have p := stepThree a
      have q := stepThree b
      have f := stepTwo a
      have g := stepTwo b
      have u := ofDigits_nonneg (Tail3 a)
      have v := ofDigits_le_one (Tail3 b)
      have w := (stairBounds (Tail3 a)).2
      have z := (stairBounds (Tail3 b)).1
      have en := (digitEnds (Tail3 a)).1
      have em := (digitEnds (Tail3 b)).2
      have t : 0 ≤ (1/2:ℝ)^n := by positivity
      rw [pow_succ]
      generalize a 0 = A at p f
      generalize b 0 = B at q g
      fin_cases A <;> fin_cases B <;> norm_num at p q f g <;>
        first | linarith | linarith [ih (a := Tail3 a) (b := Tail3 b) (by linarith)]
              | linarith [en (by linarith),em (by linarith)]
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simpa using ge_of_tendsto (tendsto_const_nhds.add z) (Eventually.of_forall est)

def ternary (x : ℝ) : ℕ → Fin 3 :=
  if h : x ∈ Icc (0:ℝ) 1 then Classical.choose (ofDigits_SurjOn (by decide : 1 < 3) h)
  else fun _ => 0
lemma ternary_spec {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) : ofDigits (ternary x) = x := by
  rw [ternary,dif_pos h]
  exact (Classical.choose_spec (ofDigits_SurjOn (by decide : 1 < 3) h)).2

def p116_l17 (x : ℝ) := StairValue (ternary x)
abbrev Stair := p116_l17 -- 116:8-20 Select a ternary expansion on the unit interval and evaluate the stopped binary series.
theorem p116_l20 (a : ℕ → Fin 3) : Stair (ofDigits a) = StairValue a := by
  have e := ternary_spec (x := ofDigits a) ⟨ofDigits_nonneg _,ofDigits_le_one _⟩
  exact le_antisymm (stairOrder e.le) (stairOrder e.ge)
abbrev StairIndependent := p116_l20 -- 116:10-20 The value is independent of the expansion, even at the two representations of a triadic endpoint.

theorem p116_l21 : Stair '' cantorSet = Icc 0 1 := by
  refine Subset.antisymm (image_subset_iff.mpr fun x _ => stairBounds _) ?_
  intro y hy
  obtain ⟨d,_,rfl⟩ := ofDigits_SurjOn (by decide : 1 < 2) hy
  let a : ℕ → Fin 3 := fun i => if d i = 0 then 0 else 2
  have k (i) : a i ≠ 1 := by unfold a; split <;> decide
  have e : bits a = d := by
    funext i
    have w : ¬∃ j < i, a j = 1 := fun ⟨j,_,h⟩ => k j h
    simp only [bits,w,false_or]
    unfold a
    generalize d i = j
    fin_cases j <;> simp
  exact ⟨ofDigits a,ofDigits_zero_two_sequence_mem_cantorSet k,by
    rw [p116_l20,binaryValue,e]⟩
abbrev StairRange := p116_l21 -- 116:21-24 Every binary expansion lifts to an expansion avoiding the middle third.

theorem exercise_10_3_12_a : ContinuousOn Stair (Icc 0 1) ∧ MonotoneOn Stair (Icc 0 1) := by
  have m : MonotoneOn Stair (Icc 0 1) := by
    intro x hx y hy h
    exact stairOrder (a := ternary x) (b := ternary y) (by rwa [ternary_spec hx,ternary_spec hy])
  let F : Icc (0:ℝ) 1 → Icc (0:ℝ) 1 := fun x => ⟨Stair x,stairBounds _⟩
  have k : Monotone F := fun x y h => m x.property y.property h
  have onto : Function.Surjective F := by
    intro y
    obtain ⟨x,h,e⟩ := (show y.val ∈ Stair '' cantorSet by rw [p116_l21]; exact y.property)
    exact ⟨⟨x,cantorSet_subset_unitInterval h⟩,Subtype.ext e⟩
  exact ⟨continuousOn_iff_continuous_restrict.mpr
    (continuous_subtype_val.comp (k.continuous_of_surjective onto)),m⟩
abbrev IncreasingStair := exercise_10_3_12_a -- 116:8-22 Monotonicity and surjectivity onto the full interval exclude jumps.

lemma stairFlat {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1 \ cantorSet) :
    Stair =ᶠ[𝓝 x] fun _ => Stair x := by
  have z : (1:ℝ) ∈ cantorSet := by
    rw [← ofDigits_const_last_eq_one' (by decide : 1 < 3)]
    exact ofDigits_zero_two_sequence_mem_cantorSet (fun _ => by decide)
  have w : x ∈ Ioo (0:ℝ) 1 :=
    ⟨hx.1.1.lt_of_ne (fun e => hx.2 (e ▸ zero_mem_cantorSet)),
      hx.1.2.lt_of_ne (fun e => hx.2 (e.symm ▸ z))⟩
  obtain ⟨r,d,s⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_Ioo.inter isClosed_cantorSet.isOpen_compl).mem_nhds ⟨w,hx.2⟩)
  have m := exercise_10_3_12_a.2
  have flat {a b : ℝ} (ha : a ∈ Metric.ball x r) (hb : b ∈ Metric.ball x r) :
      Stair b ≤ Stair a := by
    by_contra! h
    obtain ⟨u,l,k⟩ := exists_between h
    have hu : u ∈ Stair '' cantorSet := by
      rw [p116_l21]
      exact ⟨(stairBounds (ternary a)).1.trans l.le,k.le.trans (stairBounds (ternary b)).2⟩
    obtain ⟨t,ht,rfl⟩ := hu
    have v := cantorSet_subset_unitInterval ht
    have e : a < t := lt_of_not_ge fun q => l.not_ge (m v (Ioo_subset_Icc_self (s ha).1) q)
    have f : t < b := lt_of_not_ge fun q => k.not_ge (m (Ioo_subset_Icc_self (s hb).1) v q)
    exact (s ((convex_ball x r).isPreconnected.Icc_subset ha hb ⟨e.le,f.le⟩)).2 ht
  filter_upwards [Metric.ball_mem_nhds x d] with y hy
  exact le_antisymm (flat (Metric.mem_ball_self d) hy) (flat hy (Metric.mem_ball_self d))

theorem exercise_10_3_12_b :
    (∀ x ∈ Icc (0:ℝ) 1 \ cantorSet, HasDerivAt Stair 0 x) ∧ Stair 0 = 0 ∧ Stair 1 = 1 :=
  ⟨fun x hx => (hasDerivAt_const x (Stair x)).congr_of_eventuallyEq (stairFlat hx),
    (digitEnds (ternary 0)).1 (ternary_spec (by simp)),
    (digitEnds (ternary 1)).2 (ternary_spec (by simp))⟩
abbrev StairDerivative := exercise_10_3_12_b -- 116:23-24 On each complementary interval the function is locally constant, although its endpoint difference is one.

def p116_l25 (x : ℝ) := Stair x + x
abbrev LiftStair := p116_l25 -- 116:25-26 Add the identity before measuring the image of the Cantor set.
theorem exercise_10_3_12_c :
    ContinuousOn LiftStair (Icc 0 1) ∧ StrictMonoOn LiftStair (Icc 0 1) ∧
      BijOn LiftStair (Icc 0 1) (Icc 0 2) := by
  have c : ContinuousOn LiftStair (Icc 0 1) := exercise_10_3_12_a.1.add continuousOn_id
  have m : StrictMonoOn LiftStair (Icc 0 1) := fun _ hx _ hy h =>
    add_lt_add_of_le_of_lt (exercise_10_3_12_a.2 hx hy h.le) h
  have e : LiftStair '' Icc 0 1 = Icc 0 2 := by
    rw [c.image_Icc_of_monotoneOn zero_le_one m.monotoneOn]
    norm_num [LiftStair,p116_l25,exercise_10_3_12_b.2.1,exercise_10_3_12_b.2.2]
  exact ⟨c,m,image_subset_iff.mp e.subset,m.injOn,e.symm.subset⟩
abbrev LiftedBijection := exercise_10_3_12_c -- 116:25-26 Strict increase and the two endpoint values give a continuous bijection.

theorem p116_l29 : volume (LiftStair '' (Icc 0 1 \ cantorSet)) = 1 ∧
    volume (Icc (0:ℝ) 2) = 2 := by
  have d (x) (h : x ∈ Icc (0:ℝ) 1 \ cantorSet) :
      HasFDerivWithinAt LiftStair (1 : ℝ →L[ℝ] ℝ) (Icc 0 1 \ cantorSet) x := by
    have e := ((exercise_10_3_12_b.1 x h).add (hasDerivAt_id' x)).hasFDerivAt
    unfold LiftStair p116_l25
    simpa [Pi.add_def, show ContinuousLinearMap.toSpanSingleton ℝ (1:ℝ) = 1 by ext; simp] using e.hasFDerivWithinAt (s := Icc 0 1 \ cantorSet)
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume
    (measurableSet_Icc.diff isClosed_cantorSet.measurableSet) d
    (exercise_10_3_12_c.2.1.injOn.mono sdiff_subset)]
  norm_num [setLIntegral_const,measure_sdiff_null exercise_10_3_10_c,Real.volume_Icc]
abbrev ComplementImageLength := p116_l29 -- 116:29-31 The derivative of the injective lift is one on the complement, so its image has length one.

theorem exercise_10_3_12_d : volume cantorSet = 0 ∧ volume (LiftStair '' cantorSet) ≠ 0 := by
  refine ⟨exercise_10_3_10_c,fun h => ?_⟩
  have k : Icc 0 2 ⊆ LiftStair '' cantorSet ∪ LiftStair '' (Icc 0 1 \ cantorSet) := by
    rw [← image_union]
    exact Subset.trans exercise_10_3_12_c.2.2.surjOn (image_mono fun x hx => by
      by_cases e : x ∈ cantorSet <;> simp [hx,e])
  have u := (measure_mono (μ := volume) k).trans (measure_union_le _ _)
  rw [p116_l29.2,h,p116_l29.1] at u
  norm_num at u
abbrev ContinuousNullFailure := exercise_10_3_12_d -- 116:27-31 The lifted image of the null Cantor set must supply the missing length.

theorem p114_l37 :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 1) ∧ cantorSet ⊆ Icc (0:ℝ) 1 ∧
      volume cantorSet = 0 ∧ volume (F '' cantorSet) ≠ 0 :=
  ⟨LiftStair,exercise_10_3_12_c.1,cantorSet_subset_unitInterval,exercise_10_3_12_d⟩
abbrev ContinuousMapCanExpandNullSet := p114_l37 -- 114:37-39 A continuous map of the unit interval can send a null subset to a set of positive outer volume.

end Lebl.BasicAnalysis2.Chapter10
