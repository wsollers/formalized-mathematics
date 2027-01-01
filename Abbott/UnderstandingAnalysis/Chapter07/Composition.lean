import Abbott.UnderstandingAnalysis.Chapter07.NullSets
import Abbott.UnderstandingAnalysis.Chapter07.Properties

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter05 (RealCharacteristic)
open Bruckner.ElementaryRealAnalysis.Chapter05 (RealCharacteristic)
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Bruckner.ElementaryRealAnalysis.Chapter06
open scoped Classical
theorem transferRI (h : RiemannIntegrable f a b) (k : EqOn g f (Icc a b)) :
    RiemannIntegrable g a b := by
  obtain ⟨r,⟨K,u⟩,_⟩ := riemannFacts h
  apply (theorem_7_6_5 r ⟨K,fun z hz => by rw [k hz]; exact u z hz⟩).mpr
  apply measure_mono_null _ (badNull h)
  intro z hz
  exact ⟨hz.1,fun v => hz.2 (v.congr (fun _ hy => k hy) (k hz.1))⟩

/-- The rational numbers as a sequence of reals. -/
private noncomputable def listed (n : ℕ) : ℝ := ((Denumerable.eqv ℚ).symm n : ℚ)
private noncomputable def jump (n : ℕ) : ℝ := (1 / 2) ^ (n + 1)

/-- The increasing function that jumps by `jump n` just after the `n`th rational. -/
private noncomputable def leaps (x : ℝ) : ℝ := ∑' n, if listed n < x then jump n else 0

private lemma jumpSum : HasSum jump 1 := by
  have e : jump = fun n => (1:ℝ) / 2 / 2 ^ n := by
    funext n; rw [jump, pow_succ, one_div_pow]; ring
  rw [e]; exact hasSum_geometric_two' 1

private lemma jumpPos (n : ℕ) : 0 < jump n := by unfold jump; positivity

private lemma leapSummable (x : ℝ) : Summable fun n => if listed n < x then jump n else 0 :=
  jumpSum.summable.of_nonneg_of_le (fun n => by split_ifs <;> simp [(jumpPos n).le])
    (fun n => by split_ifs <;> simp [(jumpPos n).le])

private lemma leapGap {n : ℕ} (h : x ≤ listed n) (k : listed n < y) :
    leaps x + jump n ≤ leaps y := by
  have single := hasSum_ite_eq n (jump n)
  rw [leaps, leaps, ← single.tsum_eq, ← (leapSummable x).tsum_add single.summable]
  refine ((leapSummable x).add single.summable).tsum_le_tsum (fun i => ?_) (leapSummable y)
  by_cases e : i = n
  · subst e; simp [h.not_gt, k]
  by_cases p : listed i < x
  · simp [e, p, p.trans (h.trans_lt k)]
  · simp only [e, p, if_false, add_zero]
    split_ifs <;> simp [(jumpPos i).le]

private lemma leapsIncrease : StrictMono leaps := by
  intro x y h
  obtain ⟨r, lo, hi⟩ := exists_rat_btwn h
  have e : listed (Denumerable.eqv ℚ r) = r := by simp [listed]
  have gap := leapGap (n := Denumerable.eqv ℚ r) (e ▸ lo.le) (e ▸ hi)
  linarith [jumpPos (Denumerable.eqv ℚ r)]

private lemma leapsUnit (x : ℝ) : leaps x ∈ Icc (0:ℝ) 1 := by
  refine ⟨tsum_nonneg fun n => by split_ifs <;> simp [(jumpPos n).le], ?_⟩
  rw [← jumpSum.tsum_eq]
  exact (leapSummable x).tsum_le_tsum (fun n => by split_ifs <;> simp [(jumpPos n).le])
    jumpSum.summable

private def skipped (n : ℕ) : Set ℝ := Ioo (leaps (listed n)) (leaps (listed n) + jump n)

private lemma skippedUnit (n : ℕ) : skipped n ⊆ Icc 0 1 := by
  rintro z ⟨lo, hi⟩
  have gap := leapGap (le_refl (listed n)) (lt_add_one (listed n))
  exact ⟨(leapsUnit _).1.trans lo.le, hi.le.trans (gap.trans (leapsUnit _).2)⟩

private lemma leapsNotSkipped (x : ℝ) (n : ℕ) : leaps x ∉ skipped n := by
  rintro ⟨lo, hi⟩
  exact (leapGap le_rfl (leapsIncrease.lt_iff_lt.mp lo)).not_gt hi

private lemma skippedDisjoint : Pairwise (Function.onFun Disjoint skipped) := by
  have key {m n : ℕ} (h : listed m < listed n) : Disjoint (skipped m) (skipped n) :=
    Set.disjoint_left.mpr fun z p q => ((leapGap le_rfl h).trans_lt q.1).not_gt p.2
  intro m n h
  rcases lt_trichotomy (listed m) (listed n) with l | e | l
  · exact key l
  · exact (h ((Denumerable.eqv ℚ).symm.injective (Rat.cast_injective e))).elim
  · exact (key l).symm

/-- The jumps use up all the length of the unit interval. -/
private lemma unskippedNull : volume (Icc (0:ℝ) 1 \ ⋃ n, skipped n) = 0 := by
  have total : volume (⋃ n, skipped n) = 1 := by
    rw [measure_iUnion skippedDisjoint fun _ => measurableSet_Ioo]
    simp only [skipped, Real.volume_Ioo, add_sub_cancel_left]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (jumpPos n).le) jumpSum.summable,
      jumpSum.tsum_eq, ENNReal.ofReal_one]
  rw [measure_sdiff (iUnion_subset skippedUnit)
    (MeasurableSet.iUnion fun _ => measurableSet_Ioo).nullMeasurableSet (by simp [total]), total]
  simp

theorem exercise_7_3_4_b : ∃ f g : ℝ → ℝ, StrictMonoOn f (Icc 0 1) ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
    RiemannIntegrable g 0 1 ∧ ¬ RiemannIntegrable (g ∘ f) 0 1 := by
  let S := leaps '' RationalPoints
  have s : volume (closure S) = 0 := by
    refine measure_mono_null (closure_minimal ?_
      (isClosed_Icc.sdiff (isOpen_iUnion fun _ => isOpen_Ioo))) unskippedNull
    rintro _ ⟨x, _, rfl⟩
    exact ⟨leapsUnit x, fun h => (mem_iUnion.mp h).elim (leapsNotSkipped x)⟩
  refine ⟨leaps,RealCharacteristic S,leapsIncrease.strictMonoOn _,fun z _ => leapsUnit z,
    ⟨_,charRI s zero_lt_one⟩,fun h => example_7_3_3 (transferRI h ?_)⟩
  intro x _
  have r : leaps x ∈ S ↔ x ∈ RationalPoints := leapsIncrease.injective.mem_set_image
  by_cases e : x ∈ RationalPoints
  · exact (indicator_of_mem e (fun _ => (1:ℝ))).trans (indicator_of_mem (r.mpr e) (fun _ => (1:ℝ))).symm
  exact (indicator_of_notMem e (fun _ => (1:ℝ))).trans (indicator_of_notMem (mt r.mp e) (fun _ => (1:ℝ))).symm
abbrev IncreasingInnerFailure := @exercise_7_3_4_b

theorem exercise_7_3_4_c : ∃ f g : ℝ → ℝ, RiemannIntegrable f 0 1 ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
    Monotone g ∧ ¬ RiemannIntegrable (g ∘ f) 0 1 := by
  let w := RealCharacteristic (Ioi (0:ℝ))
  refine ⟨Chapter04.thomae,w,⟨_,theorem_P235L001⟩,fun z _ => popcornBounds z,?_,
    fun h => example_7_3_3 (transferRI h ?_)⟩
  · intro x y h
    simp only [w,RealCharacteristic,Bruckner.ElementaryRealAnalysis.Chapter05.p318_l29,indicator,mem_Ioi]
    split_ifs <;> linarith
  intro z _
  by_cases k : z ∈ RationalPoints
  · obtain ⟨q,rfl⟩ := k
    have p : (q:ℝ) ∈ RationalPoints := mem_range_self q
    exact (indicator_of_mem p (fun _ => (1:ℝ))).trans (indicator_of_mem
      (show Chapter04.thomae q ∈ Ioi 0 from (Chapter04.theorem_P125L054 q).1) (fun _ => (1:ℝ))).symm
  exact (indicator_of_notMem k (fun _ => (1:ℝ))).trans (indicator_of_notMem
    (show Chapter04.thomae z ∉ Ioi 0 by rw [popcornZero z k]; simp) (fun _ => (1:ℝ))).symm
abbrev IncreasingOuterFailure := @exercise_7_3_4_c

theorem exercise_7_3_4_a : ∃ f g : ℝ → ℝ, RiemannIntegrable f 0 1 ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧
    RiemannIntegrable g 0 1 ∧ ¬ RiemannIntegrable (g ∘ f) 0 1 := by
  obtain ⟨u,v,h,k,m,w⟩ := exercise_7_3_4_c
  exact ⟨u,v,h,k,exercise_7_2_7 zero_lt_one (m.monotoneOn _),w⟩
abbrev CompositionFailure := @exercise_7_3_4_a

theorem exercise_7_6_13_b (h : RiemannIntegrable g a b) (k : ContinuousOn f (g '' Icc a b))
    (s : GloballyBoundedOn (f ∘ g) (Icc a b)) : RiemannIntegrable (f ∘ g) a b := by
  apply (theorem_7_6_5 (riemannFacts h).1 s).mpr
  apply measure_mono_null _ (badNull h)
  intro z hz
  exact ⟨hz.1,fun u => hz.2 ((k _ (mem_image_of_mem _ hz.1)).comp u (mapsTo_image _ _))⟩
abbrev ContinuousComposition := @exercise_7_6_13_b

theorem exercise_7_6_13_b_exception : ∃ g : ℝ → ℝ, RiemannIntegrable g 0 1 ∧ ContinuousOn (fun z => 1/z) (g '' Icc 0 1) ∧
    ¬ RiemannIntegrable (fun z => 1/g z) 0 1 := by
  obtain ⟨u,h,k,p⟩ := exercise_8_6_3
  refine ⟨u,h,continuousOn_const.div continuousOn_id ?_,p⟩
  rintro _ ⟨z,hz,rfl⟩; exact k z hz
abbrev UnboundedComposition := @exercise_7_6_13_b_exception

theorem exercise_7_6_13_a (h : RiemannIntegrable f a b) (k : RiemannIntegrable g a b) :
    RiemannIntegrable (fun z => f z*g z) a b := exercise_8_6_2 h k
abbrev ProductViaContinuity := @exercise_7_6_13_a

end Abbott.UnderstandingAnalysis.Chapter07
