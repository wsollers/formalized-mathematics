import Zorich.MathematicalAnalysis1.Chapter05.StudyProblems
import Mathlib.Analysis.MeanInequalities

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Chapter05 Real Set Filter Topology
variable {n : ℕ} {x : Fin n → ℝ}

-- 567:33-47 Equal-weight specialization, using the product at zero, positive data for negative orders.
abbrev midterm_2_12 (x : Fin n → ℝ) := p280_l43 (fun _ => 1/(n:ℝ)) x
abbrev EqualWeightOrderMean := @midterm_2_12

private lemma unitWeights (hn : 0 < n) : ∑ _ : Fin n, 1/(n:ℝ) = 1 := by
  simp [nsmul_eq_mul,hn.ne']

private lemma moment (x : Fin n → ℝ) (a : ℝ) :
    ∑ i, 1/(n:ℝ)*x i^a = (∑ i, x i^a)/n := by rw [← Finset.mul_sum]; ring

-- 567:43-47 The first and second orders permit zeros; reciprocal averaging needs positive entries.
theorem midterm_2_12_values (hn : 0 < n) (hx : ∀ i, 0 ≤ x i) :
    midterm_2_12 x 1 = (∑ i, x i)/n ∧ midterm_2_12 x 2 = √((∑ i, x i^2)/n) ∧
    ((∀ i, 0 < x i) → midterm_2_12 x (-1) = ((∑ i, (x i)⁻¹)/n)⁻¹) := by
  refine ⟨?_,?_,fun h => (p281_l04 hn h).1⟩ <;>
    norm_num [midterm_2_12,p280_l43,moment,sqrt_eq_rpow,rpow_two,← Finset.mul_sum,div_eq_mul_inv,mul_comm] <;> rw [Finset.sum_mul]

abbrev StandardEqualWeightOrders := @midterm_2_12_values

-- Apply finite Hölder against the constant vector before taking roots.
private lemma holderMoment (hn : 0 < n) (hx : ∀ i, 0 ≤ x i) {a b : ℝ}
    (ha : a ≠ 0) (r : 1 < b/a) :
    let w := fun _ : Fin n => 1/(n:ℝ)
    let S := fun p : ℝ => ∑ i, w i*x i^p
    S a^(b/a) ≤ S b ∧ (S a^(b/a) = S b → ∀ i j, x i = x j) := by
  intro w S
  have h (i) := rpow_nonneg (hx i) a
  have e (i) : (x i^a)^(b/a) = x i^b := by rw [← rpow_mul (hx i),mul_div_cancel₀ _ ha]
  constructor
  · have t := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
      (f := fun i => x i^a) r.le (fun i _ => h i)
    simp only [e,Finset.card_univ,Fintype.card_fin,rpow_sub_one (by positivity : (n:ℝ) ≠ 0)] at t
    unfold S w
    rw [moment,moment,Real.div_rpow (Finset.sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)]
    rw [div_le_iff₀ (by positivity)]; convert! t using 1 <;> ring
  intro eq i j
  have t := (strictConvexOn_rpow r).map_sum_eq_iff_of_pos
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => show 0 < w i by unfold w; positivity)
    (unitWeights hn) (p := fun i => x i^a) (fun i _ => h i)
  apply (rpow_left_inj (hx i) (hx j) ha).mp
  exact t.mp (by simpa only [S,w,smul_eq_mul,e] using eq) (Finset.mem_univ i) (Finset.mem_univ j)

private lemma sameRay (hn : 0 < n) (hx : ∀ i, 0 ≤ x i) {a b : ℝ}
    (lt : a < b) (neg : a < 0 → ∀ i, 0 < x i) (ray : 0 < a ∨ b < 0) :
    midterm_2_12 x a ≤ midterm_2_12 x b ∧
    (midterm_2_12 x a = midterm_2_12 x b → ∀ i j, x i = x j) := by
  let w := fun _ : Fin n => 1/(n:ℝ)
  let S := fun t : ℝ => ∑ i, w i*x i^t
  have hw (i) : 0 < w i := by unfold w; positivity
  have p (t) : 0 ≤ S t := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (rpow_nonneg (hx i) t)
  have same (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) (h : 1 < v/u) (k : u < 0 ∨ v < 0 → ∀ i, 0 < x i) :
      midterm_2_12 x u = (S u^(v/u))^(1/v) ∧ midterm_2_12 x v = S v^(1/v) := by
    have e : ¬ (u < 0 ∧ ∃ i, x i = 0) := fun ⟨l,i,m⟩ => (k (.inl l) i).ne' m
    have f : ¬ (v < 0 ∧ ∃ i, x i = 0) := fun ⟨l,i,m⟩ => (k (.inr l) i).ne' m
    rw [← rpow_mul (p u),show v/u*(1/v) = 1/u by field_simp]
    simp [midterm_2_12,p280_l43,S,w,e,f,hu,hv]
  rcases ray with ha|hb
  · have hb := ha.trans lt
    have r := (one_lt_div ha).mpr lt
    obtain ⟨c,d⟩ := same a b ha.ne' hb.ne' r (by rintro (h|h) <;> linarith)
    obtain ⟨le,eq⟩ := holderMoment hn hx ha.ne' r
    rw [c,d]
    exact ⟨rpow_le_rpow (rpow_nonneg (p _) _) le (by positivity),fun h =>
      eq ((rpow_left_inj (rpow_nonneg (p _) _) (p _) (by positivity)).mp h)⟩
  · have u := lt.trans hb
    have r := (one_lt_div_of_neg hb).mpr lt
    obtain ⟨c,d⟩ := same b a hb.ne u.ne r (fun _ => neg u)
    obtain ⟨le,eq⟩ := holderMoment hn hx hb.ne r
    have q (t) : 0 < S t := Finset.sum_pos
      (fun i _ => mul_pos (hw i) (rpow_pos_of_pos (neg u i) _)) ⟨⟨0,hn⟩,Finset.mem_univ _⟩
    rw [c,d]
    exact ⟨(rpow_le_rpow_iff_of_neg (q a) (rpow_pos_of_pos (q b) _) (by simp [u])).mpr le,
      fun h => eq ((rpow_left_inj (rpow_nonneg (p _) _) (p _) (by simp [u.ne])).mp h.symm)⟩

-- 567:48-50 Hölder on both rays, with equality detected by strict convexity of the transformed moment.
theorem midterm_2_12_a (hn : 0 < n) (hx : ∀ i, 0 ≤ x i) {a b : ℝ}
    (lt : a < b) (neg : a < 0 → ∀ i, 0 < x i) :
    midterm_2_12 x a ≤ midterm_2_12 x b ∧
    (midterm_2_12 x a = midterm_2_12 x b → ∀ i j, x i = x j) := by
  by_cases ray : 0 < a ∨ b < 0
  · exact sameRay hn hx lt neg ray
  push Not at ray
  let M := midterm_2_12 x
  have t : Tendsto M (𝓝[≠] 0) (𝓝 (M 0)) := by
    have e : M 0 = ∏ i, x i ^ (1/(n:ℝ)) := by simp [M,midterm_2_12,p280_l43]
    rw [e]; exact exercise_5_4_1_a (fun _ => by positivity) (unitWeights hn) hx
  have l (u : ℝ) (hu : u ≤ 0) (p : u < 0 → ∀ i, 0 < x i) : M u ≤ M 0 := by
    rcases hu.eq_or_lt with rfl|h
    · exact le_rfl
    refine ge_of_tendsto (t.mono_left (nhdsLT_le_nhdsNE 0)) ?_
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (lt_mem_nhds h)] with s hs z
    exact (sameRay hn hx z p (.inr hs)).1
  have r (u : ℝ) (hu : 0 ≤ u) : M 0 ≤ M u := by
    rcases hu.eq_or_lt with e|h
    · rw [e]
    refine le_of_tendsto (t.mono_left (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds h)] with s hs z
    exact (sameRay hn hx z (fun k => ((show 0 < s from hs).not_gt k).elim) (.inl hs)).1
  refine ⟨(l a ray.1 neg).trans (r b ray.2),fun e => ?_⟩
  by_cases h : a < 0
  · have k := sameRay hn hx (show a < a/2 by linarith) neg (.inr (by linarith))
    exact k.2 (le_antisymm k.1 (((l _ (by linarith) (fun _ => neg h)).trans (r b ray.2)).trans e.ge))
  have p : 0 < b := by linarith
  have k := sameRay hn hx (show b/2 < b by linarith) (by intro w; linarith) (.inl (by linarith))
  exact k.2 (le_antisymm k.1 (e.ge.trans ((l a ray.1 neg).trans (r _ (by linarith)))))
abbrev HolderOrderComparison := @midterm_2_12_a

-- 567:51-52 For the positive pair 1,4 the harmonic mean is 8/5 rather than two.
theorem midterm_2_12_b_obstruction :
    2^2 = (1:ℝ)*4 ∧ ((1⁻¹+(4:ℝ)⁻¹)/2)⁻¹ ≠ 2 := by norm_num
abbrev DistinctHarmonicLimit := @midterm_2_12_b_obstruction

-- 567:51-54 The geometric limit on its admissible domain and its comparison with arithmetic order.
theorem midterm_2_12_b_corrected (hn : 0 < n) (hx : ∀ i, 0 ≤ x i) :
    let G := ∏ i, x i^(1/(n:ℝ))
    Tendsto (midterm_2_12 x) (𝓝[{t | t ≠ 0 ∧ (t < 0 → ∀ i, 0 < x i)}] 0) (𝓝 G) ∧
    G ≤ (∑ i, x i)/n := by
  intro G
  refine ⟨(exercise_5_4_1_a (fun _ => by positivity) (unitWeights hn) hx).mono_left
    (nhdsWithin_mono _ fun _ h => h.1),?_⟩
  have t := (midterm_2_12_a hn hx zero_lt_one (by simp)).1
  rw [(midterm_2_12_values hn hx).1] at t
  simpa [midterm_2_12,p280_l43,G] using t
abbrev GeometricLimitAndArithmeticBound := @midterm_2_12_b_corrected

-- 567:55-57 Extreme orders select an actual largest entry or, on positive data, a smallest entry.
theorem midterm_2_12_c (hn : 0 < n) (hx : ∀ i, 0 ≤ x i) :
    (∀ j, (∀ i, x i ≤ x j) → Tendsto (midterm_2_12 x) atTop (𝓝 (x j))) ∧
    ((∀ i, 0 < x i) → ∀ j, (∀ i, x j ≤ x i) → Tendsto (midterm_2_12 x) atBot (𝓝 (x j))) :=
  ⟨exercise_5_4_1_b (fun _ => by positivity) (unitWeights hn) hx,
   fun _ => exercise_5_4_1_c (fun _ => by positivity) (unitWeights hn) hx⟩
abbrev ExtremeOrderLimits := @midterm_2_12_c

end
end Zorich.MathematicalAnalysis1.Midterms
