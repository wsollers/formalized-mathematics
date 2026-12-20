import Lebl.BasicAnalysis1.Chapter05.PowerTest
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Real Filter Set
open scoped Topology
variable {a b L S : ℝ} {f : ℝ → ℝ}

def samples (f : ℝ → ℝ) (a : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, f (a+i)
def SampleSum (f : ℝ → ℝ) (a S : ℝ) := Tendsto (samples f a) atTop (𝓝 S)

theorem decRay (h : AntitoneOn f (Ici a)) : Ray f a :=
  fun _ e => exercise_5_2_14_b e (h.mono Icc_subset_Ici_self)

theorem p222_l96 (h : AntitoneOn f (Ici a)) (n : ℕ) :
    area f a (a+n) ≤ samples f a n ∧
    samples f a (n+1) ≤ f a+area f a (a+n) := by
  have add (m : ℕ) : samples f a (m+1) = samples f a m + f (a+m) :=
    Finset.sum_range_succ _ _
  induction n with
  | zero => simp [samples,(point f a).2]
  | succ n ih =>
    have l : a ≤ a+n := by simp
    have r : a+n ≤ a+((n+1:ℕ):ℝ) := by simp
    have k := (decRay h).sub l _ r
    obtain ⟨i,j⟩ := proposition_5_1_10 k
      (m := f (a+((n+1:ℕ):ℝ))) (M := f (a+n)) fun t ht =>
        ⟨h (l.trans ht.1) (l.trans r) ht.2,h l (l.trans ht.1) ht.1⟩
    rw [show a+((n+1:ℕ):ℝ)-(a+n) = 1 by push_cast; ring,mul_one] at i j
    rw [(decRay h).split l r]
    constructor
    · rw [add n]; linarith [ih.1]
    rw [add (n+1)]; linarith [ih.2]
abbrev UnitRectangleBounds := @p222_l96

theorem sampleLimit (h : AntitoneOn f (Ici a)) (p : ∀ x ≥ a, 0 ≤ f x)
    (k : HasTail f a L) : ∃ S, SampleSum f a S ∧ L ≤ S ∧ S ≤ f a+L := by
  have m : Monotone (samples f a) := monotone_nat_of_le_succ fun n => by
    unfold samples; rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (p _ (by simp))
  have t := k.2.comp (tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop)
  have u : BddAbove (range (samples f a)) := by
    refine ⟨f a+L,?_⟩
    rintro _ ⟨n,rfl⟩
    have l := (((proposition_5_5_4_i k.1 p).1 _).mp k).1
      (show area f a (a+n) ∈ area f a '' Ici a from ⟨_,by simp,rfl⟩)
    exact (m (Nat.le_succ n)).trans ((p222_l96 h n).2.trans (by linarith))
  have i := tendsto_atTop_ciSup m u
  exact ⟨_,i,le_of_tendsto_of_tendsto t i (Eventually.of_forall fun n => (p222_l96 h n).1),
    le_of_tendsto_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr i) (t.const_add _)
      (Eventually.of_forall fun n => (p222_l96 h n).2)⟩

theorem proposition_5_5_13 (k : ℤ) (h : AntitoneOn f (Ici k)) (p : ∀ x ≥ (k:ℝ), 0 ≤ f x) :
    ((∃ S, SampleSum f k S) ↔ ∃ L, HasTail f k L) ∧
    ∀ S L, SampleSum f k S → HasTail f k L → L ≤ S ∧ S ≤ f k+L := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro ⟨S,t⟩
    by_contra n
    have i := (proposition_5_5_4_i (decRay h) p).2 (fun b => n (positiveConverges (decRay h) p b))
    have r := i.comp (tendsto_atTop_add_const_left atTop (k:ℝ) tendsto_natCast_atTop_atTop)
    exact not_tendsto_nhds_of_tendsto_atTop
      (tendsto_atTop_mono (fun n => (p222_l96 h n).1) r) S t
  · rintro ⟨L,t⟩
    obtain ⟨S,i,_⟩ := sampleLimit h p t; exact ⟨S,i⟩
  intro S L t u
  obtain ⟨s,i,j⟩ := sampleLimit h p u
  rwa [tendsto_nhds_unique t i]
abbrev IntegralTestAndBounds := @proposition_5_5_13

theorem p223_l59 (h : AntitoneOn f (Ici a)) (d : Tendsto (area f a) atTop atTop) :
    Tendsto (samples f a) atTop atTop :=
  tendsto_atTop_mono (fun n => (p222_l96 h n).1)
    (d.comp (tendsto_atTop_add_const_left atTop a tendsto_natCast_atTop_atTop))
abbrev InfiniteAreaForcesUnboundedSums := @p223_l59

theorem exercise_5_5_9_a (h : AntitoneOn f (Ici 0)) (p : ∀ x ≥ 0, 0 ≤ f x)
    (k : HasTail f 0 L) : Tendsto f atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε i => ?_
  obtain ⟨M,t⟩ := (exercise_5_5_8 k.1).mp ⟨L,k⟩ ε i
  filter_upwards [eventually_ge_atTop (max 0 M + 1)] with x hx
  have l : 0 ≤ x-1 := by linarith [le_max_left (0:ℝ) M]
  have r : x-1 ≤ x := by linarith
  have j := (proposition_5_1_10 (k.1.sub l x r) (m := f x) (M := f (x-1)) fun y hy =>
    ⟨h (l.trans hy.1) (l.trans r) hy.2,h l (l.trans hy.1) hy.1⟩).1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (p _ (l.trans r))]
  linarith [(abs_lt.mp (t (x-1) x (by linarith [le_max_right (0:ℝ) M]) (by linarith))).2]
abbrev DecreasingTailVanishes := @exercise_5_5_9_a

theorem exercise_5_5_9_b :
    ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ (∀ x ≥ 0, 0 ≤ f x) ∧
      Tendsto f atTop (𝓝 0) ∧ ¬ ∃ L, HasTail f 0 L := by
  let g := fun x : ℝ => 1/(x+1)
  refine ⟨g,fun x hx y hy e => one_div_le_one_div_of_le
    (by linarith [show 0 ≤ x from hx]) (by linarith),fun _ hx => by unfold g; positivity,?_,?_⟩
  · simpa [g,Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_id))
  rintro ⟨L,_,t⟩
  apply not_tendsto_nhds_of_tendsto_atTop (tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_id)) L
  apply t.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  have d (y : ℝ) (hy : y ∈ Icc 0 x) : HasDerivAt (fun z => log (z+1)) (g y) y :=
    ((hasDerivAt_id' y).add_const 1).log (by linarith [hy.1])
  rw [primitive (f := g) hx (continuousOn_const.div (continuousOn_id.add continuousOn_const)
    fun _ i => by linarith [i.1]) d]
  simp
abbrev DecayDoesNotSuffice := exercise_5_5_9_b

theorem example_5_5_14 (k : ℕ) (h : 0 < k) :
    ∃ S, SampleSum (fun x => 1/x^2) k S ∧ 1/(k:ℝ) ≤ S ∧ S ≤ 1/(k:ℝ)^2+1/(k:ℝ) := by
  have i : (0:ℝ) < k := by exact_mod_cast h
  refine sampleLimit ?_ (fun _ _ => by positivity) (squareTail i)
  intro x hx y _ e
  have p := i.trans_le hx
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)
abbrev InverseSquareTailEnclosure := example_5_5_14

theorem p224_l03 (k : ℕ) (h : 0 < k) :
    let s := ∑ i ∈ Finset.range k, 1/(i:ℝ)^2
    1/(k:ℝ)+s ≤ π^2/6 ∧ π^2/6 ≤ 1/(k:ℝ)^2+1/(k:ℝ)+s := by
  obtain ⟨S,t,l,r⟩ := example_5_5_14 k h
  intro s
  have u := (tendsto_add_atTop_iff_nat k).mpr hasSum_zeta_two.tendsto_sum_nat
  have v : π^2/6 = S+s := by
    apply tendsto_nhds_unique u
    apply (Tendsto.add_const s t).congr'
    filter_upwards with n
    rw [Nat.add_comm n k,Finset.sum_range_add,add_comm]
    simp [samples,s]
  rw [v]; constructor <;> linarith
abbrev BaselSumWithPrefix := @p224_l03

theorem p224_l25 :
    HasSum (fun n : ℕ => 1/(n:ℝ)^2) (π^2/6) ∧ 1.6397 < π^2/6 ∧ π^2/6 < 1.6498 := by
  have t := p224_l03 10 (by norm_num)
  norm_num [Finset.sum_range_succ] at t
  exact ⟨hasSum_zeta_two,by linarith [t.1],by linarith [t.2]⟩
abbrev HundredthPrecisionBasel := p224_l25

theorem p224_l46 : |π^2/6-1.6449| < 0.00005 := by
  rw [abs_lt]
  constructor
  · nlinarith [pi_gt_d6]
  nlinarith [pi_lt_d6,pi_pos]
abbrev BaselFourDecimals := p224_l46

theorem exercise_5_5_2 (a : ℝ) :
    let s := fun n : ℕ => exp (a*((n:ℝ)+1))
    ((∃ S, Tendsto (fun m => ∑ n ∈ Finset.range m, s n) atTop (𝓝 S)) ↔ a < 0) ∧
    (a < 0 → HasSum s (exp a/(1-exp a))) := by
  intro s
  have u (i : a < 0) : HasSum s (exp a/(1-exp a)) := by
    have j := (hasSum_geometric_of_lt_one (exp_pos a).le
      (by simpa using exp_lt_exp.mpr i)).mul_left (exp a)
    have E : s = fun n => exp a * exp a ^ n := by
      funext n
      rw [show s n = exp (a*((n:ℝ)+1)) from rfl,mul_add,mul_one,mul_comm a (n:ℝ),exp_add,exp_nat_mul,mul_comm]
    rw [E,div_eq_mul_inv]
    exact j
  refine ⟨⟨?_,fun i => ⟨_,(u i).tendsto_sum_nat⟩⟩,u⟩
  rintro ⟨S,k⟩
  by_contra! i
  have d := ((tendsto_add_atTop_iff_nat 1).mpr k).sub k
  simp only [Finset.sum_range_succ,add_sub_cancel_left,sub_self] at d
  have l : (1:ℝ) ≤ 0 := ge_of_tendsto d (Eventually.of_forall fun n =>
    one_le_exp_iff.mpr (mul_nonneg i (by positivity)))
  exact one_pos.not_ge l
abbrev ExponentialSeriesThreshold := exercise_5_5_2

def telescoper (x : ℝ) := 1/(x*(x+1))
theorem telescoperTail :
    ∃ S, SampleSum telescoper 10 S ∧ log 11-log 10 ≤ S ∧ S ≤ log 11-log 10+0.01 := by
  have h : AntitoneOn telescoper (Ici 10) := by
    intro x hx y hy e
    have p : 0 < x := by linarith [show 10 ≤ x from hx]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
  have k : HasTail telescoper 10 (log 11-log 10) := by
    refine ⟨decRay h,?_⟩
    have j := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1)
    have r := (continuousAt_log (by norm_num : (1:ℝ)+0 ≠ 0)).tendsto.comp j
    have t := r.neg.add_const (log 11-log 10)
    rw [add_zero,log_one,neg_zero,zero_add] at t
    apply t.congr'
    filter_upwards [eventually_ge_atTop (10:ℝ)] with x hx
    have d (y : ℝ) (hy : y ∈ Icc 10 x) :
        HasDerivAt (fun z => log z-log (z+1)) (telescoper y) y := by
      have p : 0 < y := by linarith [hy.1]
      convert! (hasDerivAt_log p.ne').sub (((hasDerivAt_id' y).add_const 1).log (by positivity)) using 1
      unfold telescoper; field_simp; ring
    rw [theorem_5_3_1 (F := fun z => log z-log (z+1))
      (fun y hy => (d y hy).continuousAt.continuousWithinAt)
      (fun y hy => d y (Ioo_subset_Icc_self hy)) (decRay h _ hx)]
    have p : 0 < x := by linarith
    simp only [Function.comp_apply]
    rw [show 1+x⁻¹ = (x+1)/x by field_simp,log_div (by positivity) p.ne',show (10:ℝ)+1 = 11 by norm_num]
    ring
  obtain ⟨S,t,l,r⟩ := sampleLimit h (fun x hx => by
    have : 0 < x := by linarith
    unfold telescoper; positivity) k
  norm_num [telescoper] at r
  exact ⟨S,t,l,by linarith⟩

theorem exercise_5_5_3_a :
    ∃ S, SampleSum telescoper 1 S ∧
      samples telescoper 1 9 + (log 11-log 10) ≤ S ∧
      S ≤ samples telescoper 1 9 + (log 11-log 10) + 0.01 := by
  obtain ⟨S,t,l,r⟩ := telescoperTail
  refine ⟨samples telescoper 1 9 + S,?_,by linarith,by linarith⟩
  apply (tendsto_add_atTop_iff_nat 9).mp
  apply (Tendsto.const_add _ t).congr'
  filter_upwards with n
  unfold samples; rw [Nat.add_comm n 9,Finset.sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by push_cast; congr 1; ring
abbrev TelescoperTailByIntegralTest := exercise_5_5_3_a

theorem p224_l59 (n : ℕ) :
    samples telescoper 1 n = 1-1/((n:ℝ)+1) := by
  induction n with
  | zero => simp [samples]
  | succ n ih =>
    unfold samples at *
    rw [Finset.sum_range_succ,ih,telescoper]
    push_cast; rw [add_comm (1:ℝ) (n:ℝ)]; field_simp; ring
abbrev TelescoperFiniteSum := p224_l59

theorem exercise_5_5_3_b :
    SampleSum telescoper 1 1 ∧
    samples telescoper 1 9 + (log 11-log 10) ≤ 1 ∧
    1 ≤ samples telescoper 1 9 + (log 11-log 10) + 0.01 := by
  have t : SampleSum telescoper 1 1 := by
    simpa [SampleSum,funext p224_l59] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1:ℝ))
  obtain ⟨S,u,l,r⟩ := exercise_5_5_3_a
  have v := tendsto_nhds_unique u t
  exact ⟨t,l.trans v.le,v.ge.trans r⟩
abbrev TelescopingVersusEstimate := exercise_5_5_3_b

end Lebl.BasicAnalysis1.Chapter05
