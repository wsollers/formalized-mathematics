import Bridger.RealAnalysisConstructive.Chapter07.Abel
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Set Filter Topology Real Chapter03
variable {x a b : ℝ}

theorem p257_l25 : PW geo pole (Ioo (-1) 1) ∧ ¬U geo pole (Ioo (-1) 1) :=
  ⟨example_7_1_5,p241_l23⟩
abbrev p258_l30 := @hasSum_geometric_of_norm_lt_one

def squareTerm (n : ℕ) (x : ℝ) := x^(n+1)/((n:ℝ)+1)^2
lemma squares : US squareTerm (Icc (-1) 1) ∧ US (mags squareTerm) (Icc (-1) 1) := by
  apply theorem_7_1_19 (M := ps 2) (fun n => by unfold ps; positivity)
    ((exercise_7_2_8_a _).mpr (by norm_num))
  intro n x i; rw [squareTerm,abs_div,abs_pow,abs_of_pos (by positivity : 0 < ((n:ℝ)+1)^2),ps,rpow_two]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (abs_le.mpr i)) (by positivity)

lemma beyondOne {p : ℕ} (h : 1 < |x|) :
    ¬Conv (fun n : ℕ => x^(n+1)/((n:ℝ)+1)^p) := by
  intro k
  have z := abs_pos.mp (zero_lt_one.trans h)
  have d : |x⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h
  have w := (proposition_3_3_13 k).1.mul
    ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_const_mul_const_pow_of_abs_lt_one p d))
  have l : Lim (fun _ => (1:ℝ)) 0 := by
    rw [zero_mul] at w; apply w.congr; intro n
    simp only [Nat.cast_succ,inv_pow]; field_simp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds l)

theorem p262_l18 (z : x ≠ 0) :
    (∀ k : ℕ, 0 < k → (x^(k+1)/(2^(k+1)*((k:ℝ)+1)^2))/(x^k/(2^k*(k:ℝ)^2)) =
      ((k:ℝ)/(k+1))^2*(x/2)) ∧ Lim (fun k => ((k:ℝ)/(k+1))^2*(x/2)) (x/2) := by
  refine ⟨fun k p => by rw [pow_succ,pow_succ (2:ℝ)]; field_simp,?_⟩
  have h := (((p133_l119.1.const_sub 1).pow 2).mul_const (x/2))
  simp only [sub_zero,one_pow,one_mul] at h
  exact h.congr fun n => by unfold harm; field_simp; ring

theorem example_7_3_27 :
    let u : FS := fun n x => x^(n+1)/(2^(n+1)*((n:ℝ)+1)^2)
    US u (Icc (-2) 2) ∧ US (mags u) (Icc (-2) 2) ∧
    ∀ x, Conv (fun n => u n x) ↔ |x| ≤ 2 := by
  intro u
  have E (n x) : u n x = squareTerm n (x/2) := by unfold u squareTerm; rw [div_pow]; field_simp <;> ring
  have W (x : ℝ) (i : x ∈ Icc (-2:ℝ) 2) : x/2 ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith [i.1],by linarith [i.2]⟩
  obtain ⟨⟨f,t⟩,⟨g,k⟩⟩ := squares
  have A : U (sums u) (fun x => f (x/2)) (Icc (-2) 2) := by
    intro e p; obtain ⟨N,l⟩ := t e p
    exact ⟨N,fun n j x i => by simpa [sums,E] using l n j _ (W x i)⟩
  refine ⟨⟨_,A⟩,⟨fun x => g (x/2),?_⟩,fun x => ⟨fun h => ?_,fun i => ⟨_,point A x (abs_le.mp i)⟩⟩⟩
  · intro e p; obtain ⟨N,l⟩ := k e p
    exact ⟨N,fun n j x i => by simpa [sums,mags,E] using l n j _ (W x i)⟩
  by_contra! l
  exact beyondOne (p := 2) (x := x/2) (by rw [abs_div]; norm_num; linarith) (by simpa [E,squareTerm] using h)

abbrev example_7_3_32_geometric := example_7_3_15
theorem example_7_3_32_logs : PW (sums logWeight) negLog (Ico (-1) 1) ∧
    PW (fun n x => -sums logWeight n (-x)) (fun x => log (1+x)) (Ioc (-1) 1) :=
  ⟨exercise_7_2_3_d.1,fun x i => point (exercise_7_2_4 i.1 i.2).2.1 x (by simp)⟩

theorem example_7_3_32_odd (i : |x| < 1) :
    HasSum (fun n : ℕ => 2*(1/(2*n+1:ℝ))*x^(2*n+1)) (log ((1+x)/(1-x))) := by
  obtain ⟨p,q⟩ := abs_lt.mp i
  rw [log_div (by linarith) (by linarith)]; exact hasSum_log_sub_log_of_abs_lt_one i

theorem example_7_3_32_endpoint_counterexample : ¬Absolute definition_3_3_35 := corollary_3_3_36.2
theorem example_7_3_32_endpoint_corrected (q : a < 1) :
    U (fun n x => -sums logWeight n (-x)) (fun x => log (1+x)) (Icc (-a) 1) :=
  (exercise_7_2_4 (by linarith) le_rfl).2.1

theorem p265_l20 : SumTo (fun n => logWeight n (1/2)) (log 2) ∧
    ∀ n, |logWeight n (1/2)| ≤ (1/2:ℝ)^(n+1) := by
  constructor
  · change SumTo (fun n => logWeight n (1/2)) _
    have K : SumTo (fun n => logWeight n (1/2)) (negLog (1/2)) := exercise_7_2_3_d.1 (1/2) (by constructor <;> norm_num)
    rw [show negLog (1/2) = log 2 by unfold negLog; rw [show (1:ℝ)-1/2 = 2⁻¹ by norm_num,log_inv,neg_neg]] at K; exact K
  intro n; unfold logWeight harm; rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr (by simp))

theorem p265_l24 (h : 0 < x) :
    let y := (x-1)/(x+1)
    |y| < 1 ∧ HasSum (fun n : ℕ => 2*(1/(2*n+1:ℝ))*y^(2*n+1)) (log x) := by
  intro y
  have t : |y| < 1 := by unfold y; rw [abs_div,abs_of_pos (by positivity : 0 < x+1),
    div_lt_one (by positivity),abs_lt]; constructor <;> linarith
  have E : (1+y)/(1-y) = x := by
    rw [div_eq_iff (sub_ne_zero.mpr (abs_lt.mp t).2.ne')]; unfold y; field_simp; ring
  exact ⟨t,by simpa [E] using example_7_3_32_odd t⟩

theorem p265_l27 (i : |x| < 1) :
    SumTo (fun n : ℕ => (-1:ℝ)^n*x^(2*n)) (1/(1+x^2)) := by
  simp_rw [pow_mul,← mul_pow,neg_one_mul]; simpa only [one_div,sub_neg_eq_add] using ofSum (hasSum_geometric_of_abs_lt_one
    (show |-(x^2)| < 1 by rw [abs_neg,abs_pow]; nlinarith [abs_nonneg x]))

theorem example_7_3_32_arctan (i : |x| ≤ 1) :
    SumTo (fun n : ℕ => (-1:ℝ)^n*x^(2*n+1)/(2*n+1:ℝ)) (arctan x) := by
  rcases i.lt_or_eq with p|p
  · simpa using ofSum (Real.hasSum_arctan (by rwa [Real.norm_eq_abs] : ‖x‖ < 1))
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp p with rfl|rfl
  · simpa [arctan_one] using exercise_3_3_10_b
  change Tendsto (fun N => ∑ n ∈ Finset.range N, (-1:ℝ)^n*(-1)^(2*n+1)/(2*n+1:ℝ)) atTop _
  simpa [SumTo,pref,pow_succ,pow_mul,arctan_one,neg_div] using (exercise_3_3_10_b.neg : Tendsto (fun n => -pref (fun i => (-1:ℝ)^i/(2*i+1)) n) atTop (𝓝 (-(π/4))))

theorem example_7_3_33 (a b : ℝ) :
    U Epoly exp (Icc a b) ∧ US (mags (fun n x => x^n/(n.factorial:ℝ))) (Icc a b) ∧
    Chapter06.UD exp exp (Icc a b) := by
  have E := funext exercise_7_2_5_d
  refine ⟨E ▸ exercise_7_2_5_a Subset.rfl,⟨_,major (summable_pow_div_factorial (max |a| |b|)) ?_⟩,
    by simpa [E] using exercise_7_2_5_c (Subset.rfl : Icc a b ⊆ _)⟩
  intro n x i
  simp [mags,abs_div,abs_pow]; gcongr; exact unitBound i

theorem exercise_7_3_1_counterexample :
    let u : FS := fun n _ => harm n
    (∀ n x, u (n+1) x ≤ u n x) ∧ U u (fun _ => 0) univ ∧
      ¬US (fun n x => u 0 x*(-1)^n) univ := by
  intro u
  refine ⟨fun n x => by unfold u harm; gcongr <;> norm_num,
    envelope p133_l119.1 (Eventually.of_forall fun n x _ => by
      simp [u,abs_of_nonneg (show 0 ≤ harm n by unfold harm; positivity)]),?_⟩
  rintro ⟨f,h⟩
  have k : Conv (fun n => u 0 0*(-1)^n) := ⟨f 0,point h 0 (mem_univ _)⟩
  have z := (proposition_3_3_13 k).1.abs
  have j := ge_of_tendsto z (Eventually.of_forall fun n =>
    show 1 ≤ |u 0 0*(-1)^n| by simp [u,harm,abs_pow])
  norm_num at j

abbrev exercise_7_3_1_corrected := @alternatingU
theorem exercise_7_3_1_examples :
    Absolute (fun n => (-1:ℝ)^n*(1/2)^n) ∧ Conditional definition_3_3_35 :=
  ⟨absolute_iff.mpr (by simpa only [mul_pow] using (hasSum_geometric_of_abs_lt_one
    (by norm_num : |(-1:ℝ)*(1/2)| < 1)).summable),corollary_3_3_36⟩

theorem exercise_7_3_7_a (x : ℝ) : Conv (fun n => x^n) ↔ |x| < 1 := by
  simpa only [show terms (fun n : ℕ => (1:Polynomial ℝ).eval (n:ℝ)) x = fun n => x^n by funext n; simp [terms,term]] using exercise_7_3_3_corrected 1 one_ne_zero x
theorem exercise_7_3_7_b (x : ℝ) : Conv (fun n => squareTerm n x) ↔ |x| ≤ 1 := by
  obtain ⟨_,l⟩ := squares.1
  exact ⟨fun k => le_of_not_gt fun z => beyondOne (p := 2) z k,fun i => ⟨_,point l x (abs_le.mp i)⟩⟩
theorem exercise_7_3_7_c_counterexample : ¬Conv (fun n => (1/2:ℝ)*harm n) := by
  rintro ⟨L,h⟩; apply p133_l119.2; refine ⟨2*L,?_⟩
  change Tendsto (fun n => ∑ j ∈ Finset.range n, harm j) atTop _
  simpa [SumTo,pref,Finset.mul_sum,← mul_assoc] using h.const_mul 2
theorem exercise_7_3_7_c_corrected (x : ℝ) : Conv (fun n => logWeight n x) ↔ x ∈ Ico (-1) 1 := by
  refine ⟨fun h => ?_,fun i => ⟨_,exercise_7_2_3_d.1 _ i⟩⟩
  have l : |x| ≤ 1 := le_of_not_gt fun p => beyondOne (p := 1) p
    (by simpa [logWeight,harm,div_eq_mul_inv] using h)
  exact ⟨(abs_le.mp l).1,lt_of_le_of_ne (abs_le.mp l).2 (fun z => p133_l119.2 (by simpa [z,logWeight] using h))⟩
theorem exercise_7_3_7_d (x : ℝ) : Conv (fun n => logWeight n (-x)) ↔ x ∈ Ioc (-1) 1 := by
  rw [exercise_7_3_7_c_corrected]; simp only [mem_Ico,mem_Ioc]; constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
theorem remark_7_3_24_3 (x : ℝ) :
    (Conv (fun n => x^n) ↔ |x| < 1) ∧ (Conv (fun n => squareTerm n x) ↔ |x| ≤ 1) ∧
    (Conv (fun n => logWeight n x) ↔ x ∈ Ico (-1) 1) ∧
    (Conv (fun n => logWeight n (-x)) ↔ x ∈ Ioc (-1) 1) :=
  ⟨exercise_7_3_7_a x,exercise_7_3_7_b x,exercise_7_3_7_c_corrected x,exercise_7_3_7_d x⟩

def pairedLog (n : ℕ) (x : ℝ) := x^(2*n+1)/(2*n+1:ℝ)-x^(n+1)/(2*n+2:ℝ)
theorem exercise_7_3_12_hint (p : |x| < 1) : SumTo (fun n => pairedLog n x) (log (1+x)/2) := by
  have h := ((hasSum_log_sub_log_of_abs_lt_one p).sub (hasSum_pow_div_log_of_abs_lt_one p)).div_const 2
  convert ofSum h using 1
  · ext n; unfold pairedLog; field_simp <;> ring
  ring
theorem exercise_7_3_12 (p : 0 < a) (q : a < 1) :
    U (sums pairedLog) (fun x => log (1+x)/2) (Icc (-a) a) := by
  apply identify _ (fun _ i => exercise_7_3_12_hint ((abs_le.mpr i).trans_lt q))
  refine ⟨_,major ((summable_geometric_of_lt_one p.le q).mul_left 2) ?_⟩
  intro n x i
  have t (m : ℕ) (k : n ≤ m) (r : ℝ) (d : 1 ≤ r) : |x^m/r| ≤ a^n := by
    rw [abs_div,abs_pow,abs_of_pos (by linarith : 0 < r)]
    exact (div_le_self (by positivity) d).trans ((pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr i) m).trans
      (pow_le_pow_of_le_one p.le q.le k))
  rw [pairedLog,show 2*a^n = a^n+a^n by ring]; exact (abs_sub _ _).trans
    (add_le_add (t (2*n+1) (by omega) (2*n+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])) (t (n+1) (by omega) (2*n+2) (by linarith [Nat.cast_nonneg (α := ℝ) n])))

theorem exercise_7_3_12_endpoint : SumTo (fun n => pairedLog n 1) (log 2) ∧
    ¬∃ s, pairedLog = term s := by
  constructor
  · have E (n) : pref (fun n => pairedLog n 1) n = pref definition_3_3_35 (2*n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [step,ih,Nat.mul_succ,step,step]; simp [pairedLog,definition_3_3_35,signed,harm,pow_succ,pow_mul]
        ring
    exact (exercise_3_3_10_a.comp (tendsto_atTop_mono
      (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id)).congr (fun n => (E n).symm)
  rintro ⟨s,h⟩
  have j := congrFun (congrFun h 0) 0
  have k := congrFun (congrFun h 0) 1
  norm_num [pairedLog,term] at j k; linarith

abbrev GeometricRestriction := @p257_l25
abbrev ComplexGeometricComparison := @p258_l30
abbrev ConsecutiveSquareRatio := @p262_l18
abbrev SquareRadiusTwo := @example_7_3_27
abbrev TwoGeometricSeries := @example_7_3_32_geometric
abbrev TwoLogSeries := @example_7_3_32_logs
abbrev OddLogSeries := @example_7_3_32_odd
abbrev HarmonicNotAbsolute := @example_7_3_32_endpoint_counterexample
abbrev RightLogUniform := @example_7_3_32_endpoint_corrected
abbrev HalfLogSeries := @p265_l20
abbrev PositiveLogArgument := @p265_l24
abbrev SquaredGeometric := @p265_l27
abbrev ArctangentEndpoints := @example_7_3_32_arctan
abbrev ExponentialPower := @example_7_3_33
abbrev FixedAlternatingFactor := @exercise_7_3_1_counterexample
abbrev AlternatingFunctions := @exercise_7_3_1_corrected
abbrev AlternationExamples := @exercise_7_3_1_examples
abbrev NeitherEndpoint := @exercise_7_3_7_a
abbrev BothEndpoints := @exercise_7_3_7_b
abbrev ScalarHarmonicFailure := @exercise_7_3_7_c_counterexample
abbrev LeftEndpointOnly := @exercise_7_3_7_c_corrected
abbrev RightEndpointOnly := @exercise_7_3_7_d
abbrev BoundaryFreedom := @remark_7_3_24_3
abbrev PairedLogsHint := @exercise_7_3_12_hint
abbrev PairedLogsInterior := @exercise_7_3_12
abbrev PairedLogsBoundary := @exercise_7_3_12_endpoint

end
end Bridger.RealAnalysisConstructive.Chapter07
