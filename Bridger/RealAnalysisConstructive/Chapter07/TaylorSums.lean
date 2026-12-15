import Bridger.RealAnalysisConstructive.Chapter07.Binomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Filter Set Topology Real Chapter03 Chapter06
variable {x c : ℝ}

lemma growTerm {s : SeqR} (h : ∀ᶠ n in atTop, 1 ≤ |s n|) : ¬Lim s 0 := by
  intro l; have := ge_of_tendsto l.abs h; norm_num at this

theorem exercise_7_4_1_a (x : ℝ) :
    let s := fun n : ℕ => ((n:ℝ)+1)*x^n
    (Conv s ↔ |x| < 1) ∧ (|x| < 1 → SumTo s (1/(1-x)^2)) := by
  intro s
  have A (i : |x| < 1) : SumTo s (1/(1-x)^2) := by
    simpa [s] using ofSum (hasSum_choose_mul_geometric_of_norm_lt_one 1 (r := x) (by simpa using i))
  exact ⟨⟨fun h => lt_of_not_ge fun p => unitFailure (s := fun n => (n:ℝ)+1)
    (growTerm (Eventually.of_forall fun n => by rw [abs_of_nonneg (by positivity)]; simp)) p h,
    fun i => ⟨_,A i⟩⟩,A⟩

theorem exercise_7_4_1_b (x : ℝ) :
    let s := fun n : ℕ => ((n:ℝ)+1)^2*x^n
    (Conv s ↔ |x| < 1) ∧ (|x| < 1 → SumTo s ((1+x)/(1-x)^3)) := by
  intro s
  have A (i : |x| < 1) : SumTo s ((1+x)/(1-x)^3) := by
    let g := fun y : ℝ => y/(1-y)^2
    have H : Rep (fun n => n) g (Ioo (-1) 1) := fun _ l => example_7_3_26.2 _ (abs_lt.mpr l)
    have z : 1-x ≠ 0 := by linarith [(abs_lt.mp i).2]
    have d : HasDerivAt g ((1+x)/(1-x)^3) x := by
      apply ((hasDerivAt_id' x).div (((hasDerivAt_id' x).const_sub 1).pow 2) (pow_ne_zero _ z)).congr_deriv
      simp only [Pi.pow_apply]; field_simp; ring
    have K := (corollary_7_3_13 one_pos H).1 x (abs_lt.mp i)
    unfold definition_7_3_5 at K
    rw [d.deriv, show terms (ds (fun n : ℕ => (n:ℝ))) x = s by funext n; simp [s,terms,term,ds,sq]] at K
    exact K
  exact ⟨⟨fun h => lt_of_not_ge fun p => unitFailure (s := fun n => ((n:ℝ)+1)^2)
    (growTerm (Eventually.of_forall fun n => by rw [abs_of_nonneg (by positivity)]; exact one_le_pow₀ (by simp))) p h,
    fun i => ⟨_,A i⟩⟩,A⟩

def doubleDen (x : ℝ) (n : ℕ) := x^(n+3)/(((n:ℝ)+1)*(n+3))

theorem exercise_7_4_1_c (x : ℝ) :
    (Conv (doubleDen x) ↔ |x| ≤ 1) ∧ (|x| ≤ 1 → SumTo (doubleDen x)
      (if x = 1 then 3/4 else ((1-x^2)*log (1-x)+x+x^2/2)/2)) := by
  have A (i : |x| ≤ 1) : SumTo (doubleDen x)
      (if x = 1 then 3/4 else ((1-x^2)*log (1-x)+x+x^2/2)/2) := by
    split
    · subst x
      have E (n) : pref (doubleDen 1) n = 3/4-(harm n+harm (n+1))/2 := by
        induction n with
        | zero => norm_num [pref,harm]
        | succ n ih => rw [step,ih]; unfold doubleDen harm; push_cast; simp; field_simp; ring
      change Tendsto (fun n => pref (doubleDen 1) n) atTop _
      simp_rw [E]; simpa using ((p133_l119.1.add
        ((tendsto_add_atTop_iff_nat 1).mpr p133_l119.1)).div_const 2).const_sub (3/4)
    next z =>
      have h := exercise_7_2_3_d.1 x ⟨(abs_le.mp i).1,lt_of_le_of_ne (abs_le.mp i).2 z⟩
      have k := (proposition_3_3_11_2 _ 2 _).mp (show SumTo (fun n => logWeight n x) _ from h)
      convert proposition_3_3_3 h k (x^2/2) (-1/2) using 1
      · ext n; unfold doubleDen tail logWeight harm
        rw [show 2+n = n+2 by omega]; push_cast; field_simp; ring
      simp [negLog,pref,Finset.sum_range_succ,logWeight,harm]; ring
  refine ⟨⟨fun k => le_of_not_gt fun h => ?_,fun i => ⟨_,A i⟩⟩,A⟩
  have z := abs_pos.mp (zero_lt_one.trans h)
  have w := (proposition_3_3_13 k).1.mul (polyNull
    ((Polynomial.X+1)*(Polynomial.X+3) : Polynomial ℝ) (x := x⁻¹)
    (by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ h))
  rw [zero_mul] at w
  exact (pow_ne_zero 3 z) (tendsto_nhds_unique (tendsto_const_nhds (x := x^3))
    (w.congr fun n => by simp [doubleDen,terms,term,inv_pow,pow_add]; field_simp))

theorem exercise_7_4_5_hint (x : ℝ) : SumTo (fun n => x^n/(n.factorial:ℝ)) (exp x) ∧
    SumTo (fun n => n*(x^n/(n.factorial:ℝ))) (x*exp x) := by
  have t : SumTo (fun n => x^n/(n.factorial:ℝ)) (exp x) := by
    rw [← exercise_7_2_5_d]; exact ofSum (Real.summable_pow_div_factorial x).hasSum
  refine ⟨t,?_⟩
  rw [proposition_3_3_11_2 _ 1]; convert t.scale x using 1
  · ext n; rw [tail,add_comm 1 n,Nat.factorial_succ,pow_succ]; push_cast; field_simp
  simp [pref]

theorem exercise_7_4_5_a_1 :
    SumTo (fun n : ℕ => (2:ℝ)⁻¹^n/(n+3:ℝ)) (8*log 2-5) := by
  convert ((proposition_3_3_11_2 _ 2 _).mp p265_l20.1).scale 8 using 1
  · ext n; unfold tail logWeight harm; rw [show 2+n = n+2 by omega]; dsimp only; push_cast
    simp [one_div,pow_succ]; ring
  norm_num [pref,Finset.sum_range_succ,logWeight,harm]; ring

theorem exercise_7_4_5_a_2 : SumTo (fun n : ℕ => ((n:ℝ)+3)/2^n) 8 := by
  have h := example_7_3_26.2 (1/2) (by norm_num)
  convert proposition_3_3_3 h (corollary_3_3_9 1 (by norm_num : |(1/2:ℝ)| < 1)) 1 3 using 1
  · ext n; simp [terms,term,div_pow,div_eq_mul_inv]; ring
  norm_num
theorem exercise_7_4_5_b : SumTo (fun n : ℕ => 1/((2*n).factorial:ℝ)) (cosh 1) := by
  simpa using ofSum (Real.hasSum_cosh 1)
theorem exercise_7_4_5_c : SumTo (fun n : ℕ => (n:ℝ)/2^n) 2 := by
  convert example_7_3_26.2 (1/2) (by norm_num) using 1
  · ext n; simp [terms,term,div_pow,div_eq_mul_inv]
  norm_num
theorem exercise_7_4_5_d :
    SumTo (fun n : ℕ => (-1:ℝ)^n/(((n:ℝ)+1)*(n+2))) (2*log 2-1) := by
  convert proposition_3_3_3 exercise_3_3_10_a
    ((proposition_3_3_11_2 _ 1 _).mp exercise_3_3_10_a) 1 1 using 1
  · ext n; simp [definition_3_3_35,signed,harm,tail,add_comm 1 n,pow_succ]; field_simp; ring
  norm_num [pref,definition_3_3_35,signed,harm]; ring
theorem exercise_7_4_5_e :
    SumTo (fun n : ℕ => (-1:ℝ)^(n+2)/(((n:ℝ)+2)^2+(n+2)-2)) ((2*log 2-5/6)/3) := by
  convert proposition_3_3_3 exercise_3_3_10_a
    ((proposition_3_3_11_2 _ 3 _).mp exercise_3_3_10_a) (1/3) (1/3) using 1
  · ext n; simp [definition_3_3_35,signed,harm,tail,add_comm 3 n,pow_add]
    have z : ((n:ℝ)+2)^2+(n+2)-2 ≠ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    field_simp [z] <;> ring_nf
    all_goals field_simp <;> ring
  norm_num [pref,Finset.sum_range_succ,definition_3_3_35,signed,harm]; ring
theorem exercise_7_4_5_f : SumTo (fun n : ℕ => (3:ℝ)^n*(n+1)/n.factorial) (4*exp 3) := by
  convert proposition_3_3_3 (exercise_7_4_5_hint 3).1 (exercise_7_4_5_hint 3).2 1 1 using 1
  · ext; ring
  ring

def linearExp (A c : ℝ) (n : ℕ) := exp c*(A+c+n)/n.factorial

lemma linearExpansion (A c x : ℝ) : SumTo (terms (linearExp A c) (x-c)) ((A+x)*exp x) := by
  obtain ⟨h,k⟩ := exercise_7_4_5_hint (x-c)
  convert proposition_3_3_3 h k (exp c*(A+c)) (exp c) using 1
  · ext; unfold terms term linearExp; ring
  rw [exp_sub]; field_simp; ring

theorem exercise_7_4_4_f (x : ℝ) :
    SumTo (terms (linearExp 1 1) (x-1)) ((x+1)*exp x) := by simpa [add_comm] using linearExpansion 1 1 x

theorem exercise_7_4_6 {f : ℝ → ℝ} (d : ∀ x, HasDerivAt f (f x+exp x) x) (c x : ℝ) :
    f x = (f 0+x)*exp x ∧ SumTo (terms (linearExp (f 0) c) (x-c)) (f x) := by
  have D (y : ℝ) : HasDerivAt (fun z => f z/exp z-z) 0 y := by
    apply (((d y).div (hasDerivAt_exp y) (exp_pos y).ne').sub (hasDerivAt_id' y)).congr_deriv
    field_simp; ring
  have k := corollary_6_3_3 ordConnected_univ
    (smoothD ordConnected_univ (fun x _ => D x) (Chapter04.constantUC 0 _)) (fun _ _ => rfl)
    (x := x) trivial (y := 0) trivial
  have E : f x = (f 0+x)*exp x := (div_eq_iff (exp_pos x).ne').mp (by simp at k; linarith)
  exact ⟨E,E.symm ▸ linearExpansion (f 0) c x⟩

abbrev FirstGeometricDerivative := @exercise_7_4_1_a
abbrev SecondGeometricDerivative := @exercise_7_4_1_b
abbrev IntegratedDifference := @exercise_7_4_1_c
abbrev TaylorValuesHint := @exercise_7_4_5_hint
abbrev HalfLogTail := @exercise_7_4_5_a_1
abbrev HalfLinearSum := @exercise_7_4_5_a_2
abbrev EvenFactorials := @exercise_7_4_5_b
abbrev HalfMoment := @exercise_7_4_5_c
abbrev AdjacentAlternation := @exercise_7_4_5_d
abbrev ThreeApartAlternation := @exercise_7_4_5_e
abbrev ThirdExponentialMoment := @exercise_7_4_5_f
abbrev AffineExponential := @exercise_7_4_4_f
abbrev ForcedExponentialEquation := @exercise_7_4_6

end
end Bridger.RealAnalysisConstructive.Chapter07
