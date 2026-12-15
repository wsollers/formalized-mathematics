import Bridger.RealAnalysisConstructive.Chapter07.Periods
import Bridger.RealAnalysisConstructive.Chapter07.TaylorIntervals

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Filter Set Topology Real Chapter03 Chapter04 Chapter06
variable {x a b : ℝ}

def cosRow (n : ℕ) (x : ℝ) := cos ((n+1:ℝ)*x)/(1+((n:ℝ)+1)^2)
def cosSpeed (n : ℕ) := ((n:ℝ)+1)/(1+((n:ℝ)+1)^2)
def squareWave (n : ℕ) (x : ℝ) := sin ((n+1:ℝ)*x^2)/(1+((n:ℝ)+1)^3)
def squareSpeed (n : ℕ) (x : ℝ) := 2*x*((n:ℝ)+1)*cos ((n+1:ℝ)*x^2)/(1+((n:ℝ)+1)^3)

theorem exercise_7_5_8_hint (n : ℕ) (x : ℝ) :
    |cosRow n x| ≤ ps 2 n ∧ |squareSpeed n x| ≤ 2*|x| * ps 2 n := by
  have t : 0 < (n:ℝ)+1 := by positivity
  unfold cosRow squareSpeed ps
  rw [rpow_two,abs_div,abs_of_pos (by positivity : 0 < 1+((n:ℝ)+1)^2),abs_div,
    abs_of_pos (by positivity : 0 < 1+((n:ℝ)+1)^3),abs_mul,abs_mul,abs_mul,abs_of_pos t]
  constructor
  · gcongr; exact abs_cos_le_one _; linarith
  calc
    _ ≤ 2*|x| * ((n:ℝ)+1)*1/((n:ℝ)+1)^3 := by
      rw [abs_of_pos (by norm_num : (0:ℝ)<2)]; gcongr; exact abs_cos_le_one _; linarith
    _ = _ := by field_simp

theorem exercise_7_5_8_a : ∃ f g, U (sums cosRow) f (Icc (π/6) (11*π/6)) ∧
    U (sums (fun n x => -(cosSpeed n*wave sin x n))) g (Icc (π/6) (11*π/6)) ∧
    UD f g (Icc (π/6) (11*π/6)) := by
  let S := Icc (π/6) (11*π/6)
  have C := major (u := cosRow) (S := S) (psSummable (by norm_num : (1:ℝ)<2))
    (fun n x _ => (exercise_7_5_8_hint n x).1)
  obtain ⟨y,i,w⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith [pi_pos] : π/6 ≤ 11*π/6))
    (show ContinuousOn (fun x => |sin (x/2)|) S by fun_prop)
  have p := sin_pos_of_pos_of_lt_pi (show 0 < y/2 by linarith [i.1,pi_pos]) (by linarith [i.2,pi_pos])
  have H : US (fun n x => cosSpeed n*wave sin x n) S := by
    apply theorem_7_1_21 (u := fun n x => wave sin x n) (v := fun n _ => cosSpeed n)
      (B := 1/|sin (y/2)|)
    · intro x j n
      apply ((p143_l36 (abs_pos.mp ((abs_pos.mpr p.ne').trans_le (w j)))).1 n).trans
      rw [abs_div,abs_one]; exact one_div_le_one_div_of_le (abs_pos.mpr p.ne') (w j)
    · apply envelope p133_l119.1
      apply Eventually.of_forall; intro n _ _
      rw [sub_zero,cosSpeed,abs_of_pos (by positivity),harm]; field_simp; linarith
    intro n _ _; unfold cosSpeed; push_cast; field_simp; nlinarith
  obtain ⟨g,k⟩ := H
  have K : U (sums (fun n x => -(cosSpeed n*wave sin x n))) (fun x => -g x) S := by
    change U (fun n x => ∑ i ∈ Finset.range n, -(cosSpeed i * Chapter03.wave sin x i)) _ _
    simpa [sums,pref] using exercise_7_1_17 k k (-1) 0
  refine ⟨_,_,C,K,corollary_7_2_6 ordConnected_Icc Subset.rfl (prefixUD ?_) C K⟩
  intro n
  apply smoothD ordConnected_Icc _ (compactUC (by unfold Chapter03.wave; fun_prop))
  intro x _
  apply (((hasDerivAt_id' x).const_mul ((n:ℝ)+1)).cos.div_const (1+((n:ℝ)+1)^2)).congr_deriv
  unfold cosSpeed Chapter03.wave; ring

lemma boundedSquare {R : ℝ} (q : 0 < R) : ∃ f g, U (sums squareWave) f (Icc (-R) R) ∧
    U (sums squareSpeed) g (Icc (-R) R) ∧ UD f g (Icc (-R) R) := by
  have D := major (u := squareSpeed) (S := Icc (-R) R)
    ((psSummable (by norm_num : (1:ℝ)<2)).mul_left (2*R)) (fun n x i =>
      (exercise_7_5_8_hint _ _).2.trans (by unfold ps; gcongr; exact abs_le.mpr i))
  have A := theorem_7_2_5 ordConnected_Icc Subset.rfl (prefixUD (u := squareWave)
    (v := squareSpeed) (fun n => by
      apply smoothD ordConnected_Icc _ (compactUC (by unfold squareSpeed; fun_prop))
      intro x _
      apply ((((hasDerivAt_id' x).pow 2).const_mul ((n:ℝ)+1)).sin.div_const (1+((n:ℝ)+1)^3)).congr_deriv
      unfold squareSpeed; norm_num; ring)) D (show (0:ℝ) ∈ Icc (-R) R from ⟨by linarith,q.le⟩)
    (show Lim (fun n => sums squareWave n 0) 0 by simp [sums,pref,squareWave,Lim])
  exact ⟨_,_,A.1,D,A.2⟩

theorem exercise_7_5_8_b : ∃ f, PW (sums squareWave) f univ ∧
    ∀ x, HasDerivAt f (∑' n, squareSpeed n x) x := by
  choose F G C D U using fun x : ℝ => boundedSquare (by positivity : 0 < |x|+1)
  let f := fun x => F x x
  have i (x : ℝ) : x ∈ Ioo (-(|x|+1)) (|x|+1) := abs_lt.mp (lt_add_one _)
  have H : PW (sums squareWave) f univ := fun x _ => point (C x) x (Ioo_subset_Icc_self (i x))
  refine ⟨f,H,fun x => ?_⟩
  have J := (withinD (U x) (Ioo_subset_Icc_self (i x))).hasDerivAt (Icc_mem_nhds (i x).1 (i x).2)
  have W := D x
  have L : Summable (fun n => squareSpeed n x) :=
    ((psSummable (by norm_num : (1:ℝ)<2)).mul_left (2*|x|)).of_norm_bounded
      (fun n => by rw [Real.norm_eq_abs]; exact (exercise_7_5_8_hint _ _).2)
  rw [← tendsto_nhds_unique (point W x (Ioo_subset_Icc_self (i x))) (ofSum L.hasSum)]
  exact J.congr_of_eventuallyEq (by
    filter_upwards [Icc_mem_nhds (i x).1 (i x).2] with y j
    exact tendsto_nhds_unique (H y trivial) (point (C x) y j))

theorem exercise_7_5_8_c (l : -(π/4) < a) (r : b < π/4) (o : a ≤ b) :
    ∃ f g, U (sums (fun n x => √(n:ℝ)*tan x^n)) f (Icc a b) ∧ UD f g (Icc a b) := by
  let s := fun n : ℕ => √(n:ℝ)
  have H : Inside s 1 := by
    intro x i
    apply theorem_3_3_17_1 _ ⟨_,example_7_3_26.2 |x| (by rwa [abs_abs])⟩
    filter_upwards [eventually_ge_atTop 1] with n j
    have J : (1:ℝ) ≤ n := by exact_mod_cast j
    rw [terms,term,terms,term,abs_mul,abs_pow,abs_of_nonneg (sqrt_nonneg _)]
    gcongr; exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  obtain ⟨F,k⟩ := makeRep H
  have M := strictMonoOn_tan.mono (show Icc (-(π/4)) (π/4) ⊆ Ioo (-(π/2)) (π/2) from
    fun _ i => ⟨by linarith [i.1,pi_pos],by linarith [i.2,pi_pos]⟩)
  have A := M (left_mem_Icc.mpr (by linarith [pi_pos])) ⟨l.le,o.trans r.le⟩ l
  have B := M ⟨l.le.trans o,r.le⟩ (right_mem_Icc.mpr (by linarith [pi_pos])) r
  rw [tan_neg,tan_pi_div_four] at A; rw [tan_pi_div_four] at B
  have C : MapsTo tan (Icc a b) (Icc (tan a) (tan b)) := by
    have D := M.monotoneOn.mono (Icc_subset_Icc l.le r.le)
    exact fun _ i => ⟨D (left_mem_Icc.mpr o) i i.1,D i (right_mem_Icc.mpr o) i.2⟩
  have t := (corollary_7_3_13 one_pos k).2 _ _ A B
  have v := (p283_l14 (by linarith [pi_pos] : -(π/2) < a) (by linarith [pi_pos] : b < π/2)).1
  refine ⟨_,_,?_,proposition_6_2_5 t v C (compactBound (proposition_6_1_11 t))
    (compactBound (proposition_6_1_11 v))⟩
  intro e p; obtain ⟨N,u⟩ := diskU k A B e p
  exact ⟨N,fun n j x i => u n j _ (C i)⟩

theorem exercise_7_5_9 : SumTo (fun n : ℕ => (-1:ℝ)^n/(2*n+1:ℝ)) (π/4) := by
  let a := fun n : ℕ => 1/(2*n+1:ℝ)
  have t : Lim a 0 := by
    simpa [Function.comp_def,harm,a] using p133_l119.1.comp
      (tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id)
  obtain ⟨L,h,_⟩ := exercise_3_3_8_c (a := a) (fun n => by unfold a; positivity)
    (fun i j p => by unfold a; gcongr) t
  obtain ⟨F,U,K,z,_⟩ := theorem_7_3_35 h
  have u : ContinuousWithinAt (fun x => x*F (x^2)) (Icc 0 1) 1 := by
    have C := Chapter05.ucCont K
    exact continuousWithinAt_id.mul ((C.comp (show ContinuousOn (fun x : ℝ => x^2) (Icc 0 1) by fun_prop)
      (fun _ i => ⟨sq_nonneg _,pow_le_one₀ i.1 i.2⟩)) 1 ⟨zero_le_one,le_rfl⟩)
  have V := u.tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset
    (Ico_mem_nhdsLT zero_lt_one) Ico_subset_Icc_self))
  have W : Tendsto arctan (𝓝[<] 1) (𝓝 (1*F (1^2))) := by
    apply V.congr'
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with x i
    have H := (show SumTo (terms (signed a) (x^2)) _ from point U _
      ⟨sq_nonneg x,pow_le_one₀ i.1 i.2.le⟩).scale x
    apply tendsto_nhds_unique H
    apply ofSum
    convert (Real.hasSum_arctan (x := x) (by rw [Real.norm_eq_abs,abs_of_nonneg i.1]; exact i.2)) using 1
    ext n; unfold terms term signed a; rw [pow_succ x (2*n),pow_mul]; push_cast; ring
  have E := tendsto_nhds_unique W (continuous_arctan.continuousWithinAt (x := 1) (s := Iio 1))
  rw [one_pow,one_mul,z,arctan_one] at E
  change SumTo (fun n => (-1:ℝ)^n * a n) L at h
  simpa [a,E,div_eq_mul_inv] using h

theorem p285_l05 (n : ℕ) :
    ¬Conv (fun k => (-1)^k) ∧
    let s := fun k : ℕ => (-1:ℝ)^k/(2*k+1:ℝ)
    |pref s (n+1)-π/4|+|π/4-pref s n| = 1/(2*n+1:ℝ) ∧
      |pref s n-π/4| ≤ 1/(2*n+1:ℝ) := by
  refine ⟨p130_l36.2.1,?_⟩
  let a := fun j : ℕ => 1/(2*j+1:ℝ)
  have d : Antitone a := fun i j l => by unfold a; gcongr
  have t : Lim a 0 := by
    simpa [Function.comp_def,harm,a] using p133_l119.1.comp
      (tendsto_atTop_mono (fun j : ℕ => show j ≤ 2*j by omega) tendsto_id)
  obtain ⟨L,k,w⟩ := exercise_3_3_8_c (a := a) (fun j => by unfold a; positivity) d t
  have eqs : signed a = (fun n : ℕ => (-1:ℝ)^n/(2*n+1:ℝ)) := by funext n; simp [signed,a,div_eq_mul_inv]
  rw [eqs] at k w
  have E : L = π/4 := tendsto_nhds_unique k exercise_7_5_9
  subst L
  simpa [a,abs_mul,abs_pow,div_eq_mul_inv,abs_of_pos (by positivity : 0 < 2*(n:ℝ)+1)] using w n (Nat.zero_le _)

theorem exercise_7_5_10_a (x : ℝ) :
    SumTo (fun n : ℕ => (-1:ℝ)^n*x^(6*n+3)/(2*n+1).factorial) (sin (x^3)) := by
  convert ofSum (Real.hasSum_sin (x^3)) using 1
  ext n; rw [← pow_mul,show 3*(2*n+1) = 6*n+3 by omega]

theorem exercise_7_5_10_b (x : ℝ) :
    SumTo (fun n => (3*trigRow 1 n x-trigRow 1 n (3*x))/4) (sin x^3) := by
  convert proposition_3_3_3 (ofSum (Real.hasSum_sin x)) (ofSum (Real.hasSum_sin (3*x))) (3/4) (-1/4) using 1
  · ext n; unfold trigRow; ring
  rw [sin_three_mul]; ring

theorem exercise_7_5_10_c (x : ℝ) :
    SumTo (fun n => (trigRow 1 n (4*x)-trigRow 1 n (2*x))/2) (sin x*cos (3*x)) := by
  convert proposition_3_3_3 (ofSum (Real.hasSum_sin (4*x))) (ofSum (Real.hasSum_sin (2*x))) (1/2) (-1/2) using 1
  · ext; unfold trigRow; ring
  rw [show 4*x = 3*x+x by ring,show 2*x = 3*x-x by ring,sin_add,sin_sub]; ring

theorem exercise_7_5_10_d (x : ℝ) :
    Lim (fun n => 5/8+3/8*trigPoly 0 n (4*x)) (sin x^6+cos x^6) := by
  convert ((definition_7_5_2_2 (4*x)).const_mul (3/8)).const_add (5/8) using 1
  rw [show 4*x = 2*(2*x) by ring,cos_two_mul,cos_two_mul]
  linear_combination (sin x^4+sin x^2*(1-cos x^2)+(1-cos x^2)^2)*(sin_sq_add_cos_sq x)

lemma cosTaylor (x : ℝ) : SumTo (terms (jet cos 1) (x-1)) (cos x) := by
  apply ordered.mp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have L := (tendsto_add_atTop_iff_nat 1).mpr (Real.summable_pow_div_factorial |x-1|).tendsto_atTop_zero
  apply squeeze_zero (fun _ => norm_nonneg _) _ L
  intro n
  have D : JetD cos (n+1) univ := by
    intro k _ t _
    rw [iteratedDeriv_succ]; exact (differentiable_iteratedDeriv_cos k t).hasDerivAt.hasDerivWithinAt
  have k := p274_l36_corrected (m := -1) (M := 1) D ordConnected_univ (mem_univ 1) (mem_univ x)
    (fun t _ => abs_le.mp (abs_iteratedDeriv_cos_le_one (n+1) t))
  simpa [Real.norm_eq_abs,remT,abs_sub_comm,Tpol,definition_7_4_4,polyAt,definition_3_3_1] using k

theorem exercise_7_5_10_e (x : ℝ) :
    let s := cauchyProduct (jet cos 1) (fun k => (-1)^k)
    (Conv (terms s (x-1)) ↔ x ∈ Ioo 0 2) ∧ (x ∈ Ioo 0 2 → SumTo (terms s (x-1)) (cos x/x)) := by
  intro s
  have H : Rep (jet cos 1) (fun t => cos (1+t)) (Ioo (-1) 1) :=
    fun t _ => by simpa [definition_7_3_5] using cosTaylor (1+t)
  have A (i : x ∈ Ioo (0:ℝ) 2) : SumTo (terms s (x-1)) (cos x/x) := by
    simpa [definition_7_3_5,s,pole,show 1+(x-1) = x by ring,div_eq_mul_inv] using
      (theorem_7_3_30_1 H example_7_3_15.2.1).2.2 (x-1)
        (by simp only [min_self]; constructor <;> linarith [i.1,i.2])
  have B : ¬Lim s 0 := by
    intro h
    have K := (tendsto_add_atTop_iff_nat 1).mpr (cosTaylor 0)
    have V : Lim (fun n => s n*(-1)^n) (cos 0) := by
      apply K.congr; intro n
      simp only [s,cauchyProduct,pref,Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j l
      have i := Nat.le_of_lt_succ (Finset.mem_range.mp l)
      rw [terms,term,zero_sub,mul_assoc,← pow_add,show n-j+n = 2*(n-j)+j by omega,
        pow_add,pow_mul]; simp
    have E := tendsto_nhds_unique V.abs (show Lim (fun n => |s n*(-1)^n|) |(0:ℝ)| by
      simpa [abs_mul,abs_pow] using h.abs)
    norm_num at E
  refine ⟨⟨fun k => ?_,fun i => ⟨_,A i⟩⟩,A⟩
  have w := abs_lt.mp (lt_of_not_ge fun p => unitFailure B p k)
  constructor <;> linarith [w.1,w.2]

theorem exercise_7_5_10_f (x : ℝ) :
    let s := fun n : ℕ => (-1:ℝ)^n*x^(2*n+2)/((2*n+1:ℝ)*(2*n+2))
    (Conv s ↔ |x| ≤ 1) ∧ (|x| ≤ 1 → SumTo s (x*arctan x-log (1+x^2)/2)) := by
  intro s
  have A (i : |x| ≤ 1) : SumTo s (x*arctan x-log (1+x^2)/2) := by
    convert proposition_3_3_3 (example_7_3_32_arctan i)
      ((exercise_7_4_4_a (x^2)).2 ⟨by nlinarith,by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) i⟩)
      x (-1/2) using 1
    · ext n; unfold s logWeight harm; rw [← pow_mul,Nat.mul_succ,pow_succ]; field_simp; ring
    ring
  refine ⟨⟨fun h => le_of_not_gt fun p => ?_,fun i => ⟨_,A i⟩⟩,A⟩
  have z := abs_pos.mp (zero_lt_one.trans p)
  have r : |(-(x^2))⁻¹| < 1 := by rw [abs_inv,abs_neg,abs_pow]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have L := (proposition_3_3_13 h).1.mul (polyNull
    ((2*Polynomial.X+1)*(2*Polynomial.X+2) : Polynomial ℝ) r)
  rw [zero_mul] at L
  exact (pow_ne_zero 2 z) (tendsto_nhds_unique (tendsto_const_nhds (x := x^2))
    (L.congr fun n => by
      simp [s,terms,term,inv_pow,neg_pow (x^2),pow_add,pow_mul]; field_simp
      rw [← mul_pow,← mul_pow]; field_simp <;> norm_num))

theorem exercise_7_5_11_hint : SumTo (fun n => trigRow 1 n 1) (sin 1) ∧
    SumTo (fun n => trigRow 0 n 1) (cos 1) := ⟨ofSum (Real.hasSum_sin _),ofSum (Real.hasSum_cos _)⟩
theorem exercise_7_5_11_a :
    SumTo (fun n : ℕ => (-1:ℝ)^n*n/(2*n+1).factorial) ((cos 1-sin 1)/2) := by
  convert proposition_3_3_3 exercise_7_5_11_hint.2 exercise_7_5_11_hint.1 (1/2) (-1/2) using 1
  · ext n; simp [trigRow,Nat.factorial_succ]; field_simp; ring
  ring
theorem exercise_7_5_11_b :
    SumTo (fun n : ℕ => (-1:ℝ)^n/(((n:ℝ)+1)*(2*n+1))) (π/2-log 2) := by
  convert proposition_3_3_3 exercise_7_5_9 exercise_3_3_10_a 2 (-1) using 1
  · ext n; unfold definition_3_3_35 signed harm; field_simp; ring
  ring

abbrev PeriodicMajorantsHint := @exercise_7_5_8_hint
abbrev CosineSeriesDerivative := @exercise_7_5_8_a
abbrev QuadraticPhaseDerivative := @exercise_7_5_8_b
abbrev TangentPowerDerivative := @exercise_7_5_8_c
abbrev GregoryEndpoint := @exercise_7_5_9
abbrev GregorySpeed := @p285_l05
abbrev CubicArgumentTaylor := @exercise_7_5_10_a
abbrev CubedSineTaylor := @exercise_7_5_10_b
abbrev ProductTrigTaylor := @exercise_7_5_10_c
abbrev SixthPowersTaylor := @exercise_7_5_10_d
abbrev TranslatedCosineQuotient := @exercise_7_5_10_e
abbrev ArctangentPrimitive := @exercise_7_5_10_f
abbrev TrigSumsHint := @exercise_7_5_11_hint
abbrev FactorialTrigValue := @exercise_7_5_11_a
abbrev GregoryLogValue := @exercise_7_5_11_b

end
end Bridger.RealAnalysisConstructive.Chapter07
