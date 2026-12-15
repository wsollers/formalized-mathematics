import Bridger.RealAnalysisConstructive.Chapter07.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

namespace Bridger.RealAnalysisConstructive.Chapter07
noncomputable section
open Filter Set Topology Real Chapter03 Chapter04 Chapter06 Polynomial

def gaussian (P : Polynomial ℝ) (u : ℝ) := P.eval u * exp (-u^2)
def flatPiece (P : Polynomial ℝ) (x : ℝ) := if x = 0 then 0 else gaussian P x⁻¹
def nextP (P : Polynomial ℝ) := X^2*(2*X*P-P.derivative)
def flat := flatPiece 1

theorem p274_l08 (P : Polynomial ℝ) : Tendsto (gaussian P) (cocompact ℝ) (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q h k => unfold gaussian; simpa [gaussian,add_mul] using h.add k
  | monomial n c =>
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [gaussian,mul_assoc,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (exp_pos _)] using
      (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact one_pos n).const_mul |c|

lemma flatZero (P : Polynomial ℝ) : Tendsto (flatPiece P) (𝓝[≠] 0) (𝓝 0) := by
  have t : Tendsto (Inv.inv : ℝ → ℝ) (𝓝[≠] 0) (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_nhdsNE_zero
  apply ((p274_l08 P).comp t).congr'
  filter_upwards [self_mem_nhdsWithin] with x h
  exact (if_neg (show x ≠ 0 from h)).symm

theorem p276_l72 (P : Polynomial ℝ) (x : ℝ) : HasDerivAt (flatPiece P) (flatPiece (nextP P) x) x := by
  by_cases z : x = 0
  · subst x
    rw [p202_l04]
    simp only [flatPiece,if_true,add_zero,zero_add,sub_zero]
    apply (flatZero (X*P)).congr'
    filter_upwards [self_mem_nhdsWithin] with y i
    simp [flatPiece,gaussian,show y ≠ 0 from i,div_eq_mul_inv]; ring
  have inv := (hasDerivAt_id' x).inv z
  have d := ((P.hasDerivAt _).comp x inv).mul ((inv.pow 2).neg.exp)
  have e : flatPiece P =ᶠ[𝓝 x] fun y => gaussian P y⁻¹ :=
    (eventually_ne_nhds z).mono fun y i => if_neg i
  apply HasDerivAt.congr_of_eventuallyEq _ e
  apply d.congr_deriv
  simp [flatPiece,z,nextP,gaussian,Function.comp_def]; field_simp; ring

theorem exercise_7_4_2_a_counterexample :
    ¬∃ P : Polynomial ℝ, ∀ x : ℝ, x ≠ 0 → deriv flat x = P.eval (1/x^2)/exp (1/x^2) := by
  rintro ⟨P,h⟩
  have A := h 1 one_ne_zero
  have B := h (-1) (by norm_num)
  rw [flat,(p276_l72 _ _).deriv] at A B
  norm_num [flatPiece,gaussian,nextP] at A B
  linarith [exp_pos (-1)]

theorem exercise_7_4_2_a_corrected (n : ℕ) :
    iteratedDeriv n flat = flatPiece (nextP^[n] 1) := by
  induction n with
  | zero => simp [flat]
  | succ n ih => rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']; exact funext fun x => (p276_l72 _ x).deriv

theorem exercise_7_4_2_b (n : ℕ) : UC (iteratedDeriv n flat) univ ∧
    Tendsto (iteratedDeriv n flat) (𝓝[≠] 0) (𝓝 0) := by
  rw [exercise_7_4_2_a_corrected]
  refine ⟨?_,flatZero _⟩
  let P := nextP^[n] 1
  obtain ⟨K,k,w⟩ := mem_cocompact.mp
    ((p274_l08 (nextP P)).abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1)))
  obtain ⟨M,l⟩ := k.exists_bound_of_continuousOn
    (show ContinuousOn (gaussian (nextP P)) K by unfold gaussian; fun_prop)
  have b (t : ℝ) : |flatPiece (nextP P) t| ≤ |M|+1 := by
    unfold flatPiece; split
    · rw [abs_zero]; positivity
    by_cases i : t⁻¹ ∈ K
    · exact (l _ i).trans ((le_abs_self M).trans (by linarith))
    exact (w i).le.trans (by linarith [abs_nonneg M])
  intro e q
  refine ⟨e/(|M|+1),by positivity,fun x _ y _ h => ?_⟩
  have A := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := flatPiece P)
    (f' := flatPiece (nextP P)) (fun t _ => (p276_l72 P t).hasDerivWithinAt)
    (fun t _ => by simpa using b t) convex_univ (mem_univ y) (mem_univ x)
  rw [lt_div_iff₀ (by positivity),mul_comm] at h
  simpa [Real.norm_eq_abs] using A.trans (by simpa using h.le)

theorem exercise_7_4_2_c (n : ℕ) :
    Differentiable ℝ (iteratedDeriv n flat) ∧ iteratedDeriv n flat 0 = 0 := by
  rw [exercise_7_4_2_a_corrected]; exact ⟨fun x => (p276_l72 _ x).differentiableAt,by simp [flatPiece]⟩

theorem example_7_4_10 : (∀ n x, Tpol flat n 0 x = 0) ∧ ∀ x, x ≠ 0 → 0 < flat x := by
  constructor
  · intro n x; simp [p273_l08_corrected,jet,fun k => (exercise_7_4_2_c k).2]
  intro x h; simp [flat,flatPiece,h,gaussian,exp_pos]

theorem p263_l03 {R : ℝ} (p : 0 < R) : ¬∃ s, Rep s flat (Ioo (-R) R) := by
  rintro ⟨s,h⟩
  have E := corollary_7_3_29 p h (fun n _ => (exercise_7_4_2_c n).2)
    (show R/2 ∈ Ioo (-R) R by constructor <;> linarith)
  exact (example_7_4_10.2 _ (half_pos p).ne').ne' (by simpa [flat,flatPiece] using E)

def fastTerm (k n : ℕ) (x : ℝ) :=
  (n:ℝ)^(2*k)*exp (-(n:ℝ))*cos ((n:ℝ)^2*x+k*(π/2))
def fast (k : ℕ) (x : ℝ) := ∑' n, fastTerm k n x

theorem exercise_7_4_3_a_hint (k : ℕ) :
    Summable (fun n : ℕ => (n:ℝ)^(2*k)*exp (-(n:ℝ))) ∧
    ∀ n x, |fastTerm k n x| ≤ (n:ℝ)^(2*k)*exp (-(n:ℝ)) := by
  have p : ‖exp (-1)‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_lt_one_iff]; norm_num
  refine ⟨by simpa [← exp_nat_mul] using summable_pow_mul_geometric_of_norm_lt_one (2*k) p,fun n x => ?_⟩
  rw [fastTerm,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(2*k)*exp (-(n:ℝ)))]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

lemma fastU (k : ℕ) : U (sums (fastTerm k)) (fast k) univ ∧ US (mags (fastTerm k)) univ := by
  obtain ⟨a,b⟩ := exercise_7_4_3_a_hint k
  exact ⟨major a (fun n x _ => b n x),⟨_,major a (fun n x _ => by simpa [mags] using b n x)⟩⟩

theorem exercise_7_4_3_a : (∀ n x, fastTerm 0 n x = cos ((n:ℝ)^2*x)/exp n) ∧
    U (sums (fastTerm 0)) (fast 0) univ ∧ US (mags (fastTerm 0)) univ :=
  ⟨fun n x => by simp [fastTerm,exp_neg,div_eq_mul_inv,mul_comm],fastU 0⟩

lemma fastD (k : ℕ) (x : ℝ) : HasDerivAt (fast k) (fast (k+1) x) x := by
  apply hasDerivAt_of_tendstoUniformly (tendstoUniformlyOn_univ.mp (uniform_iff.mp (fastU (k+1)).1))
    _ (fun y => point (fastU k).1 y trivial)
  apply Eventually.of_forall; intro n y
  rw [show sums (fastTerm k) n = ∑ j ∈ Finset.range n, fastTerm k j by funext t; simp [sums,pref,Finset.sum_apply]]
  change HasDerivAt _ (∑ j ∈ Finset.range n, fastTerm (k+1) j y) y
  apply HasDerivAt.sum; intro j _
  apply ((((((hasDerivAt_id' y).const_mul ((j:ℝ)^2)).add_const (k*(π/2))).cos).const_mul
    ((j:ℝ)^(2*k)*exp (-(j:ℝ))))).congr_deriv
  rw [fastTerm,Nat.cast_succ,add_mul,one_mul,← add_assoc,cos_add_pi_div_two,Nat.mul_succ,pow_add]; ring

theorem exercise_7_4_3_b (k : ℕ) : iteratedDeriv k (fast 0) = fast k ∧
    U (sums (fastTerm k)) (fast k) univ ∧ US (mags (fastTerm k)) univ := by
  refine ⟨?_,fastU k⟩
  induction k with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ,ih]; exact funext fun x => (fastD n x).deriv

theorem exercise_7_4_3_c {x : ℝ} (p : x ≠ 0) : ¬Conv (terms (jet (fast 0) 0) x) := by
  intro h
  have t := (proposition_3_3_13 h).1.abs
  obtain ⟨k,l,r,j⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (exp 1/|x|))).and
      ((tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id).eventually
        (t.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1)))))).exists
  let m := 2*k
  let a := fun n : ℕ => (n:ℝ)^(2*m)*exp (-(n:ℝ))
  have A := (exercise_7_4_3_a_hint m).1
  have B : |fast m 0| = ∑' n, a n := by
    have E (n : ℕ) : fastTerm m n 0 = (-1)^k*a n := by
      unfold fastTerm a; rw [mul_zero,zero_add,show (m:ℝ)*(π/2) = k*π by unfold m; push_cast; ring,
        Real.cos_nat_mul_pi]; ring
    simp_rw [fast,E,tsum_mul_left,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact abs_of_nonneg (tsum_nonneg fun n => by unfold a; positivity)
  have V : a m ≤ |fast m 0| := B.symm ▸ A.le_tsum m (fun _ _ => by positivity)
  have C : (m.factorial:ℝ) ≤ (m:ℝ)^m := by exact_mod_cast Nat.factorial_le_pow m
  have q := abs_pos.mpr p
  have Y : exp 1 ≤ (m:ℝ)*|x| := by
    unfold m; push_cast; nlinarith [(div_lt_iff₀ q).mp r]
  have D : (m:ℝ)^m ≤ a m*|x|^m := by
    unfold a; rw [exp_neg,← show (m:ℝ)*1 = m by ring,exp_nat_mul,mul_one,← div_eq_mul_inv,
      div_mul_eq_mul_div,le_div_iff₀ (by positivity),two_mul,pow_add,mul_assoc,← mul_pow]
    simpa only [mul_pow] using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le Y m) (pow_nonneg (Nat.cast_nonneg m) m)
  change |terms (jet (fast 0) 0) x m| < 1 at j
  rw [terms,term,jet,(exercise_7_4_3_b m).1,abs_mul,abs_div,abs_pow,
    abs_of_pos (by positivity : 0 < (m.factorial:ℝ)),div_mul_eq_mul_div,div_lt_one (by positivity)] at j
  exact j.not_ge (C.trans (D.trans (mul_le_mul_of_nonneg_right V (by positivity))))

abbrev GaussianDominance := @p274_l08
abbrev GaussianJetStep := @p276_l72
abbrev EvenVariableObstruction := @exercise_7_4_2_a_counterexample
abbrev ReciprocalGaussianJets := @exercise_7_4_2_a_corrected
abbrev GaussianUniformJets := @exercise_7_4_2_b
abbrev InfiniteFlatness := @exercise_7_4_2_c
abbrev FlatTaylorSeries := @example_7_4_10
abbrev FlatNotAnalytic := @p263_l03
abbrev SmoothSeriesHint := @exercise_7_4_3_a_hint
abbrev FastCosines := @exercise_7_4_3_a
abbrev FastDerivativeSeries := @exercise_7_4_3_b
abbrev FastTaylorDivergence := @exercise_7_4_3_c

end
end Bridger.RealAnalysisConstructive.Chapter07
