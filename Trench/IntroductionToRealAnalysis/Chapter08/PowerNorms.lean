import Trench.IntroductionToRealAnalysis.Chapter08.Distances
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FinCases

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Filter Set Topology
open scoped ENNReal
variable {I : Type*} {p q : ℝ}

abbrev p530_l33 := @PiLp.norm_eq_of_L2
abbrev EuclideanLength := @p530_l33
abbrev p531_l03 := @PiLp.dist_eq_of_L2
abbrev EuclideanDistance := @p531_l03

abbrev Vec (I : Type*) (r : ℝ≥0∞) := PiLp r (fun _ : I => ℝ)
abbrev Seq (I : Type*) (r : ℝ≥0∞) := lp (fun _ : I => ℝ) r

theorem definition_8_1_6 [Fintype I] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 0 < r.toReal)
    (x y : Vec I r) :
    NormLaws (fun z : Vec I r => ‖z‖) ∧
    ‖x‖ = (∑ i, |x i| ^ r.toReal) ^ (1 / r.toReal) ∧
    dist x y = (∑ i, |x i-y i| ^ r.toReal) ^ (1 / r.toReal) := by
  exact ⟨normLaws,by simpa [Real.norm_eq_abs] using PiLp.norm_eq_sum hr x,
    by simpa [Real.dist_eq] using PiLp.dist_eq_sum hr x y⟩
abbrev FinitePowerNormFormula := @definition_8_1_6

theorem p531_l36 [Fintype I] (x y : I → ℝ) :
    ∑ i, |x i + y i| ≤ ∑ i, |x i| + ∑ i, |y i| := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => abs_add_le _ _
abbrev SumNormTriangle := @p531_l36

theorem p531_l42 (hp : 1 < p) :
    p.HolderConjugate (p/(p-1)) ∧ 1/p + 1/(p/(p-1)) = 1 := by
  have h := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  exact ⟨h,by simpa [one_div] using (Real.holderConjugate_iff.mp h).2⟩
abbrev ConjugatePowerPair := @p531_l42

abbrev lemma_8_1_7 := @Real.inner_le_Lp_mul_Lq_of_nonneg
abbrev FiniteHolder := @lemma_8_1_7
abbrev p532_l14 := @Real.young_inequality_of_nonneg
abbrev YoungBound := @p532_l14

theorem p532_l03 (a b : ℝ) (hb : 0 < b) (hq : 1 < q) :
    HasDerivAt (fun t : ℝ => a^p/p + t^q/q - a*t) (b^(q-1) - a) b ∧
    HasDerivAt (fun t : ℝ => t^(q-1) - a) ((q-1)*b^(q-2)) b ∧ 0 < (q-1)*b^(q-2) := by
  have u : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have k := (((Real.hasDerivAt_rpow_const (p := q) (x := b) (Or.inl hb.ne')).div_const q).const_add
    (a^p/p)).sub ((hasDerivAt_id' b).const_mul a)
  refine ⟨by simpa [mul_div_cancel_left₀ _ u, Pi.sub_def] using k,?_,mul_pos (sub_pos.mpr hq) (by positivity)⟩
  simpa [show q-1-1 = q-2 by ring] using
    (Real.hasDerivAt_rpow_const (p := q-1) (x := b) (Or.inl hb.ne')).sub_const a
abbrev YoungGapDerivatives := @p532_l03

theorem p532_l04 {a : ℝ} (ha : 0 < a) (hp : 1 < p) :
    let q := p / (p-1)
    let f := fun b : ℝ => a^p/p + b^q/q - a*b
    IsLeast (f '' Ici 0) 0 ∧ f (a^(p-1)) = 0 := by
  have h := (p531_l42 hp).1
  have e : a^p/p + (a^(p-1))^(p/(p-1))/(p/(p-1)) - a*a^(p-1) = 0 := by
    have h₁ : 0 < p-1 := sub_pos.mpr hp
    have h₂ : 0 < p := zero_lt_one.trans hp
    rw [← Real.rpow_mul ha.le,show (p-1)*(p/(p-1)) = p by field_simp]
    have m : a*a^(p-1) = a^p := by
      rw [mul_comm,← Real.rpow_add_one ha.ne', sub_add_cancel]
    rw [m]; field_simp; ring
  refine ⟨⟨⟨a^(p-1),show 0 ≤ a^(p-1) by positivity,e⟩,?_⟩,e⟩
  rintro _ ⟨b,hb,rfl⟩
  exact sub_nonneg.mpr (Real.young_inequality_of_nonneg ha.le hb h)
abbrev YoungMinimum := @p532_l04

abbrev lemma_8_1_8 := @Real.Lp_add_le_of_nonneg
abbrev FiniteMinkowski := @lemma_8_1_8

theorem p533_l04 [Fintype I] (x y : I → ℝ) (hp : 1 ≤ p) :
    (∑ i, |x i + y i| ^ p) ^ (1/p) ≤
      (∑ i, |x i| ^ p) ^ (1/p) + (∑ i, |y i| ^ p) ^ (1/p) := by
  have h : 0 < p := zero_lt_one.trans_le hp
  refine le_trans ?_ (lemma_8_1_8 Finset.univ hp (fun i _ => abs_nonneg (x i))
    (fun i _ => abs_nonneg (y i)))
  exact Real.rpow_le_rpow (by positivity) (Finset.sum_le_sum fun i _ =>
    Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) h.le) (by positivity)
abbrev SignedMinkowskiFromPositive := @p533_l04

theorem p533_l05 [Fintype I] [Nonempty I] (x y : Vec I ∞) :
    IsGreatest (range fun i => |x i|) ‖x‖ ∧
    IsGreatest (range fun i => |x i-y i|) (dist x y) := by
  have m (v : Vec I ∞) : IsGreatest (range fun i => |v i|) ‖v‖ := by
    rw [PiLp.norm_eq_ciSup]
    simp only [Real.norm_eq_abs]
    exact ⟨exists_eq_ciSup_of_finite, (isLUB_ciSup (finite_range _).bddAbove).1⟩
  rw [dist_eq_norm]
  exact ⟨m x,m (x-y)⟩
abbrev MaxNormAndDistance := @p533_l05

theorem exercise_8_1_15 [Fintype I] :
    NormLaws (fun x : Vec I ∞ => ‖x‖) := normLaws
abbrev MaximumIsNorm := @exercise_8_1_15

theorem p533_l82 (u v : ℕ → ℝ) (r : ℝ) (i : ℕ) :
    (u+v) i = u i + v i ∧ (r • u) i = r*u i := ⟨rfl,rfl⟩
abbrev PointwiseSequenceArithmetic := p533_l82

theorem example_8_1_3 {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 0 < r.toReal) (x y : Seq I r) :
    (∀ z : I → ℝ, Memℓp z r ↔ Summable fun i => |z i|^r.toReal) ∧
    NormLaws (fun z : Seq I r => ‖z‖) ∧
    ‖x‖ = (∑' i, |x i| ^ r.toReal) ^ (1/r.toReal) ∧
    dist x y = (∑' i, |x i-y i| ^ r.toReal) ^ (1/r.toReal) := by
  refine ⟨fun z => by simp [memℓp_gen_iff hr,Real.norm_eq_abs],normLaws,?_,?_⟩
  · simpa [Real.norm_eq_abs] using lp.norm_eq_tsum_rpow hr x
  rw [dist_eq_norm,lp.norm_eq_tsum_rpow hr]
  simp [Real.norm_eq_abs]
abbrev SummablePowerSpace := @example_8_1_3

theorem example_8_1_4 (x y : Seq I ∞) :
    (∀ z : I → ℝ, Memℓp z ∞ ↔ BddAbove (range fun i => |z i|)) ∧
    ‖x‖ = ⨆ i, |x i| ∧ dist x y = ⨆ i, |x i-y i| := by
  refine ⟨fun z => by simp [memℓp_infty_iff,Real.norm_eq_abs],?_,?_⟩
  · simp [lp.norm_eq_ciSup,Real.norm_eq_abs]
  rw [dist_eq_norm,lp.norm_eq_ciSup]
  simp [Real.norm_eq_abs]
abbrev BoundedSequenceFormulas := @example_8_1_4

theorem exercise_8_1_26_a : NormLaws (fun x : Seq ℕ ∞ => ‖x‖) := normLaws
abbrev SupremumIsNorm := exercise_8_1_26_a

theorem exercise_8_1_26_b : CompleteSpace (Seq ℕ ∞) := inferInstance
abbrev BoundedSequencesComplete := exercise_8_1_26_b

theorem exercise_8_1_29_a [Fintype I] (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    CompleteSpace (Vec I r) := inferInstance
abbrev FinitePowerSpacesComplete := @exercise_8_1_29_a

theorem exercise_8_1_29_b (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    CompleteSpace (Seq ℕ r) := inferInstance
abbrev PowerSequencesComplete := @exercise_8_1_29_b

theorem exercise_8_1_30 (h : p.HolderConjugate q) {x y : ℕ → ℝ}
    (hx : Summable fun i => |x i| ^ p) (hy : Summable fun i => |y i| ^ q) :
    Summable fun i => |x i*y i| := by
  simp_rw [abs_mul]
  exact Real.summable_mul_of_Lp_Lq_of_nonneg h (fun _ => abs_nonneg _)
    (fun _ => abs_nonneg _) hx hy
abbrev ProductAbsolutelySummable := @exercise_8_1_30

theorem p546_l43 (x : Seq ℕ 1) (y : Seq ℕ ∞) :
    Summable (fun i => |x i*y i|) ∧ Summable (fun i => |y i*x i|) := by
  have h : Summable (fun i => |x i|) := by
    simpa [Real.norm_eq_abs] using (lp.memℓp x).summable (by simp)
  have k : Summable (fun i => |x i*y i|) := by
    apply Summable.of_nonneg_of_le (fun i => abs_nonneg _) _ (h.mul_right ‖y‖)
    intro i
    rw [abs_mul,← Real.norm_eq_abs (y i)]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) y i) (abs_nonneg _)
  exact ⟨k,by simpa only [mul_comm] using k⟩
abbrev EndpointConjugateProduct := p546_l43

theorem exercise_8_1_19 (hp : 0 < p) (h : p < 1) :
    ∃ u v : Fin 2 → ℝ, (∀ i, 0 ≤ u i ∧ 0 ≤ v i) ∧
      (∑ i, u i ^ p) ^ (1/p) + (∑ i, v i ^ p) ^ (1/p) <
      (∑ i, (u i + v i) ^ p) ^ (1/p) := by
  refine ⟨![1,0],![0,1],by intro i; fin_cases i <;> norm_num,?_⟩
  have e := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    ((one_lt_div hp).2 h)
  norm_num [Fin.sum_univ_two,Real.zero_rpow hp.ne'] at e ⊢
  exact e
abbrev DisjointCoordinatesBreakMinkowski := @exercise_8_1_19

def mass [Fintype I] (p : ℝ) (x : I → ℝ) := ∑ i, |x i|^p

theorem exercise_8_1_20_i (hp : 0 < p) (h : p < 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u+v)^p ≤ u^p + v^p := Real.rpow_add_le_add_rpow hu hv hp.le h.le
abbrev FractionalPowerSubadditive := @exercise_8_1_20_i

theorem exercise_8_1_20_ii [Fintype I] (hp : 0 < p) (h : p < 1) (x y : I → ℝ) :
    mass p (x+y) ≤ mass p x + mass p y := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le (x i) (y i)) hp.le).trans
      (exercise_8_1_20_i hp h (abs_nonneg _) (abs_nonneg _))
abbrev FractionalMassTriangle := @exercise_8_1_20_ii

theorem exercise_8_1_20_iii [Fintype I] [Nonempty I] (h : p < 1) :
    ¬ NormLaws (mass (I := I) p) := by
  intro H
  have w := H.2.2.1 2 (fun _ => 1)
  simp [mass,abs_of_pos,show (0:ℝ)<2 by norm_num] at w
  have l := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) h
  rw [Real.rpow_one] at l
  have n : 0 < (Fintype.card I : ℝ) := by positivity
  nlinarith
abbrev FractionalMassNotHomogeneous := @exercise_8_1_20_iii
abbrev p533_l74_counterexample := @exercise_8_1_20_iii
abbrev UnrootedPowerObstruction := @p533_l74_counterexample

end Trench.IntroductionToRealAnalysis.Chapter08
