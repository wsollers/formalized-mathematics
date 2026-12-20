import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Powers
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Filter Set Metric FormalMultilinearSeries
open scoped Topology ENNReal NNReal

def p041_l06 (c : ℕ → ℂ) (p z : ℂ) (n : ℕ) := c n * (z-p)^n
abbrev Term := p041_l06
def p041_l11 (a : ℕ → ℂ) (w : ℂ) :=
  Tendsto (fun N => ∑ n ∈ Finset.range N, a n) atTop (𝓝 w)
abbrev OrderedSum := p041_l11

variable {a b c : ℕ → ℂ} {z p w : ℂ} {R : ℝ≥0∞}

lemma termsZero (h : OrderedSum a w) : Tendsto a atTop (𝓝 0) := by
  unfold OrderedSum p041_l11 at h
  simpa [Function.comp_def,Finset.sum_range_succ] using (h.comp (tendsto_add_atTop_nat 1)).sub h

theorem p041_l12 (c : ℕ → ℂ) (p : ℂ) : OrderedSum (Term c p p) (c 0) := by
  have h := hasSum_single (f := Term c p p) 0 (fun n hn => by simp [Term,p041_l06,hn])
  unfold OrderedSum p041_l11
  simpa [Term,p041_l06] using h.tendsto_sum_nat
abbrev CentreConvergence := p041_l12

def p041_l13 (c : ℕ → ℂ) (p : ℂ) := ∃ z ≠ p, ∃ w, OrderedSum (Term c p z) w
abbrev ConvergentSeries := p041_l13

theorem p041_l53 (z : ℂ) (hz : z ≠ 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, z^n = (1-z^N)/(1-z) := by
  rw [geom_sum_eq hz,← neg_div_neg_eq]; simp
abbrev FiniteGeometric := p041_l53

theorem proposition_2_3_1_i (hz : ‖z‖ < 1) :
    OrderedSum (fun n => z^n) (1/(1-z)) := by
  have h : z ≠ 1 := fun e => by simp [e] at hz
  simpa [OrderedSum,p041_l11,p041_l53 z h] using
    ((tendsto_const_nhds (x := (1:ℂ))).sub (exercise_2_3_1_a hz)).div_const (1-z)
abbrev GeometricSum := @proposition_2_3_1_i

theorem proposition_2_3_1_ii (hz : 1 ≤ ‖z‖) : ¬∃ w, OrderedSum (fun n => z^n) w := by
  rintro ⟨w,h⟩
  have e := (termsZero h).norm
  rw [norm_zero] at e
  obtain ⟨n,hn⟩ := (e.eventually (gt_mem_nhds zero_lt_one)).exists
  exact (one_le_pow₀ hz (n := n)).not_gt (by simpa [norm_pow] using hn)
abbrev GeometricExteriorAndBoundary := @proposition_2_3_1_ii

theorem proposition_2_3_1_iii {r : ℝ} (hr : 0 < r) (h : r < 1) :
    (∀ m : ℕ, ∀ z : ℂ, ‖z‖ ≤ r →
      ‖1/(1-z) - ∑ n ∈ Finset.range (m+1), z^n‖ ≤ r^(m+1)/(1-r)) ∧
    TendstoUniformlyOn (fun m z => ∑ n ∈ Finset.range (m+1), z^n)
      (fun z => 1/(1-z)) atTop (closedBall (0:ℂ) r) := by
  have b (m : ℕ) (z : ℂ) (hz : ‖z‖ ≤ r) :
      ‖1/(1-z) - ∑ n ∈ Finset.range (m+1), z^n‖ ≤ r^(m+1)/(1-r) := by
    have ne : z ≠ 1 := fun e => by simp [e] at hz; linarith
    rw [p041_l53 z ne,← sub_div,sub_sub_cancel,norm_div,norm_pow]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hz _)
      (sub_pos.mpr h) (by linarith [norm_sub_norm_le (1:ℂ) z,norm_one (α := ℂ)])
  refine ⟨b,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε he
  have l : Tendsto (fun m : ℕ => r^(m+1)/(1-r)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h).comp
      (tendsto_add_atTop_nat 1)).div_const (1-r)
  filter_upwards [l.eventually (gt_mem_nhds he)] with m hm
  intro x hx; rw [dist_eq_norm]; exact (b m x (by simpa using hx)).trans_lt hm
abbrev ClosedDiscGeometricRemainder := @proposition_2_3_1_iii

theorem exercise_2_3_3 (z : ℂ) :
    ((∃ w, OrderedSum (fun n => z^n) w) ↔ ‖z‖ < 1) ∧
    (‖z‖ < 1 → OrderedSum (fun n => z^n) (1/(1-z))) ∧
    ∀ r : ℝ, 0 < r → r < 1 →
      (∀ m : ℕ, ‖z‖ ≤ r → ‖1/(1-z) - ∑ n ∈ Finset.range (m+1), z^n‖ ≤ r^(m+1)/(1-r)) ∧
      TendstoUniformlyOn (fun m w => ∑ n ∈ Finset.range (m+1), w^n)
        (fun w => 1/(1-w)) atTop (closedBall (0:ℂ) r) :=
  ⟨⟨fun h => lt_of_not_ge fun e => proposition_2_3_1_ii e h,
     fun h => ⟨_,proposition_2_3_1_i h⟩⟩,proposition_2_3_1_i,
    fun _ hr h => ⟨fun m => (proposition_2_3_1_iii hr h).1 m z,(proposition_2_3_1_iii hr h).2⟩⟩
abbrev ExactGeometricDomain := exercise_2_3_3

abbrev p042_l03 (a : ℕ → ℂ) := Summable fun n => ‖a n‖
abbrev Absolute := p042_l03

theorem p042_l09 (a : ℕ → ℂ) (N M : ℕ) :
    ‖∑ n ∈ Finset.Ioc N M, a n‖ ≤ ∑ n ∈ Finset.Ioc N M, ‖a n‖ := norm_sum_le _ _
abbrev TailTriangle := p042_l09

theorem p042_l29 (h : Absolute a) : OrderedSum a (∑' n, a n) :=
  h.of_norm.hasSum.tendsto_sum_nat
abbrev AbsoluteImpliesOrdered := @p042_l29

abbrev p042_l66 (c : ℕ → ℂ) : ℝ≥0∞ := (ofScalars ℂ c).radius
abbrev Radius := p042_l66

theorem p042_l31 (c : ℕ → ℂ) :
    Radius c = (limsup (fun n => ((‖c n‖₊ ^ (1 / (n:ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop)⁻¹ := by
  have e (n : ℕ) : ‖ofScalars ℂ c n‖₊ = ‖c n‖₊ := by
    apply NNReal.eq; exact ofScalars_norm ℂ c n
  simpa [e,Radius,p042_l66] using congrArg Inv.inv (ofScalars ℂ c).radius_inv_eq_limsup
abbrev ReciprocalRootLimsup := p042_l31

theorem p042_l40 : (0:ℝ≥0∞)⁻¹ = ∞ ∧ (∞:ℝ≥0∞)⁻¹ = 0 := by simp
abbrev ExtendedReciprocals := p042_l40

theorem p042_l41 (c : ℕ → ℂ) (r : ℝ≥0) :
    limsup (fun n => (((‖c n‖₊ * r^n)^(1/(n:ℝ)) : ℝ≥0) : ℝ≥0∞)) atTop =
      (r:ℝ≥0∞)*(Radius c)⁻¹ := by
  let a := fun n => ((‖c n‖₊ ^ (1/(n:ℝ)) : ℝ≥0) : ℝ≥0∞)
  rw [p042_l31,inv_inv]
  trans limsup (fun n => (r:ℝ≥0∞)*a n) atTop
  · apply limsup_congr
    filter_upwards [eventually_gt_atTop 0] with n hn
    have t : (n:ℝ) ≠ 0 := by positivity
    rw [NNReal.mul_rpow,← NNReal.rpow_natCast_mul,mul_one_div_cancel t,
      NNReal.rpow_one,ENNReal.coe_mul,mul_comm]
  · by_cases hr : r = 0
    · simp [hr]
    have u : IsUnit (r:ℝ≥0∞) := ENNReal.isUnit_iff.mpr ⟨by simpa using hr,by simp⟩
    exact ((ENNReal.mulLeftOrderIso r u).limsup_apply (u := a) (f := atTop)).symm
abbrev ScaleRootLimsup := p042_l41

lemma absoluteInside (h : ‖z-p‖ₑ < Radius c) : Absolute (Term c p z) := by
  simpa [Term,p041_l06,Absolute,p042_l03,norm_mul,norm_pow,ofScalars_norm] using
    (ofScalars ℂ c).summable_norm_mul_pow (r := ‖z-p‖₊) h

lemma radiusLower (h : OrderedSum (Term c p z) w) : ‖z-p‖ₑ ≤ Radius c := by
  apply (ofScalars ℂ c).le_radius_of_tendsto (r := ‖z-p‖₊) (l := 0)
  simpa [Term,p041_l06,norm_mul,norm_pow,ofScalars_norm] using (termsZero h).norm

theorem p042_l51 (h : Radius c < ‖z-p‖ₑ) : ∃ᶠ n in atTop, 1 < ‖Term c p z n‖ := by
  by_contra! b
  apply h.not_ge
  apply (ofScalars ℂ c).le_radius_of_eventually_le (r := ‖z-p‖₊) 1
  simpa [Term,p041_l06,norm_mul,norm_pow,ofScalars_norm] using b
abbrev FrequentLargeTerms := @p042_l51

theorem proposition_2_3_2 (c : ℕ → ℂ) (p z : ℂ) :
    (‖z-p‖ₑ < Radius c → Absolute (Term c p z)) ∧
    (Radius c < ‖z-p‖ₑ → ¬∃ w, OrderedSum (Term c p z) w) :=
  ⟨absoluteInside,fun h ⟨_,e⟩ => h.not_ge (radiusLower e)⟩
abbrev CauchyHadamard := proposition_2_3_2

def p042_l67 (p : ℂ) (R : ℝ≥0∞) := {z | ‖z-p‖ₑ < R}
abbrev Disk := p042_l67

lemma disk_eq (p : ℂ) (R : ℝ≥0∞) : Disk p R = eball p R := by
  ext; simp [Disk,p042_l67,mem_eball,edist_eq_enorm_sub]

lemma allInside (h : ∀ z ∈ Disk p R, ∃ w, OrderedSum (Term c p z) w) :
    R ≤ Radius c := by
  by_contra! e
  obtain ⟨s,hs,hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp e
  have a : ‖p+(s:ℂ)-p‖ₑ = (s:ℝ≥0∞) := by rw [add_sub_cancel_left, ← ofReal_norm]; simp
  obtain ⟨w,k⟩ := h (p+(s:ℂ)) (show ‖p+(s:ℂ)-p‖ₑ < R by rwa [a])
  exact hs.not_ge (a.symm.trans_le (radiusLower k))

theorem proposition_2_3_3 (p : ℂ) (c : ℕ → ℂ) (R : ℝ≥0∞) :
    (∀ z ∈ Disk p R, ∃ w, OrderedSum (Term c p z) w) ↔
      ∀ r : ℝ≥0, 0 < r → (r:ℝ≥0∞) < R → ∃ M : ℝ, 0 < M ∧ ∀ n, ‖c n‖ ≤ M / (r:ℝ)^n := by
  constructor
  · intro h r hr hs
    simpa [ofScalars_norm] using (ofScalars ℂ c).norm_le_div_pow_of_pos_of_lt_radius hr
      (hs.trans_le (allInside h))
  · intro h z hz
    obtain ⟨r,a,b⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hz
    have hr := ENNReal.coe_pos.mp (bot_le.trans_lt a)
    obtain ⟨M,hM,k⟩ := h r hr b
    have l : ↑r ≤ Radius c := (ofScalars ℂ c).le_radius_of_bound M (fun n => by
      rw [ofScalars_norm]; exact (le_div_iff₀ (pow_pos (show 0 < (r:ℝ) from hr) n)).mp (k n))
    exact ⟨_,p042_l29 (absoluteInside (a.trans_le l))⟩
abbrev CoefficientBoundCriterion := proposition_2_3_3

theorem p043_l22 {r s M : ℝ} (hr : 0 < r) (hs : 0 < s) (lt : s < r)
    (h : ∀ n, ‖c n‖*r^n ≤ M) :
    s/r < 1 ∧ ∀ n : ℕ, ‖c n‖*s^n ≤ M*(s/r)^n := by
  refine ⟨(div_lt_one hr).mpr lt,fun n => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (h n) (show 0 ≤ (s/r)^n by positivity))
  rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ hr.ne']
abbrev SmallerRadiusMajorization := @p043_l22

theorem p043_l24 {r s M : ℝ} (hr : 0 < r) (hs : 0 < s) (lt : s < r) (m : 0 < M)
    (h : ∀ n, ‖c n‖*r^n ≤ M) :
    (∀ n : ℕ, 0 < n → (‖c n‖*s^n)^(1/(n:ℝ)) =
      s/r * (‖c n‖*r^n)^(1/(n:ℝ)) ∧
      (‖c n‖*s^n)^(1/(n:ℝ)) ≤ s/r * M^(1/(n:ℝ))) ∧
    Tendsto (fun n : ℕ => s/r * M^(1/(n:ℝ))) atTop (𝓝 (s/r)) ∧ s/r < 1 := by
  refine ⟨fun n hn => ?_,?_,(div_lt_one hr).mpr lt⟩
  · have e : ‖c n‖*s^n = (s/r)^n * (‖c n‖*r^n) := by
      rw [mul_comm ((s/r)^n),mul_assoc,← mul_pow,mul_div_cancel₀ _ hr.ne']
    rw [e,Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity),mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0),
      Real.rpow_one]
    exact ⟨rfl,mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (h n)
      (by positivity)) (by positivity)⟩
  · simpa using ((tendsto_const_nhds (x := M)).rpow
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) (Or.inl m.ne')).const_mul (s/r)
abbrev SmallerRadiusRootTest := @p043_l24

theorem exercise_2_3_4 (h : OrderedSum a w) : ‖w‖ₑ ≤ ∑' n, ‖a n‖ₑ := by
  apply le_of_tendsto h.enorm
  exact Eventually.of_forall fun n => (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum _)
abbrev OrderedTriangleExtended := @exercise_2_3_4

def Expands (f : ℂ → ℂ) (c : ℕ → ℂ) (p : ℂ) (R : ℝ≥0∞) :=
  ∀ z ∈ Disk p R, OrderedSum (Term c p z) (f z)

lemma formal {f : ℂ → ℂ} (h : Expands f c p R) (r : 0 < R) :
    HasFPowerSeriesOnBall f (ofScalars ℂ c) p R := by
  have e := allInside (fun z hz => ⟨_,h z hz⟩)
  refine ⟨e,r,?_⟩
  intro y hy
  have k : p+y ∈ Disk p R := by simpa [disk_eq,mem_eball,edist_eq_enorm_sub] using hy
  have b := (hasSum_iff_tendsto_nat_of_summable_norm
    (absoluteInside (lt_of_lt_of_le (show ‖p+y-p‖ₑ < R from k) e))).mpr (h _ k)
  unfold Term p041_l06 at b
  simpa [ofScalars_apply_eq,smul_eq_mul,mul_comm] using b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
