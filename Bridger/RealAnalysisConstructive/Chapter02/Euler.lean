import Bridger.RealAnalysisConstructive.Chapter02.Logarithms
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section
open Set Filter Chapter01
open scoped Topology

variable {a b x y t ε : ℝ}

def secant (a x : ℝ) := (a^x-1)/x

theorem p111_l09 (p : 0 < a) (x : ℝ) :
    HasDerivAt (fun u : ℝ => a^u) (a^x*Real.log a) x ∧
    (∀ h : ℝ, (a^(x+h)-a^x)/h = a^x*secant a h) ∧
    Tendsto (secant a) (𝓝[≠] 0) (𝓝 (Real.log a)) := by
  have d (u : ℝ) := HasDerivAt.const_rpow p (hasDerivAt_id' u)
  refine ⟨by simpa only [one_mul,mul_one,mul_comm] using d x,?_,?_⟩
  · intro h
    rw [Real.rpow_add p,secant]; ring
  · unfold secant
    simpa only [zero_add,Real.rpow_zero,mul_one,smul_eq_mul,div_eq_inv_mul]
      using (d 0).tendsto_slope_zero

theorem p111_l36 (p : 0 < a) (x : ℝ) : secant a (-x) = (a^x)⁻¹*secant a x := by
  have z := (Real.rpow_pos_of_pos p x).ne'
  unfold secant
  rw [Real.rpow_neg p.le,div_neg,← mul_div_assoc,mul_sub,inv_mul_cancel₀ z,mul_one,← neg_div,
    neg_sub]

theorem p111_l43 (p : 0 < a) (u : 0 < x) (v : 0 < y) :
    a^x-1 ≤ a^x*(a^y-1)*(x/y) := by
  have h := (proposition_2_3_19 (Real.rpow_pos_of_pos p y) (le_refl (0:ℝ))
    (div_pos u v).le le_rfl).2
  rwa [upperExp,Real.rpow_zero,sub_zero,← Real.rpow_mul p.le,mul_div_cancel₀ _ v.ne'] at h

theorem p111_l51 (p : 0 < a) (u : 0 < x) (v : 0 < y) :
    secant a (-x) ≤ secant a y := by
  rw [p111_l36 p,secant,secant,inv_mul_le_iff₀ (Real.rpow_pos_of_pos p _),div_le_iff₀ u]
  exact (p111_l43 p u v).trans_eq (by ring)

def secantBox (a x : ℝ) : Panel := (secant a (-x),secant a x)
def definition_2_4_1 (a : ℝ) : Set Panel := {I | ∃ x : ℝ, 0 < x ∧ I = secantBox a x}

theorem p112_l04 (p : 0 < a) (u : 0 < x) :
    span (secantBox a x) = secant a x*(1-(a^x)⁻¹) ∧
      span (secantBox a x) = (a^x-1)^2/(x*a^x) := by
  change secant a x - secant a (-x) = _ ∧ secant a x - secant a (-x) = _
  rw [p111_l36 p]
  have q := Real.rpow_pos_of_pos p x
  constructor
  · ring
  · unfold secant; field_simp <;> ring

theorem p112_l20 (h : 1 ≤ a) (u : 0 < x) (v : x ≤ 1) :
    span (secantBox a x) ≤ x*a^x*(a-1)^2 ∧ x*a^x*(a-1)^2 ≤ x*a*(a-1)^2 := by
  have p := zero_lt_one.trans_le h
  have r := Real.rpow_pos_of_pos p x
  have t := p111_l43 p u one_pos
  rw [Real.rpow_one,div_one,mul_comm _ x,← mul_assoc] at t
  have b : a^x ≤ a := by simpa using Real.rpow_le_rpow_of_exponent_le h v
  refine ⟨?_,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b u.le) (sq_nonneg _)⟩
  rw [(p112_l04 p u).2,div_le_iff₀ (mul_pos u r)]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr (Real.one_le_rpow h u.le)) t 2).trans_eq (by ring)

theorem p112_l34 (h : 1 < a) (u : 0 < x) (v : x ≤ 1) (s : x < ε/(a*(a-1)^2)) :
    span (secantBox a x) < ε := by
  have l := p112_l20 h.le u v
  have p := zero_lt_one.trans h
  have q := sub_pos.mpr h
  exact (l.1.trans l.2).trans_lt (by rw [mul_assoc]; exact (lt_div_iff₀ (by positivity)).mp s)

def secantStep (a ε : ℝ) := min 1 (ε/(a*(a-1)^2+1))

lemma stepSmall (h : 1 ≤ a) (p : 0 < ε) :
    0 < secantStep a ε ∧ span (secantBox a (secantStep a ε)) < ε := by
  have q := zero_lt_one.trans_le h
  have k : 0 < a*(a-1)^2+1 := by positivity
  have t : 0 < secantStep a ε := lt_min one_pos (div_pos p k)
  have b := p112_l20 h t (min_le_left _ _)
  have d : secantStep a ε*(a*(a-1)^2+1) ≤ ε := (le_div_iff₀ k).mp (min_le_right _ _)
  exact ⟨t,(b.1.trans b.2).trans_lt (by linarith)⟩

theorem p113_l22_recip (p : 0 < a) (x : ℝ) :
    secantBox a⁻¹ x = (-(secantBox a x).2,-(secantBox a x).1) := by
  simp only [secantBox,secant,Real.inv_rpow p.le,Real.rpow_neg p.le,inv_inv,div_neg,neg_neg]

theorem proposition_2_4_2 (p : 0 < a) :
    Coherent (definition_2_4_1 a) ∧ Fine (definition_2_4_1 a) := by
  constructor
  · rintro _ ⟨x,h,rfl⟩ _ ⟨y,k,rfl⟩
    exact p111_l51 p h k
  · intro ε e
    rcases le_total 1 a with h|h
    · obtain ⟨u,v⟩ := stepSmall h e
      exact ⟨_,⟨_,u,rfl⟩,v⟩
    · obtain ⟨u,v⟩ := stepSmall ((one_le_inv₀ p).mpr h) e
      rw [p113_l22_recip p] at v
      exact ⟨_,⟨_,u,rfl⟩,by simpa only [span,neg_sub_neg] using v⟩

def definition_2_4_3 (a : ℝ) (p : 0 < a) : Number :=
  complete (definition_2_4_1 a) (proposition_2_4_2 p).2 (proposition_2_4_2 p).1

def L (a : ℝ) (p : 0 < a) := val (definition_2_4_3 a p)

theorem remark_2_4_4 (p : 0 < a) (u : 0 < x) :
    secant a (-x) ≤ L a p ∧ L a p ≤ secant a x :=
  commonValue (proposition_2_4_2 p).2 (proposition_2_4_2 p).1 _ ⟨x,u,rfl⟩

theorem p112_l46 (p : 0 < a) (v : 0 < t) (x : ℝ) :
    secantBox (a^t) x = (t*(secantBox a (t*x)).1,t*(secantBox a (t*x)).2) := by
  have h (y : ℝ) : secant (a^t) y = t*secant a (t*y) := by
    unfold secant
    rw [← Real.rpow_mul p.le,mul_comm t y,mul_div_assoc',mul_comm t (a^(y*t)-1),
      mul_div_mul_right _ _ v.ne']
  simp only [secantBox,h,mul_neg]

theorem p112_l73 (p : 0 < a) (v : 0 < t) :
    definition_2_4_1 (a^t) =
      (fun I : Panel => (t*I.1,t*I.2)) '' definition_2_4_1 a := by
  ext I
  constructor
  · rintro ⟨x,u,rfl⟩
    exact ⟨_,⟨t*x,mul_pos v u,rfl⟩,(p112_l46 p v x).symm⟩
  · rintro ⟨_,⟨x,u,rfl⟩,rfl⟩
    exact ⟨x/t,div_pos u v,by rw [p112_l46 p v,mul_div_cancel₀ _ v.ne']⟩

theorem proposition_2_4_5 (p : 0 < a) (v : 0 < t) :
    L (a^t) (Real.rpow_pos_of_pos p t) = t*L a p := by
  have H : Common (definition_2_4_1 (a^t)) (t*L a p) := by
    rw [p112_l73 p v]
    rintro _ ⟨_,⟨x,u,rfl⟩,rfl⟩
    have k := remark_2_4_4 p u
    exact ⟨mul_le_mul_of_nonneg_left k.1 v.le,mul_le_mul_of_nonneg_left k.2 v.le⟩
  exact H.value (proposition_2_4_2 (Real.rpow_pos_of_pos p t)).2
    (proposition_2_4_2 (Real.rpow_pos_of_pos p t)).1

lemma Lpos (h : 1 < a) : 0 < L a (zero_lt_one.trans h) := by
  have p := zero_lt_one.trans h
  apply lt_of_lt_of_le _ (remark_2_4_4 p one_pos).1
  rw [p111_l36 p,secant,Real.rpow_one,div_one]
  exact mul_pos (inv_pos.mpr p) (sub_pos.mpr h)

theorem proposition_2_4_6 (h : 1 < a) (k : 1 < b) :
    a^(L a (zero_lt_one.trans h))⁻¹ = b^(L b (zero_lt_one.trans k))⁻¹ := by
  have p := zero_lt_one.trans h
  have q := zero_lt_one.trans k
  have t := Real.logb_pos h k
  have e {r s : ℝ} (u : 0 < r) (v : 0 < s) (w : r = s) : L r u = L s v := by
    subst s; rfl
  have d : L b q = Real.logb a b * L a p :=
    (e q (Real.rpow_pos_of_pos p _) (Real.rpow_logb p h.ne' q).symm).trans (proposition_2_4_5 p t)
  rw [d]
  calc
    _ = a^(Real.logb a b * (Real.logb a b * L a p)⁻¹) := by
      rw [mul_inv,← mul_assoc,mul_inv_cancel₀ t.ne',one_mul]
    _ = _ := by rw [Real.rpow_mul p.le,Real.rpow_logb p h.ne' q]

def definition_2_4_7 : ℝ := (2:ℝ)^(L 2 (by norm_num))⁻¹

theorem p113_l03 :
    val (exponential 2 (by norm_num) (L 2 (by norm_num))⁻¹) = definition_2_4_7 :=
  expValue (by norm_num : (0:ℝ) < 2) _

theorem corollary_2_4_8 (h : 1 < a) :
    definition_2_4_7 = a^(L a (zero_lt_one.trans h))⁻¹ :=
  proposition_2_4_6 (by norm_num) h

theorem remark_2_4_9 :
    let u := L 4 (by norm_num)
    u ∈ Icc 1 2 ∧ u⁻¹ ∈ Icc (1/2) 1 ∧ definition_2_4_7 ∈ Icc 2 4 := by
  have p : (0:ℝ) < 4 := by norm_num
  have q : (1:ℝ) < 4 := by norm_num
  have r : (4:ℝ)^(1/2:ℝ) = 2 := by
    have k := Real.rpow_pos_of_pos p (1/2)
    have w : ((4:ℝ)^(1/2:ℝ))^2 = 4 := by
      rw [← Real.rpow_mul_natCast p.le]; norm_num
    nlinarith
  have s := remark_2_4_4 p (show (0:ℝ) < 1/2 by norm_num)
  rw [p111_l36 p,secant,r] at s
  norm_num at s
  have m : 1/2 ≤ (L 4 p)⁻¹ := by rw [one_div]; exact inv_anti₀ (Lpos q) s.2
  have n := (inv_le_one₀ (Lpos q)).mpr s.1
  refine ⟨s,⟨m,n⟩,?_⟩
  rw [corollary_2_4_8 q]
  exact ⟨r.ge.trans (Real.rpow_le_rpow_of_exponent_le q.le m),
    (Real.rpow_le_rpow_of_exponent_le q.le n).trans_eq (Real.rpow_one _)⟩

lemma e_gt_one : 1 < definition_2_4_7 :=
  lt_of_lt_of_le (by norm_num : (1:ℝ) < 2) remark_2_4_9.2.2.1

theorem p112_l80 (h : 1 < a) (k : 1 < b) : Real.logb b a = 1/Real.logb a b := by
  rw [exercise_2_3_8_d (zero_lt_one.trans h) h.ne' (zero_lt_one.trans k) k.ne'
    (zero_lt_one.trans h),Real.logb_self_eq_one h]

theorem p113_l23 (h : 1 < a) : definition_2_4_7 ^ L a (zero_lt_one.trans h) = a := by
  rw [corollary_2_4_8 h,← Real.rpow_mul (zero_lt_one.trans h).le,
    inv_mul_cancel₀ (Lpos h).ne',Real.rpow_one]

theorem logBridge (p : 0 < a) : L a p = Real.log a := by
  have h : Common (definition_2_4_1 a) (Real.log a) := by
    rintro _ ⟨x,u,rfl⟩
    have q := Real.rpow_pos_of_pos p x
    have r := Real.one_sub_inv_le_log_of_pos q
    have s := Real.log_le_sub_one_of_pos q
    rw [Real.log_rpow p] at r s
    change secant a (-x) ≤ _ ∧ _ ≤ secant a x
    rw [secant,secant,Real.rpow_neg p.le,div_neg,← neg_div,neg_sub,div_le_iff₀ u,le_div_iff₀ u]
    constructor <;> linarith
  exact h.value (proposition_2_4_2 p).2 (proposition_2_4_2 p).1

theorem eulerBridge : definition_2_4_7 = Real.exp 1 := by
  rw [definition_2_4_7,logBridge,Real.rpow_inv_log (by norm_num) (by norm_num)]

theorem p113_l22 (p : 0 < a) : L a⁻¹ (inv_pos.mpr p) = -L a p := by
  have t : Common (definition_2_4_1 a⁻¹) (-L a p) := by
    rintro _ ⟨x,u,rfl⟩
    rw [p113_l22_recip p]
    have h := remark_2_4_4 p u
    exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩
  exact t.value (proposition_2_4_2 (inv_pos.mpr p)).2 (proposition_2_4_2 (inv_pos.mpr p)).1

theorem proposition_2_4_10 (p : 0 < a) : L a p = Real.logb definition_2_4_7 a := by
  have e := zero_lt_one.trans e_gt_one
  have h : definition_2_4_7 ^ L a p = a := by
    rcases lt_trichotomy a 1 with t|t|t
    · have q := p113_l23 ((one_lt_inv₀ p).mpr t)
      rw [p113_l22 p,Real.rpow_neg e.le] at q
      exact inv_injective q
    · subst a
      obtain ⟨i,j⟩ := remark_2_4_4 p one_pos
      simp [secant] at i j
      rw [le_antisymm j i,Real.rpow_zero]
    · exact p113_l23 t
  exact (Real.logb_rpow (x := L a p) e e_gt_one.ne').symm.trans
    (congrArg (Real.logb definition_2_4_7) h)

theorem corollary_2_4_11 : L definition_2_4_7 (zero_lt_one.trans e_gt_one) = 1 := by
  rw [proposition_2_4_10,Real.logb_self_eq_one e_gt_one]

theorem corollary_2_4_12 (u : 0 < x) :
    secant definition_2_4_7 (-x) ≤ 1 ∧ 1 ≤ secant definition_2_4_7 x ∧
      1+x ≤ definition_2_4_7^x := by
  have h := remark_2_4_4 (zero_lt_one.trans e_gt_one) u
  rw [corollary_2_4_11] at h
  exact ⟨h.1,h.2,by linarith [(le_div_iff₀ u).mp h.2]⟩

abbrev notation_2_4_13 := Real.logb definition_2_4_7

theorem p113_l39 (p : 0 < x) : definition_2_4_7 ^ notation_2_4_13 x = x :=
  Real.rpow_logb (zero_lt_one.trans e_gt_one) e_gt_one.ne' p

theorem definition_2_4_14 (p : 0 < x) (t : ℝ) :
    x^t = definition_2_4_7 ^ (t*notation_2_4_13 x) := by
  rw [mul_comm,Real.rpow_mul (zero_lt_one.trans e_gt_one).le,p113_l39 p]

abbrev DerivativeMotivation := @p111_l09
abbrev ReflectSecant := @p111_l36
abbrev SecantSubstitution := @p111_l43
abbrev SecantCrossOrder := @p111_l51
abbrev SecantFamily := @definition_2_4_1
abbrev SecantCompletionData := @proposition_2_4_2
abbrev ExactSecantWidth := @p112_l04
abbrev SecantWidthBound := @p112_l20
abbrev SharpSecantTolerance := @p112_l34
abbrev SecantPrecision := @stepSmall
abbrev CompletedSecants := @definition_2_4_3
abbrev NaturalLogBridge := @logBridge
abbrev NaturalLogEnclosure := @remark_2_4_4
abbrev LogScale := @proposition_2_4_5
abbrev ScaleSecantEndpoints := @p112_l46
abbrev ScaleSecantFamily := @p112_l73
abbrev BaseIndependent := @proposition_2_4_6
abbrev ReciprocalLogs := @p112_l80
abbrev EulerNumber := @definition_2_4_7
abbrev PresentedEuler := @p113_l03
abbrev EulerInterpretation := @eulerBridge
abbrev NormalizeBase := @corollary_2_4_8
abbrev EulerBounds := @remark_2_4_9
abbrev ReflectBasePanel := @p113_l22_recip
abbrev ReciprocalSecants := @p113_l22
abbrev EulerLog := @proposition_2_4_10
abbrev NormalizationInverse := @p113_l23
abbrev UnitEulerLog := @corollary_2_4_11
abbrev EulerSecants := @corollary_2_4_12
abbrev NaturalLog := @notation_2_4_13
abbrev EulerRoundTrip := @p113_l39
abbrev PowerThroughEuler := @definition_2_4_14

end
end Bridger.RealAnalysisConstructive.Chapter02
