import Bridger.RealAnalysisConstructive.Chapter02.Fundamental

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section
open Set Chapter01

variable {A B c d x y : ℝ} {r s : ℚ}

def sigmaExp (A x : ℝ) : Set Panel :=
  {I | ∃ q : Q, brackets q x ∧ I = (qPower A q.fst,qPower A q.snd)}

def exponentialBox (A : ℝ) (q : Q) : Panel :=
  (min (qPower A q.fst) (qPower A q.snd),max (qPower A q.fst) (qPower A q.snd))

def familyExp (A x : ℝ) : Set Panel :=
  {I | ∃ q : Q, brackets q x ∧ I = exponentialBox A q}

theorem p104_l41 (a : 1 ≤ A) (q : Q) :
    exponentialBox A q = (qPower A q.fst,qPower A q.snd) := by
  have h := proposition_2_3_9 a q.fst_le_snd
  exact Prod.ext (min_eq_left h) (max_eq_right h)

theorem p104_l42 (p : 0 < A) (a : A ≤ 1) (q : Q) :
    exponentialBox A q = (qPower A q.snd,qPower A q.fst) := by
  have h : qPower A q.snd ≤ qPower A q.fst := by
    rw [qPower_eq p,qPower_eq p]
    exact Real.rpow_le_rpow_of_exponent_ge p a (by exact_mod_cast q.fst_le_snd)
  exact Prod.ext (min_eq_right h) (max_eq_left h)

theorem p105_l21 (p : 0 < A) (q : Q) :
    span (exponentialBox A q) = |A^(q.snd:ℝ)-A^(q.fst:ℝ)| := by
  simp only [span,exponentialBox,qPower_eq p]
  rcases le_total (A^(q.snd:ℝ)) (A^(q.fst:ℝ)) with h|h
  · rw [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]

theorem p104_l29 {I J : Q} (i : brackets I x) (j : brackets J x) :
    ∃ q : Q, brackets q x ∧ I.fst ≤ q.fst ∧ q.snd ≤ I.snd ∧ J.fst ≤ q.fst ∧ q.snd ≤ J.snd := by
  have l : ((max I.fst J.fst : ℚ):ℝ) ≤ x := by rw [(castExtrema _ _).1]; exact max_le i.1 j.1
  have r : x ≤ ((min I.snd J.snd : ℚ):ℝ) := by rw [(castExtrema _ _).2]; exact le_min i.2 j.2
  let q := box (max I.fst J.fst) (min I.snd J.snd) (by exact_mod_cast l.trans r)
  exact ⟨q,⟨l,r⟩,le_max_left _ _,min_le_left _ _,le_max_right _ _,min_le_right _ _⟩

theorem p104_l23_counterexample {q : Q} (h : brackets q x) (t : (q.snd:ℝ)-q.fst < 1) :
    x-1 < q.fst ∧ (q.snd:ℝ) < x+1 := by
  constructor <;> linarith [h.1,h.2]

theorem p104_l23_corrected (a : 1 ≤ A) {q : Q} (h : brackets q x) (t : (q.snd:ℝ)-q.fst < 1) :
    A^(q.snd:ℝ) ≤ A^(x+1) :=
  Real.rpow_le_rpow_of_exponent_le a (p104_l23_counterexample h t).2.le

def expBudget (A c d : ℝ) := max (A^d) (A^(c-1))*|A-1|

theorem p104_l21 (p : 0 < A) {e : ℝ} (t : 0 < e) {q : Q}
    (l : c ≤ q.fst) (r : (q.snd:ℝ) ≤ d)
    (w : (q.snd:ℝ)-q.fst < e/(expBudget A c d+1)) :
    span (exponentialBox A q) < e := by
  have h : 0 ≤ expBudget A c d := by unfold expBudget; positivity
  have k := (lt_div_iff₀ (by positivity : 0 < expBudget A c d+1)).mp w
  have n : 0 ≤ (q.snd:ℝ)-q.fst := sub_nonneg.mpr (by exact_mod_cast q.fst_le_snd)
  rw [p105_l21 p]
  apply (p105_l17 p l q.fst_le_snd r).trans_lt
  unfold expBudget at k; linarith

theorem p104_l22_counterexample (d : ℝ) : upperExp 1 d = 0 := by simp [upperExp]
theorem p104_l22_corrected (a : 1 < A) {e : ℝ} {q : Q} (r : (q.snd:ℝ) ≤ d)
    (w : (q.snd:ℝ)-q.fst < e/upperExp A d) : span (exponentialBox A q) < e := by
  have h : 0 < upperExp A d := mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans a) _) (sub_pos.mpr a)
  rw [p104_l41 a.le]; simp only [span,qPower_eq (zero_lt_one.trans a)]
  exact (p104_l03 a.le (le_refl (q.fst:ℝ)) q.fst_le_snd r).2.trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ h).mp w)

theorem expSample (p : 0 < A) (X : Number) (I : Q) (i : I ∈ X.boxes) {e : ℝ} (t : 0 < e) :
    ∃ J ∈ X.boxes, ∃ q : Q, brackets q (val X) ∧ I.fst ≤ q.fst ∧ q.snd ≤ I.snd ∧
      J.fst ≤ q.fst ∧ q.snd ≤ J.snd ∧ span (exponentialBox A q) < e := by
  have k : 0 ≤ expBudget A I.fst I.snd := by unfold expBudget; positivity
  obtain ⟨J,j,w⟩ := small X (show 0 < e/(expBudget A I.fst I.snd+1) by positivity)
  obtain ⟨q,h,l,r,u,v⟩ := p104_l29 (inside i) (inside j)
  refine ⟨J,j,q,h,l,r,u,v,p104_l21 p t (c := I.fst) (d := I.snd)
    (by exact_mod_cast l) (by exact_mod_cast r) ?_⟩
  exact lt_of_le_of_lt (sub_le_sub (by exact_mod_cast v) (by exact_mod_cast u)) w

theorem p087_l16_counterexample :
    ¬ Coherent (sigmaExp (1/2) 0) := by
  intro h
  have i : (qPower (1/2) 0,qPower (1/2) 1) ∈ sigmaExp (1/2) 0 :=
    ⟨box 0 1 (by norm_num),by norm_num [brackets,box],rfl⟩
  have t := h _ i _ i
  norm_num [qPower_eq (by norm_num : (0:ℝ) < 1/2)] at t

theorem p087_l16_corrected (p : 0 < A) (x : ℝ) : Coherent (familyExp A x) := by
  rintro _ ⟨q,i,rfl⟩ _ ⟨r,j,rfl⟩
  rcases le_total 1 A with a|a
  · rw [p104_l41 a,p104_l41 a]
    exact proposition_2_3_9 a (by exact_mod_cast i.1.trans j.2)
  · rw [p104_l42 p a,p104_l42 p a]
    change qPower A q.snd ≤ qPower A r.fst
    rw [qPower_eq p,qPower_eq p]
    exact Real.rpow_le_rpow_of_exponent_ge p a (j.1.trans i.2)

theorem exponentEnclosure (p : 0 < A) (x : ℝ) : Common (familyExp A x) (A^x) := by
  rintro _ ⟨q,h,rfl⟩
  rcases le_total 1 A with a|a
  · rw [p104_l41 a]; simp only [qPower_eq p,mem_Icc]
    exact ⟨Real.rpow_le_rpow_of_exponent_le a h.1,Real.rpow_le_rpow_of_exponent_le a h.2⟩
  · rw [p104_l42 p a]; simp only [qPower_eq p,mem_Icc]
    exact ⟨Real.rpow_le_rpow_of_exponent_ge p a h.2,Real.rpow_le_rpow_of_exponent_ge p a h.1⟩

theorem proposition_2_3_13 (p : 0 < A) (x : ℝ) :
    Fine (familyExp A x) ∧ Coherent (familyExp A x) := by
  refine ⟨?_,p087_l16_corrected p x⟩
  intro e t
  obtain ⟨I,i,_⟩ := small (name x) one_pos
  obtain ⟨_,_,q,h,_,_,_,_,w⟩ := expSample p _ I i t
  rw [name_val] at h
  exact ⟨_,⟨q,h,rfl⟩,w⟩

theorem p100_l20 (p : 0 < A) (X : Number) :
    Fine (exponentialBox A '' X.boxes) ∧ Coherent (exponentialBox A '' X.boxes) ∧
    Common (exponentialBox A '' X.boxes) (A^(val X)) := by
  have t : Common (exponentialBox A '' X.boxes) (A^(val X)) := by
    rintro _ ⟨q,i,rfl⟩
    exact exponentEnclosure p _ _ ⟨q,inside i,rfl⟩
  refine ⟨?_,t.coherent,t⟩
  intro ε e
  have b : 0 ≤ expBudget A (val X-1) (val X+1) := by unfold expBudget; positivity
  obtain ⟨q,i,h⟩ := small X (lt_min one_pos
    (show 0 < ε/(expBudget A (val X-1) (val X+1)+1) by positivity))
  obtain ⟨l,r⟩ := p104_l23_counterexample (inside i) (lt_min_iff.mp h).1
  exact ⟨_,⟨q,i,rfl⟩,p104_l21 p e l.le r.le (lt_min_iff.mp h).2⟩

theorem proposition_2_3_11 (a : 1 ≤ A) (x : ℝ) :
    Fine (sigmaExp A x) ∧ Coherent (sigmaExp A x) := by
  have h : sigmaExp A x = familyExp A x := by
    ext I; simp only [sigmaExp,familyExp,mem_setOf_eq,p104_l41 a]
  rw [h]; exact proposition_2_3_13 (zero_lt_one.trans_le a) x

def exponential (A : ℝ) (p : 0 < A) (x : ℝ) :=
  complete (familyExp A x) (proposition_2_3_13 p x).1 (proposition_2_3_13 p x).2

@[simp] theorem expValue (p : 0 < A) (x : ℝ) : val (exponential A p x) = A^x :=
  (exponentEnclosure p x).value (proposition_2_3_13 p x).1 (proposition_2_3_13 p x).2

theorem p104_l33 (a : 1 ≤ A) (x : ℝ) :
    val (complete (sigmaExp A x) (proposition_2_3_11 a x).1 (proposition_2_3_11 a x).2) = A^x := by
  apply Common.value
  rintro _ ⟨q,i,rfl⟩
  rw [← p104_l41 a]; exact exponentEnclosure (zero_lt_one.trans_le a) x _ ⟨q,i,rfl⟩

theorem p104_l34 (p : 0 < A) (x : ℝ) : val (exponential A⁻¹ (inv_pos.mpr p) (-x)) = A^x := by
  rw [expValue,Real.inv_rpow p.le,Real.rpow_neg p.le,inv_inv]

theorem proposition_2_3_15_1 (p : 0 < A) {X Y : Number} (h : X ≈ Y) :
    exponential A p (val X) ≈ exponential A p (val Y) := by
  rw [realEq,expValue,expValue,realEq.mp h]
theorem proposition_2_3_15_2 (p : 0 < A) (x y : ℝ) :
    exponential A p (x+y) ≈ exponential A p x * exponential A p y := by
  simp [realEq,Real.rpow_add p]
theorem proposition_2_3_15_3 (p : 0 < A) (x y : ℝ) :
    exponential (val (exponential A p x)) (by rw [expValue]; positivity) y ≈ exponential A p (x*y) := by
  simp [realEq,Real.rpow_mul p.le]
theorem proposition_2_3_15_4 (p : 0 < A) (q : 0 < B) (x : ℝ) :
    exponential (A*B) (mul_pos p q) x ≈ exponential A p x * exponential B q x := by
  simp [realEq,Real.mul_rpow p.le q.le]
theorem corollary_2_3_16 (p : 0 < A) (x : ℝ) :
    val (exponential A p (-x)) = 1/val (exponential A p x) := by
  rw [expValue,expValue,Real.rpow_neg p.le,one_div]

theorem p106_l03 (a : 1 ≤ A) (l : (r:ℝ) ≤ x) (h : x ≤ s) (u : ℝ) :
    (A^x)^u ∈ Icc (min (A^((r:ℝ)*u)) (A^((s:ℝ)*u))) (max (A^((r:ℝ)*u)) (A^((s:ℝ)*u))) := by
  rw [← Real.rpow_mul (zero_le_one.trans a)]
  rcases le_total 0 u with p|p
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow_of_exponent_le a (mul_le_mul_of_nonneg_right l p)),
      (Real.rpow_le_rpow_of_exponent_le a (mul_le_mul_of_nonneg_right h p)).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_exponent_le a (mul_le_mul_of_nonpos_right h p)),
      (Real.rpow_le_rpow_of_exponent_le a (mul_le_mul_of_nonpos_right l p)).trans (le_max_left _ _)⟩

theorem p106_l07 (a : 1 ≤ A) (p : 0 ≤ x) (l : (r:ℝ) ≤ y) (h : y ≤ s) :
    A^(x*y) ∈ Icc ((A^x)^(r:ℝ)) ((A^x)^(s:ℝ)) := by
  rw [← Real.rpow_mul (zero_le_one.trans a),← Real.rpow_mul (zero_le_one.trans a)]
  exact ⟨Real.rpow_le_rpow_of_exponent_le a (mul_le_mul_of_nonneg_left l p),
    Real.rpow_le_rpow_of_exponent_le a (mul_le_mul_of_nonneg_left h p)⟩

theorem p106_l05 (p : 0 < A) (x u : ℝ) :
    let S := {I : Panel | ∃ q : Q, brackets q x ∧
      I = (min (A^((q.fst:ℝ)*u)) (A^((q.snd:ℝ)*u)),
        max (A^((q.fst:ℝ)*u)) (A^((q.snd:ℝ)*u)))}
    Fine S ∧ Common S ((A^x)^u) ∧ Common S (A^(x*u)) := by
  have k := Real.rpow_pos_of_pos p u
  have e (r : ℚ) : A^((r:ℝ)*u) = qPower (A^u) r := by
    rw [qPower_eq k,mul_comm,Real.rpow_mul p.le]
  have t := exponentEnclosure k x
  rw [← Real.rpow_mul p.le,mul_comm u x] at t
  simp only [e,← Real.rpow_mul p.le]
  exact ⟨(proposition_2_3_13 k x).1,t,t⟩

theorem exercise_2_3_4 (p : 0 < A) (q : 0 < B) (x y : ℝ) :
    (x = y → A^x = A^y) ∧ A^(x+y) = A^x*A^y ∧ (A^x)^y = A^(x*y) ∧ (A*B)^x = A^x*B^x :=
  ⟨fun h => by rw [h],Real.rpow_add p _ _,(Real.rpow_mul p.le _ _).symm,Real.mul_rpow p.le q.le⟩

abbrev OrderedPowerFamily := @sigmaExp
abbrev UnsaturatedExponent := @p100_l20
abbrev ReversedPowers := @p087_l16_counterexample
abbrev CrossPowerBounds := @p087_l16_corrected
abbrev FineScaledBrackets := @p106_l05
abbrev OrderedFamilyLimit := @proposition_2_3_11
abbrev SafeBudget := @p104_l21
abbrev ConstantUpperSlope := @p104_l22_counterexample
abbrev SharpBudget := @p104_l22_corrected
abbrev SmallBracketConfinement := @p104_l23_counterexample
abbrev NoPowerEscape := @p104_l23_corrected
abbrev IntersectSamples := @p104_l29
abbrev OrderedAlternative := @p104_l33
abbrev ReciprocalAlternative := @p104_l34
abbrev UnifiedPowerFamily := @familyExp
abbrev RisingBox := @p104_l41
abbrev FallingBox := @p104_l42
abbrev UnifiedLimit := @proposition_2_3_13
abbrev RealPowerBracket := @exponentEnclosure
abbrev SortedLength := @p105_l21
abbrev ExponentSampler := @expSample
abbrev CompletedExponential := @exponential
abbrev ExponentialInterpretation := @expValue
abbrev RespectExponents := @proposition_2_3_15_1
abbrev RealExponentSum := @proposition_2_3_15_2
abbrev RealPowerIteration := @proposition_2_3_15_3
abbrev RealProductPower := @proposition_2_3_15_4
abbrev ScaledBracket := @p106_l03
abbrev IteratedBracket := @p106_l07
abbrev OppositeRealIndex := @corollary_2_3_16
abbrev FourPowerLaws := @exercise_2_3_4

end
end Bridger.RealAnalysisConstructive.Chapter02
