import Tao.Analysis1.Chapter05.Construction
import Mathlib.Tactic.FieldSimp

/-! §5.3. Choose a representative separated from zero before taking any reciprocals. -/

noncomputable section
namespace Tao.Analysis1.Chapter05
open Chapter04

def tens (n : ℕ) : ℚ := 10^(n+1)
def nines (n : ℕ) : ℚ := 1-1/10^n
def shrinking : Rep := pack mesh FourCauchyTests.2.1

-- 124:9-22 The positive decimal mesh represents zero.
theorem p124_l09 : Equivalent mesh (fun _ => 0) ∧ FormalLimit shrinking = 0 := by
  have h : Equivalent mesh (fun _ => 0) := by
    intro e he
    obtain ⟨N,H⟩ := SmallMeshes e he
    refine ⟨he,N,fun n hn => ?_⟩
    rw [sub_zero,abs_of_pos (meshPos _)]
    exact (H n hn).2.le
  exact ⟨h,((SameClass shrinking 0).mpr h).trans Real.mk_zero⟩

abbrev ShrinkingClass := p124_l09

-- 124:12-16 Its termwise inverses are unbounded powers of ten, hence not Cauchy.
theorem p124_l12 :
    (∀ i, mesh i ≠ 0 ∧ (mesh i)⁻¹ = tens i) ∧ ¬ HasBound ℕ tens ∧ ¬ RationalCauchy tens := by
  have H : ¬ HasBound ℕ tens := by
    rintro ⟨M,_,h⟩
    obtain ⟨n,p⟩ := NaturalAboveRational M
    have u : (n:ℚ)+1 < tens n := by
      unfold tens
      exact_mod_cast (GeometricBelowHarmonic n).1
    linarith [(le_abs_self _).trans (h n)]
  exact ⟨fun i => ⟨(meshPos i).ne',by simp [mesh,tens]⟩,H,mt (CauchyBound tens) H⟩

abbrev InvertingMeshFails := p124_l12

-- 124:23-31 One has a Cauchy representative starting with zero, which has no multiplicative inverse.
theorem p124_l23 : nines 0 = 0 ∧ (¬∃ q : ℚ, nines 0 * q = 1) ∧
    ∃ h : RationalCauchy nines, FormalLimit (pack nines h) = 1 := by
  have E : Equivalent nines (fixed 1) := by
    intro e he
    obtain ⟨N,H⟩ := AllNinesApproachOne.2 e he
    exact ⟨he,N,fun n hn => (H n hn).2⟩
  have hc := (TransferCauchy nines (fixed 1) E).mpr (unpack (fixed 1))
  refine ⟨by norm_num [nines], by simp [nines], hc, ?_⟩
  exact ((SameClass (pack nines hc) (fixed 1)).mpr E).trans Real.mk_one

abbrev ZeroTermAtOne := p124_l23

-- 124:34-37 A positive rational lower bound holds for all absolute values.
def definition_5_3_12 (a : StreamQ) := ∃ c : ℚ, 0 < c ∧ ∀ n, c ≤ |a n|

abbrev Away := definition_5_3_12

-- 124:38-39 The alternating signs have lower bound one in magnitude.
theorem example_5_3_13_signs : Away signs := ⟨1,zero_lt_one,by simp [signs,abs_pow]⟩

abbrev SignsSeparated := example_5_3_13_signs

-- 124:40-40 Even without a zero term, the mesh has no positive lower bound.
theorem example_5_3_13_mesh : ¬ Away mesh := by
  rintro ⟨c,p,h⟩
  obtain ⟨N,H⟩ := SmallMeshes c p
  exact (H N le_rfl).2.not_ge (by simpa [abs_of_pos (meshPos N)] using h N)

abbrev MeshNotSeparated := example_5_3_13_mesh

-- 124:41-41 The initial zero prevents a lower bound on all the nines truncations.
theorem example_5_3_13_nines : ¬ Away nines := by
  rintro ⟨c,p,h⟩
  exact p.not_ge (by simpa [ZeroTermAtOne.1] using h 0)

abbrev NinesNotSeparated := example_5_3_13_nines

-- 124:41-42 Powers of ten are separated from zero but unbounded.
theorem example_5_3_13_tens : Away tens ∧ ¬HasBound ℕ tens :=
  ⟨⟨1,zero_lt_one,fun i => (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 10)).trans
    (le_abs_self (tens i))⟩, InvertingMeshFails.2.1⟩

abbrev SeparatedButUnbounded := example_5_3_13_tens

-- 125:12-37 Failure at one budget forces a half-budget lower bound throughout a tail.
theorem p125_l12 (a : Rep) (h : FormalLimit a ≠ 0) :
    ∃ e : ℚ, 0 < e ∧ ¬EventuallyClose e a (fun _ => 0) ∧ ∃ N, ∀ n ≥ N, e/2 ≤ |a n| := by
  have ne : ¬ Equivalent a (fun _ => 0) :=
    fun E => h (((SameClass a 0).mpr E).trans Real.mk_zero)
  unfold Equivalent definition_5_2_6 at ne
  obtain ⟨e,k⟩ := not_forall.mp ne
  obtain ⟨p,bad⟩ := Classical.not_imp.mp k
  obtain ⟨N,H⟩ := (unpack a _ (half_pos p)).2
  have large : ∃ m ≥ N, e < |a m| := by
    by_contra! small
    exact bad ⟨p,N,fun i hi => by simpa using small i hi⟩
  obtain ⟨m,hm,b⟩ := large
  refine ⟨e,p,bad,N,fun n hn => ?_⟩
  have t := abs_add_le (a m - a n) (a n)
  rw [sub_add_cancel] at t
  linarith [H m hm n hn]

abbrev NonzeroTailGap := p125_l12

-- 125:42-46 Replacing any finite prefix preserves the class.
theorem p125_l42 (a : Rep) (N : ℕ) (q : ℚ) :
    ∃ b : Rep, (∀ n, b n = if n < N then q else a n) ∧ FormalLimit b = FormalLimit a := by
  let f : StreamQ := fun n => if n < N then q else a n
  have E : Equivalent f a :=
    fun e he => ⟨he,N,fun n hn => by simp [f,not_lt.mpr hn,he.le]⟩
  let b := pack f ((TransferCauchy _ _ E).mpr (unpack a))
  exact ⟨b,fun _ => rfl,(SameClass b a).mpr E⟩

abbrev RepairPrefix := p125_l42

-- 125:4-50 Every nonzero class has a representative separated at all indices.
theorem lemma_5_3_14 (x : ℝ) (hx : x ≠ 0) :
    ∃ a : Rep, Away a ∧ FormalLimit a = x := by
  obtain ⟨a,rfl⟩ := RealRepresentative x
  obtain ⟨e,p,_,N,h⟩ := NonzeroTailGap a hx
  obtain ⟨b,H,k⟩ := RepairPrefix a N (e/2)
  refine ⟨b,⟨e/2,half_pos p,fun n => ?_⟩,k⟩
  rw [H]
  split
  · exact le_abs_self _
  · exact h n (by omega)

abbrev SeparatedRepresentative := lemma_5_3_14

-- 126:14-27 The reciprocal error is bounded by the initial error divided by the squared gap.
theorem p126_l14 (x y c : ℚ) (p : 0 < c) (hx : c ≤ |x|) (hy : c ≤ |y|) :
    |x⁻¹-y⁻¹| = |(y-x)/(y*x)| ∧ |x⁻¹-y⁻¹| ≤ |y-x|/c^2 := by
  have a := abs_pos.mp (p.trans_le hx)
  have b := abs_pos.mp (p.trans_le hy)
  rw [show x⁻¹-y⁻¹ = (y-x)/(y*x) by field_simp <;> ring, abs_div, abs_mul]
  exact ⟨rfl,div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (by rw [sq]; exact mul_le_mul hy hx p.le (abs_nonneg _))⟩

abbrev InverseError := p126_l14

-- 125:53-126:41 Taking reciprocals preserves the rational Cauchy criterion under separation.
theorem lemma_5_3_15 (a : Rep) (h : Away a) : RationalCauchy (fun n => (a n)⁻¹) := by
  obtain ⟨c,p,b⟩ := h
  intro e he
  obtain ⟨N,H⟩ := (unpack a (c^2*e) (by positivity)).2
  refine ⟨he,N,fun i hi j hj => (InverseError _ _ c p (b i) (b j)).2.trans ?_⟩
  exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact H j hj i hi)

abbrev ReciprocalCauchy := lemma_5_3_15

def inverseTerms (a : Rep) (h : Away a) := pack (fun n => (a n)⁻¹) (ReciprocalCauchy a h)

-- 126:43-49 Choose a separated representative of the supplied nonzero real, then invert its terms.
def definition_5_3_16 (x : ℝ) (hx : x ≠ 0) : ℝ :=
  FormalLimit (inverseTerms (SeparatedRepresentative x hx).choose
    (SeparatedRepresentative x hx).choose_spec.1)

abbrev RealReciprocal := definition_5_3_16

-- 126:70-79 Termwise inverse products give one in both orders.
theorem p126_l70 (a : Rep) (h : Away a) :
    FormalLimit (inverseTerms a h) * FormalLimit a = 1 ∧
      FormalLimit a * FormalLimit (inverseTerms a h) = 1 := by
  suffices H : FormalLimit (inverseTerms a h) * FormalLimit a = 1 from
    ⟨H,(mul_comm _ _).trans H⟩
  rw [MultiplyClasses,← Real.mk_one]
  apply congrArg FormalLimit
  apply CauSeq.ext
  intro i
  obtain ⟨c,p,b⟩ := h
  exact inv_mul_cancel₀ (abs_pos.mp (p.trans_le (b i)))

abbrev InverseProduct := p126_l70

-- 126:61-127:19 Evaluating the three-factor product twice proves independence of representative.
theorem lemma_5_3_17 (a b : Rep) (ha : Away a) (hb : Away b)
    (h : FormalLimit a = FormalLimit b) :
    FormalLimit (inverseTerms a ha) = FormalLimit (inverseTerms b hb) := by
  calc
    _ = FormalLimit (inverseTerms a ha) * FormalLimit a * FormalLimit (inverseTerms b hb) := by
      rw [h,mul_assoc,(InverseProduct b hb).2,mul_one]
    _ = _ := by rw [(InverseProduct a ha).1,one_mul]

abbrev ReciprocalIndependent := lemma_5_3_17

-- 127:20-23 The chosen reciprocal is the two-sided inverse, agreeing with the field operation.
theorem p127_l20 (x : ℝ) (hx : x ≠ 0) :
    x * RealReciprocal x hx = 1 ∧ RealReciprocal x hx * x = 1 ∧ RealReciprocal x hx = x⁻¹ := by
  have h := InverseProduct _ (SeparatedRepresentative x hx).choose_spec.1
  change RealReciprocal x hx * _ = 1 ∧ _ * RealReciprocal x hx = 1 at h
  simp only [(SeparatedRepresentative x hx).choose_spec.2] at h
  refine ⟨h.2,h.1,?_⟩
  apply mul_left_cancel₀ hx
  exact h.2.trans (mul_inv_cancel₀ hx).symm

abbrev ReciprocalFieldLaws := p127_l20

-- 127:24-25 Zero cannot have a multiplicative inverse.
theorem p127_l24 (y : ℝ) : 0*y = 0 ∧ 0*y ≠ 1 := by simp

abbrev ZeroHasNoInverse := p127_l24

-- 127:26-29 Inverting a nonzero embedded rational gives its rational inverse.
theorem p127_l26 (q : ℚ) (h : q ≠ 0) :
    RealReciprocal q (by exact_mod_cast h) = FormalLimit (fixed q⁻¹) := by
  rw [(ReciprocalFieldLaws _ _).2.2,ConstantClass,Rat.cast_inv]

abbrev EmbeddedInverse := p127_l26

-- 127:30-33 Division requires a nonzero divisor.
def p127_l30 (x y : ℝ) (hy : y ≠ 0) := x * RealReciprocal y hy

abbrev DivideReal := p127_l30

-- 127:30-33 This agrees with ordinary division on its domain.
theorem p127_l32 (x y : ℝ) (hy : y ≠ 0) : DivideReal x y hy = x/y := by
  rw [DivideReal,p127_l30,(ReciprocalFieldLaws _ _).2.2,div_eq_mul_inv]

abbrev DivideRealBridge := p127_l32

-- 127:33-35 Cancel a nonzero factor by multiplying by its reciprocal.
theorem p127_l33 (x y z : ℝ) (hz : z ≠ 0) (h : x*z = y*z) : x = y := by
  have t := congrArg (fun u => u * RealReciprocal z hz) h
  simpa [mul_assoc,(ReciprocalFieldLaws z hz).1] using t

abbrev RealCancellation := p127_l33

-- 127:35-36 Zero and one give equal products with zero despite being distinct.
theorem p127_l35 : (0:ℝ)*0 = 1*0 ∧ (0:ℝ) ≠ 1 := by norm_num

abbrev ZeroFactorFailure := p127_l35

end Tao.Analysis1.Chapter05
