import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Cancellation
import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.ProductRule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Metric Complex Chapter02 Chapter03 Chapter04 Chapter05
open scoped Real
open scoped Topology

def sine (z : ℂ) := sin (π*z)
def paired (i : ℕ) (z : ℂ) := 1 - z^2 / (i+1 : ℂ)^2
def positiveRoots (i : ℕ) : ℂ := i+1
def negativeRoots (i : ℕ) : ℂ := -(i+1 : ℂ)
def degreeOne (_ : ℕ) := 1
def signedFactors := Sum.elim (elementarySeq positiveRoots degreeOne)
  (elementarySeq negativeRoots degreeOne)

lemma piNZ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero

lemma sineD (z : ℂ) : HasDerivAt sine (π*cos (π*z)) z := by
  unfold sine
  simpa [mul_comm] using! (((hasDerivAt_id' z).const_mul (π:ℂ)).csin)

theorem p203_l05 (z : ℂ) :
    (sine z = 0 ↔ ∃ k : ℤ, k = z) ∧ (sine z = 0 → SimpleZero sine z) := by
  constructor
  · refine ⟨fun e => by_contra fun t => sin_pi_mul_ne_zero t e,?_⟩
    rintro ⟨k,rfl⟩
    rw [sine,mul_comm,sin_int_mul_pi]
  intro e
  have a := Differentiable.analyticAt (fun x => (sineD x).differentiableAt) z
  have v : cos (π*z) ≠ 0 := by
    rcases Complex.sin_eq_zero_iff_cos_eq.mp e with h|h <;> simp [h]
  exact ⟨one_pos,a,by simpa using a.analyticOrderAt_eq_one_of_zero_deriv_ne_zero e (by rw [(sineD _).deriv]; exact mul_ne_zero piNZ v)⟩
abbrev SimpleSineZeros := p203_l05

lemma reciprocalSquares (r : ℝ) : Summable (fun i : ℕ => (r/(i+1 : ℝ))^2) := by
  have t := ((summable_nat_add_iff 1).mpr
    (Real.summable_nat_pow_inv.mpr (show 1 < 2 by decide))).mul_left (r^2)
  simpa [div_pow,div_eq_mul_inv,mul_pow] using t

lemma rootNorm (i : ℕ) : ‖positiveRoots i‖ = (i:ℝ)+1 := by
  simpa [positiveRoots] using Complex.norm_of_nonneg (show 0 ≤ (i:ℝ)+1 by positivity)

theorem p203_l06 :
    AdmissibleDegrees positiveRoots degreeOne ∧ AdmissibleDegrees negativeRoots degreeOne ∧
    normalProduct (elementarySeq positiveRoots degreeOne) univ ∧
    normalProduct (elementarySeq negativeRoots degreeOne) univ := by
  have L (a : ℕ → ℂ) (h : ∀ i : ℕ, ‖a i‖ = (i:ℝ)+1) :
      AdmissibleDegrees a degreeOne ∧ normalProduct (elementarySeq a degreeOne) univ := by
    have s : AdmissibleDegrees a degreeOne := fun r _ => by
      simpa [degreeOne,h] using reciprocalSquares r
    refine ⟨s,p201_l43 ?_ s⟩
    intro K k
    obtain ⟨R,t⟩ := k.isBounded.exists_norm_le
    obtain ⟨n,w⟩ := exists_nat_gt R
    apply (finite_Iio n).subset
    intro i hi
    have b := (t _ hi.1).trans_lt w
    rw [h] at b
    exact_mod_cast (by linarith : (i:ℝ) < n)
  obtain ⟨a,b⟩ := L _ rootNorm
  obtain ⟨c,d⟩ := L negativeRoots (fun i => (norm_neg _).trans (rootNorm i))
  exact ⟨a,c,b,d⟩
abbrev SineGenusOne := p203_l06

theorem p203_l45 (i : ℕ) (z : ℂ) :
    signedFactors (.inl i) z * signedFactors (.inr i) z = paired i z := by
  change Elementary 1 (z/((i:ℂ)+1)) * Elementary 1 (z/(-(i+1:ℂ))) = _
  rw [div_neg]
  simp only [Elementary,definition_8_2_1,correction,Finset.sum_range_one,zero_add,Nat.cast_zero,
    pow_one,div_one,Complex.exp_neg,paired]
  field_simp [Complex.exp_ne_zero,Nat.cast_add_one_ne_zero i]; ring
abbrev PairOppositeZeros := p203_l45

theorem p203_l37 (z : ℂ) :
    HasProd (fun i => signedFactors i z) (prodValue paired z) ∧
    Summable (fun i => ‖signedFactors i z - 1‖) := by
  obtain ⟨_,_,a,b⟩ := p203_l06
  have p := (prodExists a (mem_univ z)).hasProd
  have q := (prodExists b (mem_univ z)).hasProd
  have H : HasProd (fun i => paired i z) (prodValue (elementarySeq positiveRoots degreeOne) z *
      prodValue (elementarySeq negativeRoots degreeOne) z) := by
    rw [show (fun i => paired i z) = (fun i => signedFactors (.inl i) z * signedFactors (.inr i) z) from funext fun i => (p203_l45 i z).symm]
    exact p.mul q
  rw [prodValue,H.tprod_eq]
  exact ⟨HasProd.sum (f := fun i => signedFactors i z) p q,
    (HasSum.sum (f := fun i => ‖signedFactors i z - 1‖)
    (prodAbsAt a (mem_univ z)).hasSum (prodAbsAt b (mem_univ z)).hasSum).summable⟩
abbrev UnorderedSineFactors := p203_l37

lemma pairDiff (i : ℕ) : Holomorphic (paired i) univ := fun z _ => by unfold paired; fun_prop

lemma pairNormal : normalProduct paired univ := by
  apply normalMajorant isOpen_univ pairDiff
  intro K _ k
  obtain ⟨r,p,b⟩ := k.isBounded.subset_ball_lt 0 0
  refine ⟨_,reciprocalSquares r,Eventually.of_forall fun i z hz => ?_⟩
  have j : ‖z‖ ≤ r := (mem_ball_zero_iff.mp (b hz)).le
  have w : ‖(i:ℂ)+1‖ = (i:ℝ)+1 := rootNorm i
  rw [paired,sub_right_comm,sub_self,zero_sub,norm_neg,norm_div,norm_pow,norm_pow,w,div_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) j _) (by positivity)

theorem p203_l38 : HasDerivAt (fun z => (π : ℂ)*z*prodValue paired z) π 0 := by
  have d := (corollary_8_1_9 isOpen_univ pairDiff pairNormal).1 0 trivial
  have t : prodValue paired 0 = 1 := by simp [prodValue,paired]
  simpa [t] using! (((hasDerivAt_id' (0 : ℂ)).const_mul (π:ℂ)).mul d.hasDerivAt)
abbrev EulerNormalization := p203_l38

lemma pairNZ {z : ℂ} (hz : z ∈ integerComplement) (i : ℕ) : paired i z ≠ 0 := by
  simpa [paired,sineTerm,neg_div,sub_eq_add_neg] using sineTerm_ne_zero hz i

private lemma pairRoot (i : ℕ) (z : ℂ) :
    paired i z = 0 ↔ z^2 = (i+1:ℂ)^2 := by
  rw [paired,sub_eq_zero,eq_comm,div_eq_one_iff_eq (pow_ne_zero _ (Nat.cast_add_one_ne_zero i))]

private lemma pairRootNorm {i : ℕ} {z : ℂ} (e : paired i z = 0) :
    ‖z‖ = (i:ℝ)+1 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((pairRoot i z).mp e) with h|h
  · rw [h]; exact rootNorm i
  rw [h,norm_neg]; exact rootNorm i

private lemma pairSimple {i : ℕ} {z : ℂ} (e : paired i z = 0) : SimpleZero (paired i) z := by
  have d := analytic isOpen_univ (pairDiff i) z trivial
  have n : z ≠ 0 := norm_pos_iff.mp (by rw [pairRootNorm e]; positivity)
  have t := (((hasDerivAt_pow 2 z).div_const ((i+1:ℂ)^2)).const_sub 1).deriv
  have v : deriv (paired i) z ≠ 0 := by
    change deriv (fun x => 1 - x^2 / (i+1:ℂ)^2) z ≠ 0
    rw [t]
    simp [n,Nat.cast_add_one_ne_zero i]
  exact ⟨one_pos,d,by simpa using d.analyticOrderAt_eq_one_of_zero_deriv_ne_zero e v⟩

private lemma integerRoot {z : ℂ} (u : z ∉ integerComplement) (v : z ≠ 0) :
    ∃ i, paired i z = 0 := by
  obtain ⟨k,rfl⟩ := not_not.mp (mt mem_integerComplement_iff.mpr u)
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact (v (by simp)).elim
    | succ i => exact ⟨i,(pairRoot i _).mpr (by simp)⟩
  | negSucc i => exact ⟨i,(pairRoot i _).mpr (by simp [Int.negSucc_eq] <;> ring)⟩

open Classical in
theorem p203_l67 :
    ∃ μ : ℂ → ℕ, (∀ z, μ z = if z ∈ integerComplement then 0 else 1) ∧
      realizes univ μ sine ∧ realizes univ μ (fun z => π*z*prodValue paired z) := by
  let μ := fun z : ℂ => if z ∈ integerComplement then (0:ℕ) else 1
  have A : Holomorphic sine univ := fun z _ => (sineD z).differentiableAt
  have P := corollary_8_1_9 isOpen_univ pairDiff pairNormal
  let L := fun z : ℂ => π*z
  have D : Holomorphic L univ := fun _ _ => differentiableAt_fun_id.const_mul _
  have B : Holomorphic (L * prodValue paired) univ := fun z hz => (D z hz).mul (P.1 z hz)
  refine ⟨μ,fun _ => rfl,⟨A,?_⟩,B,?_⟩
  · intro z hz
    by_cases u : z ∈ integerComplement
    · simpa [μ,u] using (analytic isOpen_univ A z hz).analyticOrderAt_eq_zero.mpr
        (show sine z ≠ 0 from sin_pi_mul_ne_zero u)
    have v := (p203_l05 z).1.mpr (not_not.mp (mt mem_integerComplement_iff.mpr u))
    simpa [μ,u] using ((p203_l05 z).2 v).2.2
  intro z hz
  change analyticOrderAt (L * prodValue paired) z = _
  have H := analytic isOpen_univ B z hz
  by_cases u : z ∈ integerComplement
  · have n : prodValue paired z ≠ 0 := fun e => by
      obtain ⟨i,w⟩ := (P.2 z hz).mp e
      exact pairNZ u i w
    simpa [μ,u] using H.analyticOrderAt_eq_zero.mpr
      (mul_ne_zero (mul_ne_zero piNZ (integerComplement.ne_zero u)) n)
  by_cases v : z = 0
  · subst z
    have t : deriv (L * prodValue paired) 0 ≠ 0 := by
      change deriv (fun z => (π:ℂ)*z*prodValue paired z) 0 ≠ 0
      rw [p203_l38.deriv]; exact piNZ
    simpa [μ,u] using H.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [L]) t
  obtain ⟨i,w⟩ := integerRoot u v
  have e : analyticOrderAt (prodValue paired) z = ({i} : Set ℕ).ncard := by
    apply countProduct isOpen_univ pairDiff pairNormal hz (finite_singleton i)
    · intro j
      constructor
      · intro m
        have t := (pairRootNorm m).symm.trans (pairRootNorm w)
        change j = i
        exact_mod_cast (add_right_cancel t : (j:ℝ) = i)
      rintro rfl; exact w
    rintro _ rfl; exact pairSimple w
  have j := analytic isOpen_univ D z hz
  rw [analyticOrderAt_mul j (analytic isOpen_univ P.1 z hz),
    j.analyticOrderAt_eq_zero.mpr (mul_ne_zero piNZ v),e]
  simp [μ,u]
abbrev PairedSineDivisor := p203_l67

theorem p203_l79 {g : ℂ → ℂ} (d : Differentiable ℂ g)
    (a : ∀ z, sine z = exp (g z) * (π*z*prodValue paired z)) :
    exp (g 0) = 1 ∧ ∀ z, exp (g z - g 0) = exp (g z) := by
  have t := ((d 0).hasDerivAt.cexp.mul p203_l38).deriv
  simp only [Pi.mul_def,Function.comp_def] at t
  erw [← funext a,(sineD 0).deriv] at t
  have v : exp (g 0) = 1 := by
    apply mul_right_cancel₀ piNZ
    simpa using t.symm
  exact ⟨v,fun z => by rw [exp_sub,v,div_one]⟩
abbrev NormalizeUnitAtOrigin := @p203_l79

theorem p203_l69 : ∃ g, Differentiable ℂ g ∧ g 0 = 0 ∧
    ∀ z, sine z = exp (g z) * (π*z*prodValue paired z) := by
  obtain ⟨μ,_,h,k⟩ := p203_l67
  obtain ⟨q,d,v,t⟩ := p202_l29 h k
  obtain ⟨g,D,e⟩ := corollary_4_3_4 p099_l31.1 q (fun z _ => d z) (fun z _ => v z)
  have u : Differentiable ℂ g := fun z => D z trivial
  have w (z) : sine z = exp (g z) * (π*z*prodValue paired z) := by
    rw [show exp (g z) = q z from e (mem_univ z),t z,mul_comm]
  exact ⟨fun z => g z - g 0,u.sub_const _,sub_self _,fun z => by
    rw [(p203_l79 u w).2 z,w]⟩
abbrev NormalizedSineUnit := p203_l69

theorem proposition_8_2_6 : normalProduct paired univ ∧
    ∀ z : ℂ, sin (π*z) = π*z*prodValue paired z := by
  refine ⟨pairNormal,fun z => tendsto_nhds_unique (Complex.tendsto_euler_sin_prod z) ?_⟩
  exact (prodExists pairNormal (mem_univ z)).hasProd.tendsto_prod_nat.const_mul _
abbrev SineFactorization := proposition_8_2_6

lemma pullProduct (φ : ℂ → ℂ) (c : Continuous φ) :
    normalProduct (fun i z => paired i (φ z)) univ := by
  intro K _ k
  obtain ⟨v,h⟩ := pairNormal _ (subset_univ _) (k.image c)
  refine ⟨v ∘ φ,Metric.tendstoUniformlyOn_iff.mpr fun ε e => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε e] with N t
  exact fun x hx => t _ (mem_image_of_mem _ hx)

theorem exercise_8_2_7 :
    normalProduct (fun i z => paired i (z + 1/2)) univ ∧
    ∀ z : ℂ, cos (π*z) = π*(z+1/2)*prodValue (fun i w => paired i (w+1/2)) z := by
  refine ⟨pullProduct _ (by fun_prop),fun z => ?_⟩
  have h := proposition_8_2_6.2 (z+1/2)
  rw [show (π : ℂ)*(z+1/2) = π*z+π/2 by ring,sin_add_pi_div_two] at h
  rw [h]; change _ = (π:ℂ)*(z+1/2)*prodValue paired (z+1/2); ring
abbrev ShiftedCosineProduct := exercise_8_2_7

theorem exercise_8_2_8 :
    normalProduct (fun i z => 1 + z^2 / ((π:ℂ)*(i+1))^2) univ ∧
    ∀ z : ℂ, sinh z = z * prodValue (fun i w => 1 + w^2 / ((π:ℂ)*(i+1))^2) z := by
  let φ := fun z : ℂ => z*I/π
  have E : (fun (i : ℕ) (z : ℂ) => 1 + z^2 / ((π:ℂ)*(i+1))^2) =
      fun i z => paired i (φ z) := by
    funext i z
    simp only [paired,φ,div_pow,mul_pow,I_sq,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [E]
  refine ⟨pullProduct _ (by unfold φ; fun_prop),fun z => ?_⟩
  have h := proposition_8_2_6.2 (φ z)
  rw [show (π:ℂ)*φ z = z*I by unfold φ; field_simp [piNZ],sin_mul_I] at h
  apply mul_right_cancel₀ I_ne_zero
  rw [h]
  change z*I*prodValue paired (φ z) = z*prodValue paired (φ z)*I
  ring
abbrev HyperbolicSineProduct := exercise_8_2_8

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
