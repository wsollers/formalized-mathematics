import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter02
open Complex Filter Set Metric Bornology
open scoped Topology Real

theorem p040_l03 (r t : ℝ) (n : ℕ) :
    ((r:ℂ)*exp (t*I))^n = (r:ℂ)^n * exp ((n:ℂ)*t*I) := by
  rw [mul_pow,← exp_nat_mul,mul_assoc]
abbrev MultiplyPolarAngle := p040_l03

theorem p040_l05 (a b r : ℝ) :
    (fun z : ℂ => z^2) '' {z | ∃ t ∈ Icc a b, z = r*exp (t*I)} =
    {z | ∃ t ∈ Icc (2*a) (2*b), z = (r:ℂ)^2 * exp (t*I)} := by
  ext z
  constructor
  · rintro ⟨_,⟨t,⟨u,v⟩,rfl⟩,rfl⟩
    exact ⟨2*t,⟨by linarith,by linarith⟩,by simpa using p040_l03 r t 2⟩
  · rintro ⟨t,⟨u,v⟩,rfl⟩
    refine ⟨_,⟨t/2,⟨by linarith,by linarith⟩,rfl⟩,?_⟩
    dsimp only; rw [p040_l03]; push_cast; ring_nf
abbrev SectorDoubling := p040_l05

theorem p040_l07 :
    (fun z : ℂ => z^2) '' {z | 0 ≤ z.re ∧ 0 ≤ z.im} = {z | 0 ≤ z.im} ∧
    (fun z : ℂ => z^2) '' {z | z.re ≤ 0 ∧ 0 ≤ z.im} = {z | z.im ≤ 0} := by
  have H : ∀ w : ℂ, 0 ≤ w.im → ∃ z : ℂ, (0 ≤ z.re ∧ 0 ≤ z.im) ∧ z^2 = w := by
    intro w hw
    have h := rootSquare w
    have u := congrArg im h; rw [sq,mul_im] at u
    by_cases p : 0 ≤ (sqrt w).re ∧ 0 ≤ (sqrt w).im
    · exact ⟨_,p,h⟩
    refine ⟨-sqrt w,?_,by rw [neg_sq,h]⟩
    simp only [neg_re,neg_im,neg_nonneg]
    constructor
    · by_contra! k
      have v := lt_of_not_ge (fun l => p ⟨k.le,l⟩)
      nlinarith [mul_neg_of_pos_of_neg k v]
    · by_contra! k
      have v := lt_of_not_ge (fun l => p ⟨l,k.le⟩)
      nlinarith [mul_neg_of_neg_of_pos v k]
  constructor
  · ext w
    constructor
    · rintro ⟨z,⟨a,b⟩,rfl⟩; simp [sq,mul_im,add_nonneg (mul_nonneg a b) (mul_nonneg b a)]
    · exact H w
  · ext w
    constructor
    · rintro ⟨z,⟨a,b⟩,rfl⟩
      change (z^2).im ≤ 0
      rw [sq,mul_im]; exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg a b)
        (mul_nonpos_of_nonneg_of_nonpos b a)
    · intro h
      obtain ⟨z,⟨a,b⟩,e⟩ := H (-w) (by simpa using (show w.im ≤ 0 from h))
      exact ⟨I*z,by simp [a,b],by dsimp only; rw [mul_pow,I_sq,e];ring⟩
abbrev ClosedQuadrantImages := p040_l07

abbrev p040_l23 (n : ℕ) := {z : ℂ | z^n = 1}
abbrev RootsOfUnity := p040_l23

theorem p040_l13 (n : ℕ) (hn : n ≠ 0) (r θ : ℝ) (hr : 0 < r) :
    let w : ℂ := r * exp (θ*I)
    let u := exp ((Real.log r + (θ:ℂ)*I)/n)
    let ξ := exp (2*π*I/n)
    Function.Injective (fun k : Fin n => u*ξ^k.val) ∧
    (∀ z : ℂ, z^n = w ↔ ∃ k : Fin n, u*ξ^k.val = z) ∧
    (∀ k : Fin n, ‖u*ξ^k.val‖ = r ^ (1/(n:ℝ))) ∧ (∀ z : ℂ, z^n = 0 ↔ z = 0) := by
  intro w u ξ
  letI : NeZero n := ⟨hn⟩
  have n0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn
  have a : u^n = w := by
    unfold u w
    rw [← exp_nat_mul,mul_div_cancel₀ _ n0,exp_add,
      ← ofReal_exp,Real.exp_log hr]
  have b : IsPrimitiveRoot ξ n := isPrimitiveRoot_exp n hn
  have h : u ≠ 0 := exp_ne_zero _
  refine ⟨fun i j e => Fin.ext (b.pow_inj i.isLt j.isLt (mul_left_cancel₀ h e)),?_,?_,
    fun z => pow_eq_zero_iff hn⟩
  · intro z; constructor
    · intro e
      obtain ⟨k,hk,g⟩ := b.eq_pow_of_pow_eq_one (ξ := z/u)
        (by rw [div_pow,e,← a,div_self (pow_ne_zero n h)])
      exact ⟨⟨k,hk⟩,by rw [g,mul_div_cancel₀ _ h]⟩
    · rintro ⟨k,rfl⟩
      rw [mul_pow,← pow_mul,mul_comm k.val n,pow_mul,b.pow_eq_one,one_pow,mul_one,a]
  · intro k
    have e : ‖ξ‖ = 1 := by
      unfold ξ; rw [norm_exp]; simp [div_re]
    rw [norm_mul,norm_pow,e,one_pow,mul_one,Real.rpow_def_of_pos hr]
    unfold u; rw [norm_exp]; congr 1
    rw [← ofReal_natCast,div_ofReal_re]; simp; ring
abbrev EquallySpacedRoots := p040_l13

theorem exercise_2_3_1_a {z : ℂ} (h : ‖z‖ < 1) :
    Tendsto (fun n : ℕ => z^n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
abbrev PowersShrink := @exercise_2_3_1_a

theorem exercise_2_3_1_b {z : ℂ} (h : 1 < ‖z‖) :
    Tendsto (fun n : ℕ => z^n) atTop (cobounded ℂ) := by
  apply (atTop_basis_Ioi.cobounded_of_norm.tendsto_right_iff).mpr
  intro M _
  simpa [norm_pow] using (tendsto_pow_atTop_atTop_of_one_lt h).eventually (eventually_gt_atTop M)
abbrev PowersEscape := @exercise_2_3_1_b

theorem exercise_2_3_1_c {z : ℂ} (h : ‖z‖ = 1) (e : z ≠ 1) :
    ¬ ∃ w, Tendsto (fun n : ℕ => z^n) atTop (𝓝 w) := by
  rintro ⟨w,hw⟩
  have a : ‖w‖ = 1 := tendsto_nhds_unique hw.norm (by simp [h])
  have b : w*z = w := tendsto_nhds_unique (hw.mul_const z)
    (by simpa [Function.comp_def,pow_succ] using hw.comp (tendsto_add_atTop_nat 1))
  exact e (mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [a];norm_num) : w ≠ 0)
    (b.trans (mul_one _).symm))
abbrev UnitPowersDiverge := @exercise_2_3_1_c

theorem exercise_2_3_2 (n : ℕ) (θ : ℝ) :
    let z := exp (θ*I)
    (Real.sin (n*θ):ℂ) = (z^n - z^(-(n:ℤ)))/(2*I) ∧
    (Real.cos (n*θ):ℂ) = (z^n + z^(-(n:ℤ)))/2 := by
  intro z
  have t : z^n = exp (((n*θ:ℝ):ℂ)*I) := by unfold z; rw [← exp_nat_mul];push_cast;ring_nf
  rw [zpow_neg,zpow_natCast,t,← exp_neg,← neg_mul,← ofReal_neg]
  rw [exp_mul_I,exp_mul_I]
  simp <;> field_simp <;> ring <;> simp
abbrev TrigonometricLaurentPair := exercise_2_3_2

end Lebl.GuideToCultivatingComplexAnalysis.Chapter02
