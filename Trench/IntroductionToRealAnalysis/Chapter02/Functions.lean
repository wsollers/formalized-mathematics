import Trench.IntroductionToRealAnalysis.Chapter02.RealFunctions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-! §2.1. Domains are specified before interpreting a formula in the real field. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Set Real Filter Topology

-- @39:22-40:7 FunctionOnNonemptyDomain
def p039_l22 {X Y : Type*} (D : Set X) (_ : D.Nonempty) (f : D → Y) := range f

-- @40:8-13 SquareSineAndExponentialRanges
theorem example_2_1_1 :
    range (fun x : ℝ => x^2) = Ici 0 ∧ range sin = Icc (-1) 1 ∧ range exp = Ioi 0 := by
  refine ⟨?_, Real.range_sin, Real.range_exp⟩
  ext x
  exact ⟨by rintro ⟨y,rfl⟩; exact sq_nonneg y, fun h => ⟨√x, sq_sqrt h⟩⟩

-- @40:14-27 SquareRootFibresAndSignedRanges
theorem example_2_1_2 (x : ℝ) :
    (∀ y : ℝ, y^2 = x ↔ 0 ≤ x ∧ (y = √x ∨ y = -√x)) ∧
    (0 < x → √x ≠ -√x) ∧
    sqrt '' Ici 0 = Ici 0 ∧ (fun t => -√t) '' Ici 0 = Iic 0 := by
  refine ⟨fun y => ?_, fun h => by linarith [sqrt_pos.mpr h], ?_, ?_⟩
  · constructor
    · rintro rfl
      rw [sqrt_sq_eq_abs]
      exact ⟨sq_nonneg _, by rcases le_total 0 y with h|h <;> simp [abs_of_nonneg, abs_of_nonpos, h]⟩
    · rintro ⟨h,rfl|rfl⟩ <;> simp [sq_sqrt h]
  · ext t
    exact ⟨by rintro ⟨u,_,rfl⟩; exact sqrt_nonneg _, fun h => ⟨t^2,sq_nonneg t,sqrt_sq h⟩⟩
  · ext t
    exact ⟨by rintro ⟨u,_,rfl⟩; exact neg_nonpos.mpr (sqrt_nonneg _),
      fun h => ⟨(-t)^2,sq_nonneg (-t),by dsimp only; rw [sqrt_sq (neg_nonneg.mpr h),neg_neg]⟩⟩

-- @40:31-43 ImplicitSemicircleAndCosecantDomains
theorem p040_l31 (x : ℝ) : (0 ≤ 1-x^2 ↔ x ∈ Icc (-1) 1) ∧
    (sin x ≠ 0 ↔ ∀ k : ℤ, x ≠ k*π) := by
  constructor
  · rw [mem_Icc]; constructor
    · intro h; constructor <;> nlinarith
    · rintro ⟨h,k⟩; nlinarith
  · simp only [Ne,Real.sin_eq_zero_iff,not_exists]
    exact forall_congr' fun _ => not_congr eq_comm

-- @40:44-41:7 SingleValuedNonemptyGraph
def p040_l44 {X Y : Type*} (D : Set X) (T : Set Y) (G : Set (X × Y)) :=
  G.Nonempty ∧ G ⊆ D ×ˢ T ∧ ∀ x y z, (x,y) ∈ G → (x,z) ∈ G → y = z

-- @41:3-7 GraphDomainAndUniqueValues
theorem p041_l03 {X Y : Type*} {D : Set X} {T : Set Y} {G : Set (X × Y)}
    (h : p040_l44 D T G) :
    (Prod.fst '' G).Nonempty ∧ Prod.fst '' G ⊆ D ∧ Prod.snd '' G ⊆ T ∧
      ∀ x ∈ Prod.fst '' G, ∃! y, (x,y) ∈ G := by
  refine ⟨h.1.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨p,hp,rfl⟩; exact (h.2.1 hp).1
  · rintro _ ⟨p,hp,rfl⟩; exact (h.2.1 hp).2
  · rintro _ ⟨⟨x,y⟩,hp,rfl⟩
    exact ⟨y,hp,fun z hz => h.2.2 x z y hz hp⟩

-- @41:9-21 PointwiseArithmeticWithDomains
def definition_2_1_1 (D E : Set ℝ) (_ : (D ∩ E).Nonempty) (f g : ℝ → ℝ) :=
  ((D ∩ E, f+g, f-g, f*g), ({x | x ∈ D ∩ E ∧ g x ≠ 0}, f/g))

-- @41:22-55 TwoRadicalDomainsAndProductExtension
theorem example_2_1_3 (x : ℝ) :
    (0 ≤ 4-x^2 ↔ x ∈ Icc (-2) 2) ∧ (0 ≤ x-1 ↔ 1 ≤ x) ∧
    (0 ≤ 4-x^2 ∧ 0 ≤ x-1 ↔ x ∈ Icc 1 2) ∧
    (0 ≤ 4-x^2 ∧ 0 ≤ x-1 ∧ √(x-1) ≠ 0 ↔ x ∈ Ioc 1 2) ∧
    (x ∈ Icc (1:ℝ) 2 → √(4-x^2)*√(x-1) = √((4-x^2)*(x-1))) ∧
    (x ∈ Ioc (1:ℝ) 2 → √(4-x^2)/√(x-1) = √((4-x^2)/(x-1))) ∧
    (x ≤ -2 → 0 ≤ (4-x^2)*(x-1) ∧ x-1 < 0) := by
  have e : 0 ≤ 4-x^2 ↔ -2 ≤ x ∧ x ≤ 2 := by
    constructor
    · intro h; constructor <;> nlinarith
    · rintro ⟨h,k⟩; nlinarith
  refine ⟨e,sub_nonneg,?_,?_,?_,?_,?_⟩
  · rw [e,mem_Icc]; grind
  · rw [e,mem_Ioc,Ne,Real.sqrt_eq_zero']; grind
  · exact fun h => (sqrt_mul (e.mpr ⟨by linarith [h.1],h.2⟩) _).symm
  · exact fun h => (sqrt_div (e.mpr ⟨by linarith [h.1],h.2⟩) _).symm
  · intro h
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by linarith), by linarith⟩

-- @41:56-42:9 CommonDomainFiniteOperations
def example_2_1_4 (n : ℕ) (_ : 2 ≤ n) (D : Fin n → Set ℝ) (_ : (⋂ i, D i).Nonempty)
    (f : Fin n → ℝ → ℝ) (c : ℝ) :=
  ((⋂ i, D i, fun x : ℝ => (∑ i, f i x, ∏ i, f i x)),
    fun i => (D i, fun x => (c*f i x, f i x ^ n)))

-- @42:10-17 PolynomialRatioOnNonzeroDenominator
def p042_l10 (n m : ℕ) (a b : ℕ → ℝ) (_ : b m ≠ 0) :=
  let p := fun x : ℝ => ∑ i ∈ Finset.range (n+1), a i * x^i
  let q := fun x : ℝ => ∑ i ∈ Finset.range (m+1), b i * x^i
  ({x | q x ≠ 0}, p / q)

-- @57:46-46 SineFibreNeverSingleton
theorem exercise_2_1_1_a (x : ℝ) : ¬ ∃! y, sin y = x := by
  rintro ⟨y,rfl,h⟩
  linarith [h _ (sin_add_two_pi y), Real.pi_pos]

-- @57:47-47 PositiveExponentialExcludesNegativeMagnitude
theorem exercise_2_1_1_b (x y : ℝ) : exp y ≠ -|x| := by
  linarith [exp_pos y,abs_nonneg x]

-- @57:48-48 SumOfSquaresPlusOneNeverZero
theorem exercise_2_1_1_c (x y : ℝ) : 1+x^2+y^2 ≠ 0 := by positivity

-- @57:49-49 QuadraticFibreNeverSingleton
theorem exercise_2_1_1_d (x : ℝ) : ¬ ∃! y : ℝ, y*(y-1) = x^2 := by
  rintro ⟨y,h,u⟩
  have e := u (1-y) (by linarith)
  nlinarith [sq_nonneg x]

-- @57:50-61 RadicalAndRationalCommonDomains
theorem exercise_2_1_2 (x : ℝ) :
    let D := x ≠ 1 ∧ 0 ≤ (x-3)*(x+2)/(x-1)
    let E := x ≠ 7 ∧ 0 ≤ x^2-9
    (D ↔ x ∈ Ico (-2) 1 ∪ Ici 3) ∧
    (E ↔ x ∈ Iic (-3) ∪ Ico 3 7 ∪ Ioi 7) ∧
    (D ∧ E ↔ x ∈ Ico 3 7 ∪ Ioi 7) ∧
    (D ∧ E ∧ (x^2-16)/(x-7)*√(x^2-9) ≠ 0 ↔ x ∈ Ioo 3 4 ∪ Ioo 4 7 ∪ Ioi 7) := by
  have a : (x ≠ 1 ∧ 0 ≤ (x-3)*(x+2)/(x-1)) ↔ (-2 ≤ x ∧ x < 1) ∨ 3 ≤ x := by
    rcases lt_trichotomy x 1 with h|h|h
    · rw [le_div_iff_of_neg (by linarith : x-1 < 0)]
      simp [h.ne,h,show ¬ 3 ≤ x by linarith]
      constructor <;> intro <;> nlinarith
    · norm_num [h]
    · rw [le_div_iff₀ (by linarith : 0 < x-1)]
      simp [h.ne',h.not_gt]; constructor <;> intro <;> nlinarith
  have b : 0 ≤ x^2-9 ↔ x ≤ -3 ∨ 3 ≤ x := by
    constructor
    · intro h; by_contra! e; nlinarith [e.1,e.2]
    · rintro (h|h) <;> nlinarith
  have c : x^2-16 = 0 ↔ x = -4 ∨ x = 4 := by
    rw [show x^2-16 = (x+4)*(x-4) by ring,mul_eq_zero]; grind
  have d : x^2-9 ≤ 0 ↔ -3 ≤ x ∧ x ≤ 3 := by
    constructor
    · intro; constructor <;> nlinarith
    · rintro ⟨h,k⟩; nlinarith
  simp only [a,b,mem_union,mem_Ico,mem_Ioo,mem_Ioi,mem_Iic,mem_Ici,Ne,mul_eq_zero,
    div_eq_zero_iff,c,Real.sqrt_eq_zero',d]
  grind

-- @58:5-5 TangentExcludedAngles
theorem exercise_2_1_3_a (x : ℝ) : cos x ≠ 0 ↔ ∀ k : ℤ, x ≠ (2*k+1)*π/2 := by
  simp [Ne, Real.cos_eq_zero_iff]

-- @58:6-9 RadicalSineDenominatorExcludedAngles
theorem exercise_2_1_3_b (x : ℝ) :
    0 < 1-|sin x| ↔ ∀ k : ℤ, x ≠ (2*k+1)*π/2 := by
  rw [← exercise_2_1_3_a,Ne,cos_eq_zero_iff_sin_eq,sub_pos,abs_lt]
  have := sin_le_one x
  have := neg_one_le_sin x
  grind

-- @58:10-12 ReciprocalQuadraticExclusions
theorem exercise_2_1_3_c (x : ℝ) : x*(x-1) ≠ 0 ↔ x ≠ 0 ∧ x ≠ 1 := by simp [sub_eq_zero]

-- @58:13-14 SincFormulaDomain
theorem exercise_2_1_3_d (x : ℝ) :
    (∃! y : ℝ, x*y = sin x) ↔ x ≠ 0 := by
  constructor
  · rintro ⟨y,_,h⟩ rfl
    exact zero_ne_one ((h 0 (by simp)).trans (h 1 (by simp)).symm)
  · intro h
    exact ⟨sin x/x, mul_div_cancel₀ _ h,fun y hy => (eq_div_iff h).mpr (by rw [mul_comm,hy])⟩

-- @58:15-16 ExponentialSquareDomain
theorem exercise_2_1_3_e (x : ℝ) : (∃! y : ℝ, exp (y^2) = x ∧ 0 ≤ y) ↔ 1 ≤ x := by
  constructor
  · rintro ⟨y,⟨rfl,_⟩,_⟩
    exact one_le_exp_iff.mpr (sq_nonneg y)
  · intro h
    refine ⟨√(log x), ⟨by rw [sq_sqrt (log_nonneg h), exp_log (by linarith)],sqrt_nonneg _⟩,?_⟩
    rintro y ⟨e,w⟩
    rw [← e,log_exp,sqrt_sq w]

abbrev FunctionOnNonemptyDomain := @p039_l22
abbrev SquareSineAndExponentialRanges := @example_2_1_1
abbrev SquareRootFibresAndSignedRanges := @example_2_1_2
abbrev ImplicitSemicircleAndCosecantDomains := @p040_l31
abbrev SingleValuedNonemptyGraph := @p040_l44
abbrev GraphDomainAndUniqueValues := @p041_l03
abbrev PointwiseArithmeticWithDomains := @definition_2_1_1
abbrev TwoRadicalDomainsAndProductExtension := @example_2_1_3
abbrev CommonDomainFiniteOperations := @example_2_1_4
abbrev PolynomialRatioOnNonzeroDenominator := @p042_l10
abbrev SineFibreNeverSingleton := @exercise_2_1_1_a
abbrev PositiveExponentialExcludesNegativeMagnitude := @exercise_2_1_1_b
abbrev SumOfSquaresPlusOneNeverZero := @exercise_2_1_1_c
abbrev QuadraticFibreNeverSingleton := @exercise_2_1_1_d
abbrev RadicalAndRationalCommonDomains := @exercise_2_1_2
abbrev TangentExcludedAngles := @exercise_2_1_3_a
abbrev RadicalSineDenominatorExcludedAngles := @exercise_2_1_3_b
abbrev ReciprocalQuadraticExclusions := @exercise_2_1_3_c
abbrev SincFormulaDomain := @exercise_2_1_3_d
abbrev ExponentialSquareDomain := @exercise_2_1_3_e

end
end Trench.IntroductionToRealAnalysis.Chapter02
