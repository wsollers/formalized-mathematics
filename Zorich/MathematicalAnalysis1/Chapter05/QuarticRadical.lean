import Zorich.MathematicalAnalysis1.Chapter05.QuarticReduction

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Polynomial

namespace QuarticReduction

/-- The first coordinate is the invertible linear fraction. The
multiplier of the radical is the absolute value of a quadratic
polynomial divided by the square of the same denominator. -/
structure Chart where
  α : ℝ
  β : ℝ
  γ : ℝ
  invertible : α - β*γ ≠ 0
  A : ℝ
  sign : A = 1 ∨ A = -1
  m : ℝ
  n : ℝ
  c : ℝ
  d : ℝ
  e : ℝ

namespace Chart

variable (C : Chart)

def w (t : ℝ) := C.γ*t+1
def x (t : ℝ) := (C.α*t+C.β)/C.w t
def L (t : ℝ) := C.c+C.d*t+C.e*t^2
def H (t : ℝ) := C.A*(1+C.m*t^2)*(1+C.n*t^2)

def Represents (F : ℝ → ℝ) : Prop :=
  ∀ t, C.w t ≠ 0 → F (C.x t) = C.L t ^ 2 * C.H t / C.w t ^ 4

lemma inverse (u : ℝ) (regular : C.α-C.γ*u ≠ 0) :
    let t := (u-C.β)/(C.α-C.γ*u)
    C.w t ≠ 0 ∧ C.x t = u := by
  intro t
  have denominator : C.w t = (C.α-C.β*C.γ)/(C.α-C.γ*u) := by
    unfold w t
    field_simp
    ring
  have allowed : C.w t ≠ 0 := by rw [denominator]; exact div_ne_zero C.invertible regular
  refine ⟨allowed,(div_eq_iff allowed).mpr ?_⟩
  have identity : t*(C.α-C.γ*u) = u-C.β := div_mul_cancel₀ _ regular
  unfold w
  linear_combination identity

lemma derivative (t : ℝ) (regular : C.w t ≠ 0) :
    HasDerivAt C.x ((C.α-C.β*C.γ)/C.w t^2) t ∧ (C.α-C.β*C.γ)/C.w t^2 ≠ 0 := by
  refine ⟨?_, div_ne_zero C.invertible (pow_ne_zero _ regular)⟩
  have numerator := ((hasDerivAt_id' t).const_mul C.α).add_const C.β
  have denominator := ((hasDerivAt_id' t).const_mul C.γ).add_const 1
  convert! numerator.fun_div denominator regular using 1
  unfold w
  ring

lemma radical {F : ℝ → ℝ} (rep : C.Represents F) (t : ℝ) (allowed : C.w t ≠ 0) :
    √(F (C.x t)) = |C.L t| * √(C.H t) / C.w t ^ 2 := by
  rw [rep t allowed, sqrt_div' _ (by positivity), sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs,
    show C.w t ^ 4 = (C.w t ^ 2)^2 by ring, sqrt_sq (sq_nonneg _)]

end Chart

private lemma rescale {F : ℝ → ℝ} (α β γ k m n c d e : ℝ)
    (valid : α - β*γ ≠ 0) (nonzero : k ≠ 0)
    (product : ∀ t : ℝ, γ*t+1 ≠ 0 →
      F ((α*t+β)/(γ*t+1)) =
        (c+d*t+e*t^2)^2 * (k*(1+m*t^2)*(1+n*t^2)) / (γ*t+1)^4) :
    ∃ C : Chart, C.Represents F := by
  have scale : ∃ A : ℝ, (A = 1 ∨ A = -1) ∧ (√|k|)^2 * A = k := by
    rw [sq_sqrt (abs_nonneg k)]
    rcases lt_or_gt_of_ne nonzero with neg | pos
    · exact ⟨-1,Or.inr rfl, by rw [abs_of_neg neg]; ring⟩
    exact ⟨1,Or.inl rfl, by rw [abs_of_pos pos,mul_one]⟩
  obtain ⟨A,sign,equation⟩ := scale
  refine ⟨⟨α,β,γ,valid,A,sign,m,n,√|k| * c,√|k| * d,√|k| * e⟩, ?_⟩
  intro t regular
  dsimp only [Chart.x,Chart.w,Chart.L,Chart.H]
  rw [product t regular]
  congr 1
  linear_combination -(c+d*t+e*t^2)^2*(1+m*t^2)*(1+n*t^2)*equation

theorem chart {F : ℝ → ℝ} (form : EvenForm F ∨ Repeated F) :
    ∃ C : Chart, C.Represents F := by
  rcases form with ⟨α,β,γ,k,m,n,valid,nonzero,product⟩ | ⟨k,r,b,d,nonzero,product⟩
  · apply rescale α β γ k m n 1 0 0 valid nonzero
    intro t regular
    simpa using product t regular
  -- After translating x = t+b the remaining quadratic is t²+d.
  -- If d = 0 take both squares out instead of dividing by d.
  by_cases zero : d = 0
  · subst d
    apply rescale 1 b 0 k 0 0 0 (b-r) 1 (by simp) nonzero
    intro t _
    rw [product]
    unfold quad
    ring
  apply rescale 1 b 0 (k*d) (1/d) 0 (b-r) 1 0 (by simp) (mul_ne_zero nonzero zero)
  intro t _
  simp only [zero_mul, zero_add, one_mul, one_pow, div_one, product, quad]
  field_simp
  ring

namespace Chart

variable (C : Chart)

def denominator : PlanePolynomial :=
  MvPolynomial.C C.γ * MvPolynomial.X true + 1

@[simp] lemma denominatorValue (t y : ℝ) : planeValue t y C.denominator = C.w t := by
  simp [planeValue,denominator,w]

-- A branch σ = ±1 gives √(L²) = σ L. Clear a power of w after each
-- multiplication, keeping it explicit to test exactly the original poles.
lemma substitute (σ : ℝ) (P : PlanePolynomial) :
    ∃ (N : PlanePolynomial) (i : ℕ), ∀ t y : ℝ, C.w t ≠ 0 →
      planeValue t y N = planeValue (C.x t) (σ*C.L t*y/C.w t^2) P * C.w t ^ i := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, 0, by simp [planeValue]⟩
  | add P Q left right =>
    obtain ⟨A,i,first⟩ := left
    obtain ⟨B,j,second⟩ := right
    refine ⟨A*C.denominator^j+B*C.denominator^i, i+j, ?_⟩
    intro t y regular
    rw [map_add,map_mul,map_mul,map_pow,map_pow,denominatorValue,first t y regular,
      second t y regular,map_add,pow_add]
    ring
  | mul_X P axis previous =>
    obtain ⟨A,i,identity⟩ := previous
    have variableValue :
        ∃ (B : PlanePolynomial) (j : ℕ), ∀ t y : ℝ, C.w t ≠ 0 →
          planeValue t y B =
            planeValue (C.x t) (σ*C.L t*y/C.w t^2) (MvPolynomial.X axis) * C.w t^j := by
      cases axis with
      | true =>
        refine ⟨MvPolynomial.C C.α * MvPolynomial.X true + MvPolynomial.C C.β,1,?_⟩
        intro t y regular
        simp [planeValue, x, div_mul_cancel₀ _ regular]
      | false =>
        let T : PlanePolynomial := MvPolynomial.X true
        let B := MvPolynomial.C C.c + MvPolynomial.C C.d*T + MvPolynomial.C C.e*T^2
        refine ⟨MvPolynomial.C σ*B*MvPolynomial.X false,2,?_⟩
        intro t y regular
        simp [planeValue, B, T, L, div_mul_cancel₀ _ (pow_ne_zero 2 regular)]
    obtain ⟨B,j,variableIdentity⟩ := variableValue
    refine ⟨A*B,i+j,?_⟩
    intro t y regular
    rw [map_mul, identity t y regular, variableIdentity t y regular, map_mul, pow_add]
    ring

lemma quotient {F : ℝ → ℝ} (rep : C.Represents F) (P Q : PlanePolynomial) (σ : ℝ) :
    ∃ N D : PlanePolynomial, ∀ t, C.w t ≠ 0 → σ*C.L t = |C.L t| →
      let y := √(C.H t)
      let z := √(F (C.x t))
      (planeValue t y D ≠ 0 ↔ planeValue (C.x t) z Q ≠ 0) ∧
      planeValue (C.x t) z P / planeValue (C.x t) z Q =
        planeValue t y N / planeValue t y D := by
  obtain ⟨A,i,first⟩ := C.substitute σ P
  obtain ⟨B,j,second⟩ := C.substitute σ Q
  refine ⟨A*C.denominator^j,B*C.denominator^i,?_⟩
  intro t regular branch y z
  have root : σ*C.L t*y/C.w t^2 = z := by rw [branch]; exact (C.radical rep t regular).symm
  rw [map_mul,map_pow,denominatorValue,map_mul,map_pow,denominatorValue,first t y regular,
    second t y regular,root]
  refine ⟨by simp [regular], ?_⟩
  rw [mul_assoc,mul_assoc _ (C.w t ^ j),mul_comm (C.w t ^ j),
    mul_div_mul_right _ _ (mul_ne_zero (pow_ne_zero i regular) (pow_ne_zero j regular))]

-- PDF 348:10–22. The sign is fixed on each branch of the removed square.
-- The same chart works for every rational function R, including its poles.
def Substitutes (F : ℝ → ℝ) : Prop :=
    C.Represents F ∧
      (∀ u, C.α-C.γ*u ≠ 0 →
        let t := (u-C.β)/(C.α-C.γ*u)
        C.w t ≠ 0 ∧ C.x t = u) ∧
      (∀ t, C.w t ≠ 0 → HasDerivAt C.x ((C.α-C.β*C.γ)/C.w t^2) t ∧
        (C.α-C.β*C.γ)/C.w t^2 ≠ 0) ∧
      (∀ t, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ*C.L t = |C.L t|) ∧
      ∀ A B : PlanePolynomial, ∀ σ : ℝ,
        ∃ N D : PlanePolynomial, ∀ t, C.w t ≠ 0 → σ*C.L t = |C.L t| →
          let y := √(C.H t)
          let z := √(F (C.x t))
          (planeValue t y D ≠ 0 ↔ planeValue (C.x t) z B ≠ 0) ∧
          planeValue (C.x t) z A / planeValue (C.x t) z B =
            planeValue t y N / planeValue t y D

lemma substitution {F : ℝ → ℝ} (rep : C.Represents F) : C.Substitutes F := by
  refine ⟨rep,C.inverse,C.derivative,?_,C.quotient rep⟩
  intro t
  rcases le_total 0 (C.L t) with positive | negative
  · exact ⟨1,Or.inl rfl,by rw [abs_of_nonneg positive,one_mul]⟩
  exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos negative,neg_one_mul]⟩

end Chart
end QuarticReduction

theorem exercise_5_7_5_d (P : ℝ[X]) (degree : P.natDegree = 4) :
    ∃ C : QuarticReduction.Chart, C.Substitutes (fun u => P.eval u) := by
  obtain ⟨C,rep⟩ := QuarticReduction.chart (F := fun u => P.eval u) (p348_l04_corrected P degree).2
  exact ⟨C,C.substitution rep⟩

abbrev QuarticRadicalSubstitution := @exercise_5_7_5_d

end
end Zorich.MathematicalAnalysis1.Chapter05
