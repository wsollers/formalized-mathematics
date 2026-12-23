import Zorich.MathematicalAnalysis1.Chapter05.ReductionProblems
import Zorich.MathematicalAnalysis1.Chapter05.Analytic

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Polynomial Real Set

-- PDF 348:4–9. A single bad substitution would leave open the
-- possibility of another one. For x⁴+x every choice fails.
theorem p348_l04_obstruction (α β γ M N U V : ℝ) (invertible : α - β*γ ≠ 0) :
    ¬ ∀ t : ℝ, γ*t+1 ≠ 0 →
      ((α*t+β)/(γ*t+1))^4 + (α*t+β)/(γ*t+1) =
        (M+N*t^2)*(U+V*t^2)/(γ*t+1)^2 := by
  intro formula
  by_cases linear : γ = 0
  · subst γ
    simp only [zero_mul, zero_add, div_one, one_pow, mul_zero, sub_zero] at formula invertible
    have odd (t : ℝ) : (α*t+β)^4 + (α*t+β) = (α*(-t)+β)^4 + (α*(-t)+β) := by
      rw [formula t one_ne_zero, formula (-t) one_ne_zero, neg_sq]
    have cubic : α^3*β = 0 := by linear_combination (odd 2 - 2 * odd 1) / 48
    have shift := (mul_eq_zero.mp cubic).resolve_left (pow_ne_zero _ invertible)
    subst β
    exact invertible (by linear_combination (odd 1) / 2)
  -- Clear the denominator away from its pole and extend the
  -- polynomial equality there by continuity.
  let p := -1 / γ
  let left := fun t => (α*t+β)^4 + (α*t+β)*(γ*t+1)^3
  let right := fun t => (M+N*t^2)*(U+V*t^2)*(γ*t+1)^2
  have equal : EqOn left right {p}ᶜ := by
    intro t outside
    have regular : γ*t+1 ≠ 0 := by
      intro zero
      exact outside (show t = p from (eq_div_iff linear).mpr (by linarith))
    have identity := formula t regular
    dsimp [left,right]
    generalize γ*t+1 = w at regular identity ⊢
    field_simp at identity
    linear_combination identity
  have extended := equal.closure (by unfold left; fun_prop) (by unfold right; fun_prop)
  rw [(dense_compl_singleton p).closure_eq] at extended
  have pole : γ*p+1 = 0 := by unfold p; field_simp; ring
  have numerator : α*p+β ≠ 0 := by
    intro zero
    unfold p at zero
    field_simp at zero
    exact invertible (by linarith)
  have contradiction := extended (mem_univ p)
  simp [left,right,pole,numerator] at contradiction

abbrev NoQuarticSquareDenominator := @p348_l04_obstruction

namespace QuarticReduction

private lemma split (P : ℝ[X]) (degree : P.natDegree = 4) :
    ∃ Q R : ℝ[X], Q.natDegree = 2 ∧ R.natDegree = 2 ∧ P = Q * R := by
  obtain ⟨g, irreducible, h, product⟩ :=
    Polynomial.exists_irreducible_of_natDegree_pos (show 0 < P.natDegree by omega)
  have second : h ≠ 0 := by
    intro zero
    simp [product, zero] at degree
  have degrees := natDegree_mul irreducible.ne_zero second
  rw [product] at degree
  rcases corollary_5_5_2_2 irreducible with linear | quadratic
  · have cubic : h.natDegree = 3 := by omega
    obtain ⟨r, root⟩ := (exercise_5_7_5_a h cubic).1
    obtain ⟨R, factor⟩ := dvd_iff_isRoot.mpr root
    have nonzero : R ≠ 0 := by
      intro zero
      exact second (by rw [factor, zero, mul_zero])
    have sum := natDegree_mul (X_sub_C_ne_zero r) nonzero
    rw [← factor, natDegree_X_sub_C] at sum
    refine ⟨g * (X - C r), R, ?_, by omega, ?_⟩
    · rw [natDegree_mul irreducible.ne_zero (X_sub_C_ne_zero r), linear, natDegree_X_sub_C]
    rw [product,factor,mul_assoc]
  exact ⟨g,h,quadratic,by omega,product⟩

private lemma completeSquare (Q : ℝ[X]) (degree : Q.natDegree = 2) :
    ∃ a c : ℝ, ∀ x, Q.eval x = Q.leadingCoeff * ((x-a)^2+c) := by
  let u := Q.leadingCoeff
  let v := Q.coeff 1
  let w := Q.coeff 0
  have nonzero : u ≠ 0 := leadingCoeff_ne_zero.mpr (by intro zero; simp [zero] at degree)
  let a := -v/(2*u)
  refine ⟨a,w/u-a^2,?_⟩
  intro x
  have expansion := Q.as_sum_range_C_mul_X_pow
  rw [degree] at expansion
  have quadratic : Q.eval x = w+v*x+u*x^2 := by
    have leading : Q.coeff 2 = u := by rw [← degree]; rfl
    have value := congrArg (eval x) expansion
    simpa [Finset.sum_range_succ, leading, v, w] using value
  rw [quadratic]
  change _ = u * _
  unfold a
  field_simp
  ring

def quad (a c x : ℝ) := (x-a)^2+c

theorem factor (P : ℝ[X]) (degree : P.natDegree = 4) :
    ∃ a c b d : ℝ, ∀ x, P.eval x = P.leadingCoeff * quad a c x * quad b d x := by
  obtain ⟨Q,R,first,second,product⟩ := split P degree
  obtain ⟨a,c,left⟩ := completeSquare Q first
  obtain ⟨b,d,right⟩ := completeSquare R second
  refine ⟨a,c,b,d,?_⟩
  intro x
  rw [product, leadingCoeff_mul, eval_mul, left, right]
  unfold quad
  ring

/-- Simultaneous removal of odd powers. A real repeated linear
factor is set aside before the radical is taken in part (d). -/
def EvenForm (F : ℝ → ℝ) : Prop :=
  ∃ α β γ A m n : ℝ, α - β*γ ≠ 0 ∧ A ≠ 0 ∧
    ∀ t : ℝ, γ*t+1 ≠ 0 →
      F ((α*t+β)/(γ*t+1)) = A*(1+m*t^2)*(1+n*t^2)/(γ*t+1)^4

def Repeated (F : ℝ → ℝ) : Prop :=
  ∃ k r b d : ℝ, k ≠ 0 ∧ ∀ x, F x = k*(x-r)^2*quad b d x

def discriminant (a c b d : ℝ) := ((b-a)^2-c+d)^2 + 4*(b-a)^2*c

private lemma orthogonal {α β a c : ℝ} (distinct : α ≠ β) (regular : c ≠ 0)
    (cross : (α-a)*(β-a)+c = 0) :
    quad a c β ≠ 0 ∧ ∀ t : ℝ, t+1 ≠ 0 →
      quad a c ((α*t+β)/(t+1)) =
        quad a c β * (1+(quad a c α / quad a c β)*t^2) / (t+1)^2 := by
  have constant : quad a c β ≠ 0 := by
    intro zero
    unfold quad at zero
    have product : (α-β)*(β-a) = 0 := by linear_combination cross - zero
    have same := (mul_eq_zero.mp product).resolve_left (sub_ne_zero.mpr distinct)
    exact regular (by rw [same, mul_zero, zero_add] at cross; exact cross)
  refine ⟨constant, ?_⟩
  intro t allowed
  rw [mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ constant]
  unfold quad
  field_simp
  linear_combination 2*t*cross

variable {F : ℝ → ℝ} {k a c b d : ℝ}

private lemma simultaneous (nonzero : k ≠ 0)
    (product : ∀ x, F x = k * quad a c x * quad b d x)
    (first : c ≠ 0) (second : d ≠ 0)
    (works : a = b ∨ 0 < discriminant a c b d) : EvenForm F := by
  by_cases same : a = b
  · subst b
    refine ⟨1,a,0,k*c*d,1/c,1/d,by simp,mul_ne_zero (mul_ne_zero nonzero first) second,?_⟩
    intro t _
    simp only [product, zero_mul, zero_add, one_mul, div_one, one_pow, quad]
    field_simp
    ring
  let h := b-a
  have apart : h ≠ 0 := sub_ne_zero.mpr (Ne.symm same)
  let s := (h^2-c+d)/(2*h)
  have middle : 2*h*s = h^2-c+d := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero apart)
  have positive : 0 < s^2+c := by
    have identity : discriminant a c b d = (2*h)^2*(s^2+c) := by
      change (h^2-c+d)^2 + 4*h^2*c = _
      rw [← middle]
      ring
    have available := works.resolve_left same
    rw [identity] at available
    exact pos_of_mul_pos_right available (sq_nonneg _)
  let u := √(s^2+c)
  have square : u^2 = s^2+c := sq_sqrt positive.le
  let α := a+s+u
  let β := a+s-u
  have distinct : α ≠ β := by
    have width : 0 < u := sqrt_pos.mpr positive
    unfold α β
    linarith
  have left : (α-a)*(β-a)+c = 0 := by unfold α β; linear_combination -square
  have right : (α-b)*(β-b)+d = 0 := by
    unfold α β
    unfold h at middle
    linear_combination -square - middle
  obtain ⟨regular, firstChart⟩ := orthogonal distinct first left
  obtain ⟨regular', secondChart⟩ := orthogonal distinct second right
  refine ⟨α,β,1,k*quad a c β*quad b d β,quad a c α/quad a c β,quad b d α/quad b d β,
    by simpa using sub_ne_zero.mpr distinct,mul_ne_zero (mul_ne_zero nonzero regular) regular',?_⟩
  intro t allowed
  rw [one_mul] at allowed ⊢
  rw [product,firstChart t allowed,secondChart t allowed]
  generalize t+1 = w
  ring

private lemma failed (nonzero : k ≠ 0) (product : ∀ x, F x = k * quad a c x * quad b d x)
    (failure : ¬ (EvenForm F ∨ Repeated F)) :
    c < 0 ∧ d < 0 ∧ discriminant a c b d ≤ 0 := by
  have first : c ≠ 0 := by
    rintro rfl
    exact failure (.inr ⟨k,a,b,d,nonzero,by intro x; simp [product,quad]⟩)
  have second : d ≠ 0 := by
    rintro rfl
    exact failure (.inr ⟨k,b,a,c,nonzero,by intro x; rw [product]; unfold quad; ring⟩)
  have bad : ¬ (a = b ∨ 0 < discriminant a c b d) :=
    fun works => failure (.inl (simultaneous nonzero product first second works))
  push Not at bad
  obtain ⟨different, notPositive⟩ := bad
  have square := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm different))
  have negative (u v : ℝ) (notPositive : ((b-a)^2-u+v)^2+4*(b-a)^2*u ≤ 0)
      (regular : u ≠ 0) : u < 0 := by
    rcases lt_or_gt_of_ne regular with less | greater
    · exact less
    exact False.elim (notPositive.not_gt
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (by positivity)))
  have swapped : ((b-a)^2-d+c)^2+4*(b-a)^2*d = discriminant a c b d := by
    unfold discriminant
    ring
  exact ⟨negative c d notPositive first,negative d c (swapped.trans_le notPositive) second,
    notPositive⟩

-- The only possible failure has four real roots. For a pairing
-- (p,q),(r,s), the discriminant is the product of the cross differences.
private lemma paired {p q r s : ℝ} (nonzero : k ≠ 0)
    (product : ∀ x, F x = k*(x-p)*(x-q)*(x-r)*(x-s))
    (failure : ¬ (EvenForm F ∨ Repeated F)) :
    p ≠ q ∧ r ≠ s ∧ ((p-r)*(q-s))*((p-s)*(q-r)) ≤ 0 := by
  let a := (p+q)/2
  let b := (r+s)/2
  let c := -((p-q)/2)^2
  let d := -((r-s)/2)^2
  have grouped (x) : F x = k * quad a c x * quad b d x := by
    rw [product]
    unfold quad a b c d
    ring
  obtain ⟨first, second, negative⟩ := failed nonzero grouped failure
  have identity : ((p-r)*(q-s))*((p-s)*(q-r)) = discriminant a c b d := by
    unfold discriminant a b c d
    ring
  refine ⟨?_,?_,identity.trans_le negative⟩
  · intro same
    simp [c,same] at first
  · intro same
    simp [d,same] at second

private lemma fourRoots (nonzero : k ≠ 0) (p q r s : ℝ)
    (product : ∀ x, F x = k*(x-p)*(x-q)*(x-r)*(x-s)) : EvenForm F ∨ Repeated F := by
  by_contra failure
  have regroup (x) : F x = k*(x-p)*(x-r)*(x-q)*(x-s) := by rw [product]; ring
  have reverse (x) : F x = k*(x-p)*(x-s)*(x-q)*(x-r) := by rw [product]; ring
  obtain ⟨_,_,first⟩ := paired nonzero product failure
  obtain ⟨different,apart,_⟩ := paired nonzero regroup failure
  obtain ⟨_,_,third⟩ := paired nonzero reverse failure
  -- Adding the first and third cross products gives a nonzero square.
  have positive := sq_pos_of_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr different) (sub_ne_zero.mpr apart))
  apply positive.not_ge
  calc
    _ = ((p-r)*(q-s))*((p-s)*(q-r)) + ((p-q)*(s-r))*((p-r)*(s-q)) := by ring
    _ ≤ 0 := add_nonpos first third

theorem reduce (nonzero : k ≠ 0) (product : ∀ x, F x = k * quad a c x * quad b d x) :
    EvenForm F ∨ Repeated F := by
  by_contra failure
  obtain ⟨first, second, _⟩ := failed nonzero product failure
  have roots (a c x : ℝ) (negative : c < 0) :
      quad a c x = (x-(a+√(-c)))*(x-(a-√(-c))) := by
    unfold quad
    linear_combination sq_sqrt (neg_nonneg.mpr negative.le)
  apply failure
  apply fourRoots nonzero (a+√(-c)) (a-√(-c)) (b+√(-d)) (b-√(-d))
  intro x
  rw [product, roots _ _ _ first, roots _ _ _ second]
  ring

end QuarticReduction

open QuarticReduction

-- PDF 348:4–9. Retain the leading coefficient, display the monic
-- factors and distinguish a repeated linear factor before normalizing.
theorem p348_l04_corrected (P : ℝ[X]) (degree : P.natDegree = 4) :
    (∃ p q r s : ℝ, ∀ x, P.eval x =
      P.leadingCoeff*(x^2+p*x+q)*(x^2+r*x+s)) ∧
    (EvenForm (fun x => P.eval x) ∨ Repeated (fun x => P.eval x)) := by
  obtain ⟨a,c,b,d,product⟩ := QuarticReduction.factor P degree
  have nonzero : P.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (by intro zero; simp [zero] at degree)
  refine ⟨⟨-2*a,a^2+c,-2*b,b^2+d,?_⟩, reduce nonzero product⟩
  intro x
  rw [product]
  unfold quad
  ring

abbrev QuarticEvenReduction := @p348_l04_corrected

end
end Zorich.MathematicalAnalysis1.Chapter05
