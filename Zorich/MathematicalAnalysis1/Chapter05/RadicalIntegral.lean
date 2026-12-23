import Zorich.MathematicalAnalysis1.Chapter05.ReductionProblems
import Zorich.MathematicalAnalysis1.Chapter05.RationalIntegral

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Polynomial Real Set

namespace RadicalIntegral

def trinomial (a b c x : ℝ) := a*x^2 + b*x + c

/-- Reduction to the three families of PDF 347:24–42 and rational
functions already integrated in Proposition 2. Only affine combinations,
restriction to the chosen domain and the reciprocal change of variable
below are used to combine these integrands. -/
inductive Reduced : Set ℝ → (ℝ → ℝ) → Prop where
  | rational {S : Set ℝ} (P Q : ℝ[X]) (nonzero : Q ≠ 0) (away : ∀ x ∈ S, Q.eval x ≠ 0) :
      Reduced S (fun x => P.eval x / Q.eval x)
  | polynomial {S : Set ℝ} {a b c : ℝ} (P : ℝ[X]) (positive : ∀ x ∈ S, 0 < trinomial a b c x) :
      Reduced S (fun x => P.eval x / √(trinomial a b c x))
  | linear {S : Set ℝ} {a b c : ℝ} (r : ℝ) (k : ℕ) (order : 0 < k)
      (positive : ∀ x ∈ S, 0 < trinomial a b c x) (away : ∀ x ∈ S, x-r ≠ 0) :
      Reduced S (fun x => 1 / ((x-r)^k * √(trinomial a b c x)))
  | quadratic {S : Set ℝ} {a b c : ℝ} (A B p : ℝ) (m : ℕ) (order : 0 < m)
      (positive : ∀ x ∈ S, 0 < trinomial a b c x) (away : ∀ x ∈ S, x^2+p*x+a ≠ 0) :
      Reduced S (fun x => (A*x+B) / ((x^2+p*x+a)^m * √(trinomial a b c x)))
  | add {S f g} : Reduced S f → Reduced S g → Reduced S (fun x => f x + g x)
  | scale {S f} (v : ℝ) : Reduced S f → Reduced S (fun x => v * f x)
  | congr {S f g} : Reduced S f → (∀ x ∈ S, g x = f x) → Reduced S g
  | inverse {S T f} {r s : ℝ} (scale : 0 < s) (away : ∀ x ∈ S, x-r ≠ 0)
      (image : ∀ x ∈ S, s/(x-r) ∈ T) (base : Reduced T f) :
      Reduced S (fun x => f (s/(x-r)) * (-s/(x-r)^2))

variable {S T : Set ℝ} {a b c r s : ℝ}

-- The derivative of the reciprocal substitution used by the last rule.
theorem inverseRate {f F : ℝ → ℝ} {x : ℝ} (away : x-r ≠ 0)
    (rate : HasDerivAt F (f (s/(x-r))) (s/(x-r))) :
    HasDerivAt (fun u => F (s/(u-r))) (f (s/(x-r)) * (-s/(x-r)^2)) x := by
  have changeVariable : HasDerivAt (fun u => s/(u-r)) (-s/(x-r)^2) x := by
    convert! (hasDerivAt_const x s).div ((hasDerivAt_id' x).sub_const r) away using 1
    ring
  exact rate.comp x changeVariable

private lemma finiteSum {ι : Type*} (indices : Finset ι) (f : ι → ℝ → ℝ)
    (terms : ∀ i ∈ indices, Reduced S (f i)) :
    Reduced S (fun x => ∑ i ∈ indices, f i x) := by
  classical
  induction indices using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Reduced.rational (S := S) 0 1 one_ne_zero (by simp)).congr (by simp)
  | @insert i indices outside previous =>
    simp only [Finset.sum_insert outside]
    exact (terms i (Finset.mem_insert_self _ _)).add
      (previous fun j member => terms j (Finset.mem_insert_of_mem member))

-- Repeated division by a single quadratic gives affine numerators.
-- Here the constant term a agrees with the leading radical coefficient.
private lemma singleQuadratic (P : ℝ[X]) (p : ℝ) (m : ℕ)
    (positive : ∀ x ∈ S, 0 < trinomial a b c x)
    (away : ∀ x ∈ S, x^2+p*x+a ≠ 0) :
    Reduced S (fun x => P.eval x / (x^2+p*x+a)^m / √(trinomial a b c x)) := by
  let g : ℝ[X] := X^2 + C p * X + C a
  have monic : g.Monic := by
    unfold g
    rw [add_assoc]
    exact monic_X_pow_add degree_linear_lt
  have degree : g.degree = 2 := by
    simpa [g] using (degree_quadratic (b := p) (c := a) (one_ne_zero : (1:ℝ) ≠ 0))
  have value (x) : g.eval x = x^2+p*x+a := by simp [g]
  obtain ⟨q, R, proper, expression⟩ :=
    eq_quo_mul_pow_add_sum_rem_mul_pow P monic m
  let term := fun (i : Fin m) (x : ℝ) =>
    (R i).eval x / (g.eval x)^(m-i.val) / √(trinomial a b c x)
  have factors (i : Fin m) : Reduced S (term i) := by
    have small : (R i).degree ≤ 1 := by
      by_cases zero : R i = 0
      · simp [zero]
      have bound := proper i
      rw [degree] at bound
      have strict : (R i).natDegree < (2:ℕ) := (natDegree_lt_iff_degree_lt zero).mpr bound
      exact degree_le_of_natDegree_le (show (R i).natDegree ≤ (1:ℕ) from Nat.le_of_lt_succ strict)
    apply (Reduced.quadratic ((R i).coeff 1) ((R i).coeff 0) p (m-i.val)
      (Nat.sub_pos_of_lt i.isLt) positive away).congr
    intro x _
    have affine := congrArg (eval x) (eq_X_add_C_of_degree_le_one small)
    rw [eval_add, eval_mul, eval_X, eval_C, eval_C] at affine
    unfold term
    rw [affine, value, ← div_mul_eq_div_div]
  apply ((Reduced.polynomial q positive).add
    (finiteSum Finset.univ term (fun i _ => factors i))).congr
  intro x member
  have regular : g.eval x ≠ 0 := by rw [value]; exact away x member
  have split : P.eval x / (g.eval x)^m =
      q.eval x + ∑ i, (R i).eval x / (g.eval x)^(m-i.val) := by
    rw [expression, eval_add, eval_mul, eval_pow, eval_finsetSum, add_div,
      mul_div_cancel_right₀ _ (pow_ne_zero _ regular), Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul, eval_pow, div_eq_div_iff (pow_ne_zero _ regular)
      (pow_ne_zero _ regular), mul_assoc, ← pow_add, Nat.add_sub_of_le i.isLt.le]
  rw [← value, split, add_div, Finset.sum_div]

-- Choose the sign once on each interval not containing the center.
private lemma side (interval : S.OrdConnected) (avoid : r ∉ S) :
    ∃ σ : ℝ, σ^2 = 1 ∧ ∀ x ∈ S, 0 < σ*(x-r) := by
  by_cases right : ∀ x ∈ S, r < x
  · exact ⟨1, by norm_num, fun x h => by simpa using sub_pos.mpr (right x h)⟩
  push Not at right
  obtain ⟨y, member, left⟩ := right
  refine ⟨-1, by norm_num, ?_⟩
  intro x hx
  have below : x < r := lt_of_not_ge fun above => avoid (interval.out member hx ⟨left, above⟩)
  linarith

-- After t = s/(x-r), the derivative is -t²/s. The transformed
-- numerator has degree at most 2m−1, including the case m = 1.
private lemma inverseCancel (n : ℕ) {σ t u v w : ℝ}
    (scale : 0 < s) (direction : 0 < σ*t) (width : 0 < u)
    (pole : v ≠ 0) (height : 0 < w) (y : ℝ) :
    (-σ*s/u^(n+1) * (t*y) * t^(2*n)) / (t^2*v/u)^(n+1) /
      (σ*t*w) * (-t^2/s) = y / v^(n+1) / w := by
  have sign := left_ne_zero_of_mul direction.ne'
  have parameter := right_ne_zero_of_mul direction.ne'
  rw [div_pow, mul_pow, ← pow_mul, Nat.mul_add, Nat.mul_one, pow_add]
  field_simp
  ring

-- The last denominator in Problem 3(d) prints the same a as the
-- radicand. Invert about r and choose s² = H(r)g(r) for this pole.
-- Then the new leading coefficient and the new constant both equal H(r).
private lemma anyQuadratic (A B p q : ℝ) (n : ℕ)
    (interval : S.OrdConnected) (avoid : r ∉ S) (center : 0 < trinomial a b c r)
    (positive : ∀ x ∈ S, 0 < trinomial a b c x)
    (regular : ∀ x, x^2+p*x+q ≠ 0) :
    Reduced S (fun x => (A*x+B)/(x^2+p*x+q)^(n+1) / √(trinomial a b c x)) := by
  let h := trinomial a b c r
  let u := r^2+p*r+q
  have width : 0 < u := by
    have shifted := (p336_l15 0 0 p q r 1 regular).1
    unfold u
    nlinarith [sq_nonneg (r+p/2)]
  let s := √(h*u)
  have scale : 0 < s := sqrt_pos.mpr (mul_pos center width)
  have chosen : s^2 = h*u := sq_sqrt (mul_pos center width).le
  let t := fun x => s/(x-r)
  let β := (2*a*r+b)*s
  let γ := a*s^2
  let α := (2*r+p)*s/u
  have away (x) (member : x ∈ S) : x-r ≠ 0 := sub_ne_zero.mpr (by
    intro same
    exact avoid (same ▸ member))
  have invert (x) (member : x ∈ S) : t x * (x-r) = s := div_mul_cancel₀ _ (away x member)
  obtain ⟨σ, sign, sideOf⟩ := side interval avoid
  have direction (x) (member : x ∈ S) : 0 < σ*t x := by
    have rate := mul_pos (sideOf x member) scale
    have nonzero := away x member
    apply pos_of_mul_pos_left _ (sq_nonneg (x-r))
    convert! rate using 1
    unfold t
    field_simp
  have radicand (x) (member : x ∈ S) :
      trinomial h β γ (t x) = (t x)^2 * trinomial a b c x := by
    unfold β γ h trinomial
    rw [← invert x member]
    ring
  have pole (x) (member : x ∈ S) :
      (t x)^2 + α*t x + h = (t x)^2 * (x^2+p*x+q) / u := by
    unfold α
    field_simp
    rw [mul_comm u h, ← chosen]
    unfold u
    rw [← invert x member]
    ring
  have parameter (x) (member : x ∈ S) := right_ne_zero_of_mul (direction x member).ne'
  have above (y) (hy : y ∈ t '' S) : 0 < trinomial h β γ y := by
    obtain ⟨x, member, rfl⟩ := hy
    rw [radicand x member]
    exact mul_pos (sq_pos_of_ne_zero (parameter x member)) (positive x member)
  have noPole (y) (hy : y ∈ t '' S) : y^2+α*y+h ≠ 0 := by
    obtain ⟨x, member, rfl⟩ := hy
    rw [pole x member]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (parameter x member)) (regular x)) width.ne'
  let P : ℝ[X] := C (-σ*s/u^(n+1)) * (C (A*r+B)*X + C (A*s)) * X^(2*n)
  have transformed := singleQuadratic P α (n+1) above noPole
  apply (Reduced.inverse scale away (fun x hx => mem_image_of_mem t hx) transformed).congr
  intro x member
  have root : √(trinomial h β γ (t x)) = σ*t x*√(trinomial a b c x) := by
    rw [radicand x member, show (t x)^2 = (σ*t x)^2 by rw [mul_pow, sign, one_mul],
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (direction x member).le]
  have top : (A*r+B)*t x + A*s = t x*(A*x+B) := by rw [← invert x member]; ring
  have rate : -s/(x-r)^2 = -(t x)^2/s := by
    have nonzero := away x member
    unfold t
    field_simp
  change _ = P.eval (t x) / ((t x)^2+α*t x+h)^(n+1) /
    √(trinomial h β γ (t x)) * (-s/(x-r)^2)
  simp only [P, eval_mul, eval_pow, eval_add, eval_C, eval_X]
  rw [top, rate, root, pole x member]
  exact (inverseCancel n scale (direction x member) width (regular x)
    (sqrt_pos.mpr (positive x member)) (A*x+B)).symm

-- Split the coefficient of the reciprocal radical by (5.173).
private lemma radicalFraction (P Q : ℝ[X]) (nonzero : Q ≠ 0)
    (interval : S.OrdConnected) (avoid : r ∉ S) (center : 0 < trinomial a b c r)
    (positive : ∀ x ∈ S, 0 < trinomial a b c x) (away : ∀ x ∈ S, Q.eval x ≠ 0) :
    Reduced S (fun x => P.eval x / Q.eval x / √(trinomial a b c x)) := by
  let F := RealFractions.factor Q nonzero
  obtain ⟨_, R, _, expansion, shapes, _⟩ := p335_l35 P Q nonzero
  let term := fun (g : ℝ[X]) (j : Fin (F.order g)) (x : ℝ) =>
    (R g j).eval x / g.eval x^(F.order g-j.val) / √(trinomial a b c x)
  have terms (g : ℝ[X]) (member : g ∈ F.bases) (j : Fin (F.order g)) :
      Reduced S (term g j) := by
    have order := Nat.sub_pos_of_lt j.isLt
    rcases shapes g member with ⟨linear, constant⟩ | ⟨quadratic, noRoots, affine⟩
    · have regular (x) (inside : x ∈ S) : x - (-g.coeff 0) ≠ 0 := by
        have factor : g ∣ Q :=
          ((Polynomial.mem_normalizedFactors_iff nonzero).mp
            (Multiset.mem_toFinset.mp member)).2.2
        have value := congrArg (eval x) linear
        rw [eval_sub, eval_X, eval_C] at value
        rw [← value]
        obtain ⟨B, product⟩ := factor
        have safe := away x inside
        rw [product, eval_mul] at safe
        exact left_ne_zero_of_mul safe
      apply ((Reduced.linear _ _ order positive regular).scale ((R g j).coeff 0)).congr
      intro x _
      have top := congrArg (eval x) (constant j)
      have bottom := congrArg (eval x) linear
      rw [eval_C] at top
      rw [eval_sub, eval_X, eval_C] at bottom
      unfold term
      rw [top, bottom, ← div_mul_eq_div_div, mul_one_div]
    have value (x) : g.eval x = x^2 + g.coeff 1*x + g.coeff 0 := by
      have identity := congrArg (eval x) quadratic
      simpa only [eval_add, eval_mul, eval_pow, eval_X, eval_C] using identity
    have regular (x) : x^2 + g.coeff 1*x + g.coeff 0 ≠ 0 := by
      rw [← value]
      exact noRoots x
    let n := F.order g - j.val - 1
    have exponent : F.order g - j.val = n+1 := by unfold n; omega
    apply (anyQuadratic ((R g j).coeff 1) ((R g j).coeff 0)
      (g.coeff 1) (g.coeff 0) n interval avoid center positive regular).congr
    intro x _
    have top := congrArg (eval x) (affine j)
    rw [eval_add, eval_mul, eval_C, eval_C, eval_X] at top
    unfold term
    rw [top, value, exponent]
  have all := finiteSum F.bases (fun g x => ∑ j, term g j x)
    (fun g member => finiteSum Finset.univ (term g) (fun j _ => terms g member j))
  apply ((Reduced.polynomial (P / Q) positive).add all).congr
  intro x inside
  rw [expansion x (away x inside), add_div]
  simp only [Finset.sum_div, term, F]

-- On y² = H(x), multiplication by y interchanges the coefficient
-- groups, introducing a factor H in the old odd group.
private lemma groupRadical (P : PlanePolynomial) (H : ℝ[X]) :
    ∃ A B : ℝ[X], ∀ x y : ℝ, y^2 = H.eval x →
      planeValue x y P = A.eval x + y*B.eval x := by
  induction P using MvPolynomial.induction_on with
  | C v => exact ⟨C v, 0, by simp [planeValue]⟩
  | add P Q first second =>
    obtain ⟨A, B, left⟩ := first
    obtain ⟨C, D, right⟩ := second
    refine ⟨A+C, B+D, ?_⟩
    intro x y square
    rw [map_add, left _ _ square, right _ _ square, eval_add, eval_add]
    ring
  | mul_X P axis previous =>
    obtain ⟨A, B, identity⟩ := previous
    cases axis with
    | false =>
      refine ⟨H*B, A, ?_⟩
      intro x y square
      rw [map_mul, identity _ _ square, eval_mul, ← square]
      simp [planeValue]
      ring
    | true =>
      refine ⟨A*X, B*X, ?_⟩
      intro x y square
      rw [map_mul, identity _ _ square, eval_mul, eval_mul, eval_X]
      simp [planeValue]
      ring

private lemma denominatorNonzero {Q : ℝ[X]} (inhabited : S.Nonempty)
    (away : ∀ x ∈ S, Q.eval x ≠ 0) : Q ≠ 0 := by
  obtain ⟨x, member⟩ := inhabited
  intro zero
  exact away x member (by rw [zero, eval_zero])

-- If the conjugate denominator vanishes identically, division by
-- that norm would discard the whole branch. Instead C = √H D and
-- the original denominator is 2C. Express the quotient rationally.
private lemma squareBranch (A B U V : ℝ[X]) (inhabited : S.Nonempty)
    (positive : ∀ x ∈ S, 0 < trinomial a b c x)
    (away : ∀ x ∈ S, U.eval x + √(trinomial a b c x)*V.eval x ≠ 0)
    (zero : ∀ x ∈ S, (U.eval x)^2 - trinomial a b c x*(V.eval x)^2 = 0) :
    Reduced S (fun x => (A.eval x + √(trinomial a b c x)*B.eval x) /
      (U.eval x + √(trinomial a b c x)*V.eval x)) := by
  have branch (x) (member : x ∈ S) : U.eval x = √(trinomial a b c x)*V.eval x := by
    have product : (U.eval x + √(trinomial a b c x)*V.eval x) *
        (U.eval x - √(trinomial a b c x)*V.eval x) = 0 := by
      rw [← sq_sub_sq, mul_pow, sq_sqrt (positive x member).le, zero x member]
    exact sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left (away x member))
  have safe (x) (member : x ∈ S) : ((2:ℝ[X])*U*V).eval x ≠ 0 := by
    have first : U.eval x ≠ 0 := by
      intro vanish
      apply away x member
      rw [← branch x member, vanish, add_zero]
    have second := right_ne_zero_of_mul (show √(trinomial a b c x)*V.eval x ≠ 0 by
      rwa [← branch x member])
    simpa only [eval_mul, eval_ofNat] using mul_ne_zero (mul_ne_zero two_ne_zero first) second
  apply (Reduced.rational (A*V+B*U) _ (denominatorNonzero inhabited safe) safe).congr
  intro x member
  rw [div_eq_div_iff (away x member) (safe x member)]
  simp only [eval_mul, eval_add, eval_ofNat]
  rw [branch x member]
  ring

-- All exceptional points are roots of an explicit nonzero polynomial
-- or the one additional center of inversion.
private lemma reduceGrouped (A B U V H : ℝ[X]) (value : ∀ x, H.eval x = trinomial a b c x)
    (center : 0 < trinomial a b c r) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ S : Set ℝ, S.OrdConnected → S.Nonempty → Disjoint S E →
      (∀ x ∈ S, 0 ≤ trinomial a b c x) →
      (∀ x ∈ S, U.eval x + √(trinomial a b c x)*V.eval x ≠ 0) →
      Reduced S (fun x => (A.eval x + √(trinomial a b c x)*B.eval x) /
        (U.eval x + √(trinomial a b c x)*V.eval x)) := by
  let N := U^2 - H*V^2
  let E := if N = 0 then ∅ else {x | IsRoot N x}
  have finite : E.Finite := by
    unfold E
    split
    · exact finite_empty
    · exact finite_setOf_isRoot (by assumption)
  have nonzero : H ≠ 0 := by
    intro zero
    rw [← value, zero, eval_zero] at center
    exact lt_irrefl _ center
  refine ⟨insert r ({x | IsRoot H x} ∪ E),
    ((finite_setOf_isRoot nonzero).union finite).insert _, ?_⟩
  intro S interval inhabited disjoint nonnegative away
  have missing (x) (member : x ∈ S) := disjoint_left.mp disjoint member
  have avoid : r ∉ S := fun member => missing r member (mem_insert _ _)
  have positive (x) (member : x ∈ S) : 0 < trinomial a b c x := by
    apply (nonnegative x member).lt_of_ne
    intro zero
    apply missing x member
    exact mem_insert_of_mem r (Or.inl (show H.eval x = 0 by rw [value, ← zero]))
  have normValue (x) : N.eval x = (U.eval x)^2 - trinomial a b c x*(V.eval x)^2 := by
    simp only [N, eval_sub, eval_mul, eval_pow, value]
  by_cases zero : N = 0
  · exact squareBranch A B U V inhabited positive away fun x _ => by
      rw [← normValue, zero, eval_zero]
  have safe (x) (member : x ∈ S) : N.eval x ≠ 0 := by
    intro root
    apply missing x member
    exact mem_insert_of_mem r (Or.inr (show x ∈ E by rw [show E = _ from if_neg zero]; exact root))
  have rational := Reduced.rational (A*U-H*B*V) N zero safe
  have radical := radicalFraction (H*(B*U-A*V)) N zero interval avoid center positive safe
  apply (rational.add radical).congr
  intro x member
  simp only [eval_sub, eval_mul, normValue, value]
  exact exercise_5_7_5_e (positive x member) (by rw [← normValue]; exact safe x member)

-- The reduction rules transfer primitives. The rational case has
-- already been solved in Proposition 2, leaving just the three families.
def HasPrimitive (S : Set ℝ) (f : ℝ → ℝ) := ∃ F : ℝ → ℝ, ∀ x ∈ S, HasDerivAt F (f x) x

theorem Reduced.integrate
    (polynomial : ∀ {T : Set ℝ} {a b c : ℝ} (P : ℝ[X]), (∀ x ∈ T, 0 < trinomial a b c x) →
      HasPrimitive T (fun x => P.eval x / √(trinomial a b c x)))
    (linear : ∀ {T : Set ℝ} {a b c : ℝ} (r : ℝ) (k : ℕ), 0 < k →
      (∀ x ∈ T, 0 < trinomial a b c x) → (∀ x ∈ T, x-r ≠ 0) →
      HasPrimitive T (fun x => 1 / ((x-r)^k * √(trinomial a b c x))))
    (quadratic : ∀ {T : Set ℝ} {a b c : ℝ} (A B p : ℝ) (m : ℕ), 0 < m →
      (∀ x ∈ T, 0 < trinomial a b c x) → (∀ x ∈ T, x^2+p*x+a ≠ 0) →
      HasPrimitive T (fun x => (A*x+B) / ((x^2+p*x+a)^m * √(trinomial a b c x))))
    {f : ℝ → ℝ} (reduced : Reduced S f) : HasPrimitive S f := by
  induction reduced with
  | rational P Q nonzero away =>
    obtain ⟨_, A, L, _, rate, _⟩ := proposition_5_7_2 P Q nonzero
    exact ⟨_, fun x member => rate x (away x member)⟩
  | polynomial P positive => exact polynomial P positive
  | linear r k order positive away => exact linear r k order positive away
  | quadratic A B p m order positive away => exact quadratic A B p m order positive away
  | add _ _ first second =>
    obtain ⟨F, left⟩ := first
    obtain ⟨G, right⟩ := second
    exact ⟨fun x => F x + G x, fun x member => (left x member).add (right x member)⟩
  | scale v _ base =>
    obtain ⟨F, rate⟩ := base
    exact ⟨fun x => v * F x, fun x member => (rate x member).const_mul v⟩
  | congr _ same base =>
    obtain ⟨F, rate⟩ := base
    exact ⟨F, fun x member => by rw [same x member]; exact rate x member⟩
  | inverse _ away image _ base =>
    obtain ⟨F, rate⟩ := base
    exact ⟨_, fun x member => inverseRate (away x member) (rate _ (image x member))⟩

end RadicalIntegral

open RadicalIntegral

-- 347:24-42 exercise QuadraticRadicalReduction | Formula (5.193) on the real intervals cut by finitely many branch and substitution points.
theorem exercise_5_7_3_d (P Q : PlanePolynomial) (a b c : ℝ) :
    ∃ E : Set ℝ, E.Finite ∧ ∀ S : Set ℝ, S.OrdConnected → S.Nonempty → Disjoint S E →
      (∀ x ∈ S, 0 ≤ trinomial a b c x) →
      (∀ x ∈ S, planeValue x (√(trinomial a b c x)) Q ≠ 0) →
      Reduced S (fun x => planeValue x (√(trinomial a b c x)) P /
        planeValue x (√(trinomial a b c x)) Q) := by
  let H := C a * X^2 + C b * X + C c
  have value (x) : H.eval x = trinomial a b c x := by simp [H, trinomial]
  obtain ⟨A, B, top⟩ := groupRadical P H
  obtain ⟨U, V, bottom⟩ := groupRadical Q H
  have square (x) (nonnegative : 0 ≤ trinomial a b c x) :
      √(trinomial a b c x) ^ 2 = H.eval x := by rw [value, sq_sqrt nonnegative]
  by_cases existsCenter : ∃ r, 0 < trinomial a b c r
  · obtain ⟨r, center⟩ := existsCenter
    obtain ⟨E, finite, reduce⟩ := reduceGrouped A B U V H value center
    refine ⟨E, finite, ?_⟩
    intro S interval inhabited separate nonnegative original
    have away (x) (member : x ∈ S) : U.eval x + √(trinomial a b c x)*V.eval x ≠ 0 := by
      rw [← bottom x _ (square _ (nonnegative x member))]
      exact original x member
    apply (reduce S interval inhabited separate nonnegative away).congr
    intro x member
    rw [top x _ (square _ (nonnegative x member)), bottom x _ (square _ (nonnegative x member))]
  -- If the radicand is nowhere positive, its radical is zero on
  -- the whole real domain, including an identically zero polynomial.
  push Not at existsCenter
  refine ⟨∅, finite_empty, ?_⟩
  intro S _ inhabited _ nonnegative original
  have vanish (x) (member : x ∈ S) : √(trinomial a b c x) = 0 := by
    rw [le_antisymm (existsCenter x) (nonnegative x member), sqrt_zero]
  have away (x) (member : x ∈ S) : U.eval x ≠ 0 := by
    have safe := original x member
    rwa [bottom x _ (square _ (nonnegative x member)), vanish x member, zero_mul, add_zero] at safe
  apply (Reduced.rational A U (denominatorNonzero inhabited away) away).congr
  intro x member
  rw [top x _ (square _ (nonnegative x member)), bottom x _ (square _ (nonnegative x member)),
    vanish x member, zero_mul, zero_mul, add_zero, add_zero]

abbrev QuadraticRadicalReduction := @exercise_5_7_3_d

end
end Zorich.MathematicalAnalysis1.Chapter05
