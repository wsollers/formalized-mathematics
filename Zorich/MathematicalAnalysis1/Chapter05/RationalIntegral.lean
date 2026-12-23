import Zorich.MathematicalAnalysis1.Chapter05.RealFractions
import Zorich.MathematicalAnalysis1.Chapter05.RationalPrimitives

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Polynomial Real Set Topology

namespace RealFractions

/-- The nonrational terms of the primitive are real linear combinations
of logarithms and arctangents of the indicated arguments. -/
inductive LogArctan (S : Set ℝ) : (ℝ → ℝ) → Prop where
  | zero : LogArctan S (fun _ => 0)
  | logarithm (g : ℝ[X]) (away : ∀ x ∈ S, g.eval x ≠ 0) : LogArctan S (fun x => log |g.eval x|)
  | angle (t a : ℝ) (positive : 0 < a) : LogArctan S (fun x => arctan ((x+t)/a))
  | add {F G} : LogArctan S F → LogArctan S G → LogArctan S (fun x => F x + G x)
  | scale (b : ℝ) {F} : LogArctan S F → LogArctan S (fun x => b * F x)

/-- Place the rational terms over D before canceling any common factors. -/
def Form (S : Set ℝ) (D : ℝ[X]) (F : ℝ → ℝ) : Prop :=
  ∃ (A : ℝ[X]) (L : ℝ → ℝ), LogArctan S L ∧
    ∀ x, D.eval x ≠ 0 → F x = A.eval x / D.eval x + L x

namespace Form

variable {S : Set ℝ} {D g : ℝ[X]} {F G : ℝ → ℝ}

private lemma congr (form : Form S D F) (same : ∀ x, D.eval x ≠ 0 → G x = F x) :
    Form S D G := by
  obtain ⟨A, L, kind, equation⟩ := form
  exact ⟨A, L, kind, fun x away => (same x away).trans (equation x away)⟩

private lemma elementary (kind : LogArctan S F) : Form S D F :=
  ⟨0, F, kind, by simp⟩

private lemma rational (A : ℝ[X]) (divides : g ∣ D) :
    Form S D (fun x => A.eval x / g.eval x) := by
  obtain ⟨B, rfl⟩ := divides
  refine ⟨A*B, _, LogArctan.zero, ?_⟩
  intro x away
  rw [eval_mul] at away
  rw [eval_mul, eval_mul, add_zero, mul_div_mul_right _ _ (right_ne_zero_of_mul away)]

private lemma polynomial (A D : ℝ[X]) : Form S D (fun x => A.eval x) :=
  ⟨A*D, _, LogArctan.zero, fun x away => by rw [eval_mul, mul_div_cancel_right₀ _ away, add_zero]⟩

private lemma add (first : Form S D F) (second : Form S D G) :
    Form S D (fun x => F x + G x) := by
  obtain ⟨A, L, left, h⟩ := first
  obtain ⟨B, M, right, k⟩ := second
  refine ⟨A+B, _, left.add right, ?_⟩
  intro x away
  dsimp only
  rw [h x away, k x away, eval_add, add_div]
  ring

private lemma scale (b : ℝ) (form : Form S D F) : Form S D (fun x => b * F x) := by
  obtain ⟨A, L, kind, h⟩ := form
  refine ⟨C b*A, _, kind.scale b, ?_⟩
  intro x away
  dsimp only
  rw [h x away, eval_mul, eval_C]
  ring

private lemma divide (b : ℝ) (form : Form S D F) : Form S D (fun x => F x / b) :=
  (form.scale b⁻¹).congr fun x _ => by ring

private lemma finiteSum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (forms : ∀ i ∈ s, Form S D (f i)) :
    Form S D (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (elementary (S := S) (D := D) LogArctan.zero)
  | @insert i s outside previous =>
    simp only [Finset.sum_insert outside]
    exact (forms i (Finset.mem_insert_self _ _)).add
      (previous (fun j member => forms j (Finset.mem_insert_of_mem member)))

end Form

private def Primitive (D : ℝ[X]) (S : Set ℝ) (f : ℝ → ℝ) :=
  ∃ F : ℝ → ℝ, Form S D F ∧ ∀ x ∈ S, HasDerivAt F (f x) x

namespace Primitive

variable {D : ℝ[X]} {S : Set ℝ} {f g : ℝ → ℝ}

private lemma add (first : Primitive D S f) (second : Primitive D S g) :
    Primitive D S (fun x => f x + g x) := by
  obtain ⟨F, form, rate⟩ := first
  obtain ⟨G, kind, speed⟩ := second
  exact ⟨_, form.add kind, fun x member => (rate x member).add (speed x member)⟩

private lemma finiteSum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (primitives : ∀ i ∈ s, Primitive D S (f i)) :
    Primitive D S (fun x => ∑ i ∈ s, f i x) := by
  classical
  choose! F form rate using primitives
  exact ⟨_, Form.finiteSum s F form,
    fun x member => HasDerivAt.fun_sum fun i hi => rate i hi x member⟩

private lemma polynomial (P D : ℝ[X]) (S : Set ℝ) :
    Primitive D S (fun x => P.eval x) := by
  let A := ∑ i ∈ Finset.range (P.natDegree+1), C (P.coeff i / (i+1:ℝ)) * X^(i+1)
  have coefficients (x : ℝ) : P.eval x =
      ∑ i ∈ Finset.range (P.natDegree+1), P.coeff i * x^i := by
    have identity := congrArg (eval x) P.as_sum_range_C_mul_X_pow
    simpa only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using identity
  refine ⟨_, Form.polynomial A D, ?_⟩
  intro x _
  dsimp only
  rw [coefficients]
  convert! example_5_7_3 P.coeff P.natDegree x using 1
  ext y
  simp only [A, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact Finset.sum_congr rfl fun i _ => by ring

end Primitive

-- The logarithm at exponent one and the rational primitive at all
-- higher exponents occur for both the linear pole and the odd numerator
-- after a quadratic has been translated.
private def powerPrimitive (k : ℕ) (u : ℝ) : ℝ :=
  match k with
  | 0 => log |u|
  | n+1 => -1 / ((n+1:ℝ)*u^(n+1))

private lemma powerForm {S : Set ℝ} {D g : ℝ[X]} {k : ℕ} (divides : g^k ∣ D)
    (away : ∀ x ∈ S, g.eval x ≠ 0) :
    Form S D (fun x => powerPrimitive k (g.eval x)) := by
  cases k with
  | zero => exact Form.elementary (LogArctan.logarithm g away)
  | succ n =>
    apply (Form.rational (C (-1 / (n+1:ℝ))) divides).congr
    intro x _
    rw [powerPrimitive, eval_C, eval_pow, div_mul_eq_div_div]

-- I₁ starts with the arctangent in (5.178). The recursive step is (5.177).
private def reciprocal (a : ℝ) : ℕ → ℝ → ℝ
  | 0, u => arctan (u/a) / a
  | n+1, u => (u/(u^2+a^2)^(n+1) + (2*(n+1:ℝ)-1) * reciprocal a n u) /
      (2*(n+1:ℝ)*a^2)

private lemma reciprocalRate (u : ℝ) {a : ℝ} (positive : 0 < a) (k : ℕ) :
    HasDerivAt (reciprocal a k) (1/(u^2+a^2)^(k+1)) u := by
  induction k with
  | zero => simpa [reciprocal] using p336_l82 positive.ne' u
  | succ n previous =>
    have step := p336_l51 (Nat.succ_pos n) positive.ne' previous
    push_cast at step
    exact step

private lemma reciprocalForm {S : Set ℝ} {D g : ℝ[X]} {a t : ℝ} (positive : 0 < a)
    (square : ∀ x, g.eval x = (x+t)^2 + a^2) (k : ℕ) (divides : g^k ∣ D) :
    Form S D (fun x => reciprocal a k (x+t)) := by
  induction k with
  | zero => exact (Form.elementary (S := S) (LogArctan.angle t a positive)).divide a
  | succ n previous =>
    have lower := previous ((pow_dvd_pow g (Nat.le_succ n)).trans divides)
    have leading : Form S D (fun x => (x+t)/((x+t)^2+a^2)^(n+1)) := by
      apply (Form.rational (X + C t) divides).congr
      intro x _
      rw [eval_add, eval_X, eval_C, eval_pow, square]
    exact (leading.add (lower.scale (2*(n+1:ℝ)-1))).divide (2*(n+1:ℝ)*a^2)

private lemma linearPrimitive {S : Set ℝ} {D g : ℝ[X]} {k : ℕ} (divides : g^k ∣ D)
    (away : ∀ x ∈ S, g.eval x ≠ 0) {a : ℝ} (linear : g = X - C a) (b : ℝ) :
    Primitive D S (fun x => b / g.eval x^(k+1)) := by
  have form : Form S D (fun x => powerPrimitive k (x-a)) := by
    apply (powerForm divides away).congr
    intro x _
    rw [linear, eval_sub, eval_X, eval_C]
  refine ⟨_, form.scale b, ?_⟩
  intro x member
  have regular : x-a ≠ 0 := by simpa [linear] using away x member
  have base : HasDerivAt (fun t => powerPrimitive k (t-a)) (1/(x-a)^(k+1)) x := by
    cases k with
    | zero => simpa [powerPrimitive] using (p336_l04 regular 0).1
    | succ n => exact (p336_l04 regular n).2
  simpa only [linear, eval_sub, eval_X, eval_C, mul_one_div] using base.const_mul b

private lemma oddRate (u : ℝ) {a : ℝ} (positive : 0 < a) (k : ℕ) :
    HasDerivAt (fun z => powerPrimitive k (z^2+a^2)/2) (u/(u^2+a^2)^(k+1)) u := by
  have away : u^2+a^2 ≠ 0 := by positivity
  cases k with
  | zero => simpa [powerPrimitive] using (p336_l36 away 0).1
  | succ n => exact (p336_l36 away n).2

private lemma quadraticPrimitive {S : Set ℝ} {D g : ℝ[X]} {k : ℕ} (divides : g^k ∣ D)
    {p q : ℝ} (quadratic : g = X^2 + C p * X + C q) (away : ∀ x, g.eval x ≠ 0)
    (b c : ℝ) : Primitive D S (fun x => (b*x+c) / g.eval x^(k+1)) := by
  let a := √(q-p^2/4)
  let t := p/2
  have expand (x) : g.eval x = x^2+p*x+q := by simp [quadratic]
  have regular (x) : x^2+p*x+q ≠ 0 := by rw [← expand]; exact away x
  have translated := p336_l15 b c p q 0 (k+1) regular
  have positive : 0 < a := sqrt_pos.mpr translated.1
  have radius : a^2 = q-p^2/4 := sq_sqrt translated.1.le
  have square (x) : g.eval x = (x+t)^2+a^2 := by rw [expand, radius]; unfold t; ring
  have odd : Form S D (fun x => powerPrimitive k ((x+t)^2+a^2)/2) := by
    apply ((powerForm divides (fun x (_ : x ∈ S) => away x)).divide 2).congr
    intro x _
    rw [square]
  have even := reciprocalForm (S := S) positive square k divides
  refine ⟨_, (odd.scale b).add (even.scale (c-b*p/2)), ?_⟩
  intro x _
  have changeVariable := (hasDerivAt_id' x).add_const t
  have first := ((oddRate (x+t) positive k).comp x changeVariable).const_mul b
  have second := ((reciprocalRate (x+t) positive k).comp x changeVariable).const_mul (c-b*p/2)
  convert! first.add second using 1
  dsimp only
  rw [expand, (p336_l15 b c p q x (k+1) regular).2, radius]
  unfold t
  ring

namespace Factors

variable {Q : ℝ[X]} (F : Factors Q)

/-- One copy of each distinct factor disappears in the rational part. -/
def lowered : ℝ[X] := ∏ g ∈ F.bases, g ^ (F.order g - 1)

lemma lowered_dvd : F.lowered ∣ Q := by
  have lower : F.lowered ∣ F.denominator := Finset.prod_dvd_prod_of_dvd _ _
    (fun g _ => pow_dvd_pow g (Nat.sub_le _ _))
  exact lower.trans ⟨C Q.leadingCoeff, by rw [mul_comm]; exact F.product.symm⟩

private lemma regularFactor {g : ℝ[X]} (divides : g ∣ Q) {x : ℝ} (away : Q.eval x ≠ 0) :
    g.eval x ≠ 0 := by
  obtain ⟨B, product⟩ := divides
  rw [product, eval_mul] at away
  exact left_ne_zero_of_mul away

private lemma termPrimitive {R : F.Numerators} (proper : F.Proper R)
    (g : ℝ[X]) (member : g ∈ F.bases) (j : Fin (F.order g)) :
    Primitive F.lowered {x | Q.eval x ≠ 0}
      (fun x => (R g j).eval x / g.eval x ^ (F.order g - j.val)) := by
  have positive := F.positive g member
  let k := F.order g - j.val - 1
  have exponent : F.order g - j.val = k + 1 := by unfold k; omega
  have divides : g^k ∣ F.lowered := by
    refine (pow_dvd_pow g (show k ≤ F.order g - 1 by unfold k; omega)).trans ?_
    exact Finset.dvd_prod_of_mem (fun h => h ^ (F.order h - 1)) member
  rw [exponent]
  rcases F.shapes proper g member with ⟨linear, constant⟩ | ⟨quadratic, regular, affine⟩
  · have factor : g ∣ Q := by
      have full : g ^ F.order g ∣ F.denominator :=
        Finset.dvd_prod_of_mem (fun h => h ^ F.order h) member
      exact ((dvd_pow_self _ positive.ne').trans full).trans
        ⟨C Q.leadingCoeff, by rw [mul_comm]; exact F.product.symm⟩
    have away (x) (hx : x ∈ {x | Q.eval x ≠ 0}) := regularFactor factor (x := x) hx
    have base := linearPrimitive divides away linear ((R g j).coeff 0)
    convert! base using 1
    ext x
    exact congrArg (fun t => t / g.eval x ^ (k+1))
      ((congrArg (eval x) (constant j)).trans eval_C)
  have base := quadraticPrimitive (S := {x | Q.eval x ≠ 0}) divides quadratic regular
    ((R g j).coeff 1) ((R g j).coeff 0)
  convert! base using 1
  ext x
  have coefficient := congrArg (eval x) (affine j)
  rw [eval_add, eval_mul, eval_X, eval_C, eval_C] at coefficient
  rw [coefficient]

private lemma assemble {P : ℝ[X]} {R : F.Numerators} (proper : F.Proper R)
    (expansion : F.Expansion P (P / Q) R) :
    ∃ (A : ℝ[X]) (L : ℝ → ℝ), LogArctan {x | Q.eval x ≠ 0} L ∧
      ∀ x, Q.eval x ≠ 0 →
        HasDerivAt (fun u => A.eval u / F.lowered.eval u + L u)
          (P.eval x / Q.eval x) x := by
  let S := {x | Q.eval x ≠ 0}
  let term := fun g (j : Fin (F.order g)) (x : ℝ) =>
    (R g j).eval x / g.eval x ^ (F.order g - j.val)
  have fractions := Primitive.finiteSum F.bases (fun g x => ∑ j, term g j x)
    (fun g member => Primitive.finiteSum Finset.univ (term g)
      (fun j _ => F.termPrimitive proper g member j))
  obtain ⟨H, ⟨A, L, form, combined⟩, rate⟩ :=
    (Primitive.polynomial (P / Q) F.lowered S).add fractions
  refine ⟨A, L, form, ?_⟩
  intro x away
  have near := F.lowered.continuous.continuousAt.eventually_ne (regularFactor F.lowered_dvd away)
  rw [expansion x away]
  exact (rate x away).congr_of_eventuallyEq
    (near.mono fun u hu => (combined u hu).symm)

end Factors

end RealFractions

open RealFractions

-- 337:6-11 proposition RationalPrimitive | Logarithms, arctangents and a single denominator with each multiplicity lowered by one.
theorem proposition_5_7_2 (P Q : ℝ[X]) (nonzero : Q ≠ 0) :
    let F := factor Q nonzero
    let D := ∏ g ∈ F.bases, g ^ (F.order g - 1)
    let domain := {x | Q.eval x ≠ 0}
    (∀ x ∈ domain, D.eval x ≠ 0) ∧
    ∃ (A : ℝ[X]) (L : ℝ → ℝ), LogArctan domain L ∧
      (∀ x ∈ domain, HasDerivAt (fun u => A.eval u / D.eval u + L u)
        (P.eval x / Q.eval x) x) ∧
      ∀ S ⊆ domain, S.OrdConnected → ∀ G : ℝ → ℝ,
        definition_5_7_1 S G (fun x => P.eval x / Q.eval x) →
        ∃ c : ℝ, ∀ x ∈ S, G x = A.eval x / D.eval x + L x + c := by
  intro F D domain
  obtain ⟨_, R, proper, expansion, _⟩ := p335_l35 P Q nonzero
  obtain ⟨A, L, form, rate⟩ := F.assemble proper expansion
  refine ⟨fun _ member => Factors.regularFactor F.lowered_dvd member, A, L, form, rate, ?_⟩
  intro S inside interval G primitive
  rcases S.eq_empty_or_nonempty with empty | ⟨a, start⟩
  · exact ⟨0, by simp [empty]⟩
  have constructed : definition_5_7_1 S (fun x => A.eval x / D.eval x + L x)
      (fun x => P.eval x / Q.eval x) :=
    fun x member => (rate x (inside member)).hasDerivWithinAt
  exact ⟨G a - (A.eval a / D.eval a + L a), fun _ member =>
    sub_eq_iff_eq_add'.mp (proposition_5_7_1 interval primitive constructed member start)⟩

abbrev RationalPrimitive := @proposition_5_7_2

end
end Zorich.MathematicalAnalysis1.Chapter05
