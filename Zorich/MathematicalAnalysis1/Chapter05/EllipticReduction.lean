import Zorich.MathematicalAnalysis1.Chapter05.QuarticRadical
import Zorich.MathematicalAnalysis1.Chapter05.BinomialDifferentials

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Polynomial Set QuarticReduction BinomialDifferentials

namespace EllipticReduction

-- PDF 348:37–46. Apply parts (e)–(h) after inserting the actual
-- radical polynomial. This also detects identically vanishing
-- denominators that can arise on a particular algebraic curve.
private lemma planeParts (H : ℝ[X]) (P : PlanePolynomial) :
    ∃ A B : ℝ[X], ∀ t y : ℝ, y^2 = H.eval t →
      planeValue t y P = A.eval t + y * B.eval t := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, by simp [planeValue]⟩
  | add P Q left right =>
    obtain ⟨A,B,first⟩ := left
    obtain ⟨D,E,second⟩ := right
    refine ⟨A+D,B+E,?_⟩
    intro t y square
    rw [map_add,first t y square,second t y square,eval_add,eval_add]
    ring
  | mul_X P axis previous =>
    obtain ⟨A,B,first⟩ := previous
    cases axis with
    | true =>
      refine ⟨A*X,B*X,?_⟩
      intro t y square
      rw [map_mul,first t y square]
      simp [planeValue]
      ring
    | false =>
      refine ⟨B*H,A,?_⟩
      intro t y square
      rw [map_mul,first t y square,eval_mul,← square]
      simp [planeValue]
      ring

private lemma parity (P : ℝ[X]) :
    ∃ E O : ℝ[X], ∀ t : ℝ, P.eval t = E.eval (t^2)+t*O.eval (t^2) := by
  induction P using Polynomial.induction_on' with
  | monomial n a =>
    rcases Nat.even_or_odd n with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · refine ⟨C a*X^j,0,?_⟩
      intro t
      rw [eval_monomial,eval_mul,eval_C,eval_pow,eval_X,eval_zero]
      ring
    refine ⟨0,C a*X^j,?_⟩
    intro t
    rw [eval_monomial,eval_mul,eval_C,eval_pow,eval_X,eval_zero]
    ring
  | add P Q left right =>
    obtain ⟨A,B,first⟩ := left
    obtain ⟨D,E,second⟩ := right
    refine ⟨A+D,B+E,?_⟩
    intro t
    rw [eval_add,first,second,eval_add,eval_add]
    ring

variable {S : Set ℝ}

/-- The finite exceptional set introduced by the two conjugations
contains only zeros of the norm of the denominator or its reflection. -/
private lemma splitOdd (H : ℝ[X]) (positive : ∀ t ∈ S, 0 < H.eval t)
    (P Q : PlanePolynomial)
    (regular : ∀ t ∈ S, planeValue t (√(H.eval t)) Q ≠ 0) :
    ∃ (T : Set ℝ) (f : ℝ → ℝ) (E O D : ℝ[X]), T.Finite ∧
      RationalIn (fun t => t) (S \ T) f ∧
      ∀ t ∈ S \ T, D.eval (t^2) ≠ 0 ∧
        planeValue t (√(H.eval t)) P / planeValue t (√(H.eval t)) Q =
          f t + (E.eval (t^2) / D.eval (t^2)) / √(H.eval t) +
            (O.eval (t^2) / D.eval (t^2)) / √(H.eval t) * t := by
  obtain ⟨A,B,top⟩ := planeParts H P
  obtain ⟨U,V,bottom⟩ := planeParts H Q
  let norm := U^2-H*V^2
  have values (t) (ht : t ∈ S) :
      planeValue t (√(H.eval t)) Q = U.eval t + √(H.eval t) * V.eval t :=
    bottom t _ (sq_sqrt (positive t ht).le)
  by_cases degenerate : norm = 0
  · -- On the original regular locus the conjugate must vanish.
    -- Thus √H = U/V there and the entire expression is rational.
    let f := fun t => planeValue t (√(H.eval t)) P / planeValue t (√(H.eval t)) Q
    refine ⟨∅,f,0,0,1,finite_empty,?_,by simp [f]⟩
    refine ⟨A*V+B*U,U*V+V*U,?_⟩
    intro t ht
    have defined := regular t ht.1
    rw [values t ht.1] at defined
    have product : (U.eval t + √(H.eval t)*V.eval t) *
        (U.eval t - √(H.eval t)*V.eval t) = 0 := by
      rw [← sq_sub_sq,mul_pow,sq_sqrt (positive t ht.1).le]
      simpa [norm] using congrArg (eval t) degenerate
    have equation := sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_left defined)
    have nonzero : V.eval t ≠ 0 := by
      intro zero
      exact defined (by rw [equation,zero]; ring)
    unfold f
    rw [top t _ (sq_sqrt (positive t ht.1).le),values t ht.1,eval_add,eval_add,eval_mul,eval_mul,
      eval_mul,eval_mul]
    rw [show U.eval t*V.eval t + V.eval t*U.eval t =
      (U.eval t+√(H.eval t)*V.eval t)*V.eval t by rw [equation]; ring,
      show A.eval t*V.eval t + B.eval t*U.eval t =
      (A.eval t+√(H.eval t)*B.eval t)*V.eval t by rw [equation]; ring]
    exact ⟨mul_ne_zero defined nonzero,mul_div_mul_right _ _ nonzero⟩
  let R := A*U-H*B*V
  let Y := H*(B*U-A*V)
  obtain ⟨M,N,first⟩ := parity Y
  obtain ⟨J,L,second⟩ := parity norm
  let D := J^2-X*L^2
  let E := M*J-X*N*L
  let O := N*J-M*L
  let T := {t | norm.IsRoot t} ∪ (fun t => -t) ⁻¹' {t | norm.IsRoot t}
  have finite : T.Finite := (finite_setOf_isRoot degenerate).union
    ((finite_setOf_isRoot degenerate).preimage neg_injective.injOn)
  let f := fun t => R.eval t / norm.eval t
  refine ⟨T,f,E,O,D,finite,⟨R,norm,fun t ht => ⟨fun zero => ht.2 (.inl zero),rfl⟩⟩,?_⟩
  intro t ht
  have left : norm.eval t ≠ 0 := fun zero => ht.2 (.inl zero)
  have right : norm.eval (-t) ≠ 0 := fun zero => ht.2 (.inr zero)
  have conjugate : U.eval t^2-H.eval t*V.eval t^2 ≠ 0 := by simpa [norm] using left
  rw [second] at left
  rw [second,neg_sq,neg_mul,← sub_eq_add_neg] at right
  have main : planeValue t (√(H.eval t)) P / planeValue t (√(H.eval t)) Q =
      f t + (Y.eval t / norm.eval t) / √(H.eval t) := by
    rw [top t _ (sq_sqrt (positive t ht.1).le),values t ht.1]
    simpa [f,R,Y,norm] using
      (exercise_5_7_5_e (A := A.eval t) (B := B.eval t) (positive t ht.1) conjugate)
  constructor
  · unfold D
    rw [eval_sub,eval_pow,eval_mul,eval_X,eval_pow]
    convert! mul_ne_zero left right using 1
    ring
  rw [main,first,second]
  simpa [E,O,D] using (exercise_5_7_5_h (A := M.eval (t^2)) (B := N.eval (t^2))
    left right (f t) (H.eval t))

/-- An elementary term with a specified substitution z. The rational
denominator and all log arguments are regular at the points in use. -/
def Primitive (z : ℝ → ℝ) (S : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (A D : ℝ[X]) (L : ℝ → ℝ) (U : Set ℝ), RealFractions.LogArctan U L ∧
    ∀ t ∈ S, z t ∈ U ∧ D.eval (z t) ≠ 0 ∧
      HasDerivAt (fun v => A.eval (z v) / D.eval (z v) + L (z v)) (f t) t

private lemma integrate {z f g rate : ℝ → ℝ} (rational : RationalIn z S g)
    (variableRate : ∀ t ∈ S, HasDerivAt z (rate t) t)
    (identity : ∀ t ∈ S, g t * rate t = f t) : Primitive z S f := by
  obtain ⟨P,Q,value⟩ := rational
  rcases S.eq_empty_or_nonempty with empty | ⟨a,start⟩
  · exact ⟨0,1,_,∅,RealFractions.LogArctan.zero,by simp [empty]⟩
  have nonzero : Q ≠ 0 := by
    intro zero
    exact (value a start).1 (by simp [zero])
  obtain ⟨regular,A,L,form,primitive,_⟩ := proposition_5_7_2 P Q nonzero
  let F := RealFractions.factor Q nonzero
  let D := ∏ p ∈ F.bases, p ^ (F.order p - 1)
  refine ⟨A,D,L,{x | Q.eval x ≠ 0},form,?_⟩
  intro t member
  obtain ⟨inside,eqn⟩ := value t member
  have composed := (primitive (z t) inside).comp t (variableRate t member)
  rw [eqn,identity t member] at composed
  exact ⟨inside,regular (z t) inside,composed⟩

private lemma evaluate {z u : ℝ → ℝ} (rational : RationalIn z S u) (P : ℝ[X]) :
    RationalIn z S (fun t => P.eval (u t)) := by
  induction P using Polynomial.induction_on' with
  | monomial n a =>
    exact ((RationalIn.const a).mul (rational.power n)).congr (fun _ _ => by simp)
  | add P Q left right => exact (left.add right).congr (fun _ _ => by simp)

variable (C : Chart)

def parameter (t : ℝ) : ℝ :=
  if C.m = C.n then t^2 else √(C.H t) / (1+C.n*t^2)

private lemma slope {t : ℝ} (distinct : C.m ≠ C.n) (positive : 0 < C.H t) :
    HasDerivAt (parameter C)
      (C.A*(C.m-C.n)*t / ((1+C.n*t^2)*√(C.H t))) t := by
  have denominator : 1+C.n*t^2 ≠ 0 := right_ne_zero_of_mul positive.ne'
  have root : √(C.H t) ≠ 0 := (sqrt_pos.mpr positive).ne'
  have square := sq_sqrt positive.le
  have first := ((hasDerivAt_pow 2 t).const_mul C.m).const_add 1
  have second := ((hasDerivAt_pow 2 t).const_mul C.n).const_add 1
  have rate := (((first.const_mul C.A).mul second).sqrt positive.ne').fun_div second denominator
  unfold parameter
  simp only [if_neg distinct]
  convert! rate using 1
  change C.A*(C.m-C.n)*t / ((1+C.n*t^2)*√(C.H t)) =
    (((C.A*(C.m*(2*t^1)))*(1+C.n*t^2) + C.A*(1+C.m*t^2)*(C.n*(2*t^1))) /
      (2*√(C.H t)) * (1+C.n*t^2) - √(C.H t)*(C.n*(2*t^1))) / (1+C.n*t^2)^2
  generalize √(C.H t) = y at root square ⊢
  generalize factor : 1+C.n*t^2 = v at denominator ⊢
  field_simp
  unfold Chart.H at square
  subst v
  linear_combination 2*C.n*t*square

-- Put u=t². For unequal factors the square of z is a linear
-- fraction of u. Solving for u makes the odd differential rational.
private lemma inverseSquare (distinct : C.m ≠ C.n) (positive : ∀ t ∈ S, 0 < C.H t) :
    RationalIn (parameter C) S (fun t => t^2) := by
  have nonzero : C.A*(C.m-C.n) ≠ 0 :=
    mul_ne_zero (by rcases C.sign with h|h <;> simp [h]) (sub_ne_zero.mpr distinct)
  have equation (t) (ht : t ∈ S) :
      (parameter C t)^2*(1+C.n*t^2) = C.A*(1+C.m*t^2) := by
    have regular : 1+C.n*t^2 ≠ 0 := right_ne_zero_of_mul (positive t ht).ne'
    rw [parameter,if_neg distinct,div_pow,sq_sqrt (positive t ht).le,Chart.H]
    exact (div_mul_eq_mul_div _ _ _).trans (by
      rw [mul_assoc,← sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 regular)])
  have allowed (t) (ht : t ∈ S) : C.n*(parameter C t)^2-C.A*C.m ≠ 0 := by
    intro zero
    apply nonzero
    linear_combination C.n*(equation t ht) - (1+C.n*t^2)*zero
  have square : RationalIn (parameter C) S (fun t => (parameter C t)^2) :=
    RationalIn.variableRoot.power 2
  apply (((RationalIn.const C.A).sub square).div
    (((RationalIn.const C.n).mul square).sub (RationalIn.const (C.A*C.m))) allowed).congr
  intro t ht
  rw [div_eq_iff (allowed t ht)]
  linear_combination -(equation t ht)

private lemma oddTerm {τ : ℝ} (positive : ∀ t ∈ S, 0 < C.H t)
    (branch : ∀ t ∈ S, τ*(1+C.n*t^2) = |1+C.n*t^2|)
    (O D : ℝ[X]) (regular : ∀ t ∈ S, D.eval (t^2) ≠ 0) :
    Primitive (parameter C) S
      (fun t => (O.eval (t^2)/D.eval (t^2))/√(C.H t)*t) := by
  have square : RationalIn (parameter C) S (fun t => t^2) := by
    by_cases same : C.m = C.n
    · exact RationalIn.variableRoot.congr (fun t _ => by simp [parameter,same])
    exact inverseSquare C same positive
  have fraction := (evaluate square O).div (evaluate square D) regular
  have factor := (RationalIn.const 1).add ((RationalIn.const C.n).mul square)
  by_cases same : C.m = C.n
  · -- The radical is already linear in u on each chosen sign branch.
    have radical (t) (ht : t ∈ S) : √(C.H t) = τ*(1+C.n*t^2) := by
      rw [branch t ht]
      have product : C.H t = C.A*(1+C.n*t^2)^2 := by rw [Chart.H,same]; ring
      rcases C.sign with sign | sign
      · rw [product,sign,one_mul,sqrt_sq_eq_abs]
      have contradiction := positive t ht
      rw [product,sign] at contradiction
      nlinarith [sq_nonneg (1+C.n*t^2)]
    have nonzero (t) (ht : t ∈ S) : 2*(τ*(1+C.n*t^2)) ≠ 0 := by
      rw [← radical t ht]
      exact mul_ne_zero two_ne_zero (sqrt_pos.mpr (positive t ht)).ne'
    have rate (t) (_ : t ∈ S) : HasDerivAt (parameter C) (2*t) t := by
      unfold parameter
      simpa [same] using hasDerivAt_pow 2 t
    apply integrate (fraction.div ((RationalIn.const 2).mul
      ((RationalIn.const τ).mul factor)) nonzero) rate
    intro t ht
    rw [radical t ht]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have away : C.A*(C.m-C.n) ≠ 0 :=
    mul_ne_zero (by rcases C.sign with h|h <;> simp [h]) (sub_ne_zero.mpr same)
  apply integrate ((fraction.mul factor).div (RationalIn.const (C.A*(C.m-C.n))) (fun _ _ => away))
    (fun t ht => slope C same (positive t ht))
  intro t ht
  have denominator : 1+C.n*t^2 ≠ 0 := right_ne_zero_of_mul (positive t ht).ne'
  generalize O.eval (t^2) / D.eval (t^2) = b
  generalize C.A*(C.m-C.n) = a at away ⊢
  generalize 1+C.n*t^2 = v at denominator ⊢
  field_simp

/-- Apart from finitely many points introduced by conjugation the
integrand is the sum of two elementary derivatives and the indicated
even rational multiple of the reciprocal radical. -/
def Reduced (S : Set ℝ) (integrand : ℝ → ℝ) : Prop :=
  ∃ (T : Set ℝ) (f g : ℝ → ℝ) (E D : ℝ[X]), T.Finite ∧
    Primitive (fun t => t) (S \ T) f ∧ Primitive (parameter C) (S \ T) g ∧
    ∀ t ∈ S \ T, D.eval (t^2) ≠ 0 ∧
      integrand t = f t + g t + (E.eval (t^2)/D.eval (t^2))/√(C.H t)

private lemma normalized {τ : ℝ} (positive : ∀ t ∈ S, 0 < C.H t)
    (branch : ∀ t ∈ S, τ*(1+C.n*t^2) = |1+C.n*t^2|) (P Q : PlanePolynomial)
    (regular : ∀ t ∈ S, planeValue t (√(C.H t)) Q ≠ 0) :
    Reduced C S (fun t => planeValue t (√(C.H t)) P / planeValue t (√(C.H t)) Q) := by
  let H := Polynomial.C C.A * (1+Polynomial.C C.m*X^2)*(1+Polynomial.C C.n*X^2)
  have value (t) : H.eval t = C.H t := by simp [H,Chart.H]
  have split := splitOdd H (S := S) (by simpa only [value] using positive)
    P Q (by simpa only [value] using regular)
  simp only [value] at split
  obtain ⟨T,f,E,O,D,finite,rational,identity⟩ := split
  let g := fun t => (O.eval (t^2)/D.eval (t^2))/√(C.H t)*t
  refine ⟨T,f,g,E,D,finite,?_,?_,?_⟩
  · exact integrate (rate := fun _ => 1) rational (fun t _ => hasDerivAt_id' t)
      (fun _ _ => mul_one _)
  · exact oddTerm C (fun t ht => positive t ht.1) (fun t ht => branch t ht.1) O D
      (fun t ht => (identity t ht).1)
  intro t member
  obtain ⟨nonzero,equation⟩ := identity t member
  exact ⟨nonzero,equation.trans (add_right_comm _ _ _)⟩

def branchDomain (F : ℝ → ℝ) (Q : PlanePolynomial) (σ τ : ℝ) : Set ℝ :=
  {t | C.w t ≠ 0 ∧ 0 < F (C.x t) ∧ planeValue (C.x t) (√(F (C.x t))) Q ≠ 0 ∧
    σ*C.L t = |C.L t| ∧ τ*(1+C.n*t^2) = |1+C.n*t^2|}

def differential (F : ℝ → ℝ) (P Q : PlanePolynomial) (t : ℝ) : ℝ :=
  let y := √(F (C.x t))
  planeValue (C.x t) y P / planeValue (C.x t) y Q * ((C.α-C.β*C.γ)/C.w t^2)

private lemma reduceChart {F : ℝ → ℝ} (rep : C.Represents F) (P Q : PlanePolynomial) (σ τ : ℝ) :
    Reduced C (branchDomain C F Q σ τ) (differential C F P Q) := by
  let S := branchDomain C F Q σ τ
  have positive (t) (ht : t ∈ S) : 0 < C.H t := by
    have original := ht.2.1
    rw [rep t ht.1] at original
    have denominator := pow_pos (sq_pos_of_ne_zero ht.1) 2
    rw [← pow_mul] at denominator
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right denominator).mp original) (sq_nonneg _)
  obtain ⟨N,D,chart⟩ := C.quotient rep P Q σ
  -- Multiply the transformed quotient by the Jacobian before
  -- grouping the powers of the radical.
  let A := N * MvPolynomial.C (C.α-C.β*C.γ)
  let B := D * C.denominator^2
  have regular (t) (ht : t ∈ S) : planeValue t (√(C.H t)) B ≠ 0 := by
    rw [show B = D * C.denominator^2 from rfl, map_mul, map_pow, C.denominatorValue]
    exact mul_ne_zero ((chart t ht.1 ht.2.2.2.1).1.mpr ht.2.2.1) (pow_ne_zero _ ht.1)
  have transformed := normalized C (τ := τ) positive (fun _ ht => ht.2.2.2.2) A B regular
  obtain ⟨T,f,g,E,L,finite,first,second,identity⟩ := transformed
  refine ⟨T,f,g,E,L,finite,first,second,?_⟩
  intro t member
  obtain ⟨nonzero,value⟩ := identity t member
  refine ⟨nonzero,?_⟩
  have ht : t ∈ S := member.1
  change differential C F P Q t = _
  apply Eq.trans _ value
  unfold differential A B
  dsimp only
  rw [(chart t ht.1 ht.2.2.2.1).2,map_mul,map_mul,map_pow,C.denominatorValue,
    div_mul_div_comm]
  simp [planeValue]

/-- The two choices of each sign cover the entire transformed
regular domain, without assuming that the input has simple zeros. -/
def OnBranches (F : ℝ → ℝ) (P Q : PlanePolynomial) : Prop :=
  (∀ t, C.w t ≠ 0 → 0 < F (C.x t) → planeValue (C.x t) (√(F (C.x t))) Q ≠ 0 →
    ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧ t ∈ branchDomain C F Q σ τ) ∧
  ∀ σ τ, Reduced C (branchDomain C F Q σ τ) (differential C F P Q)

lemma onBranches {F : ℝ → ℝ} (rep : C.Represents F) (P Q : PlanePolynomial) :
    OnBranches C F P Q := by
  refine ⟨?_,reduceChart C rep P Q⟩
  intro t regular positive away
  have sign (x : ℝ) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s*x = |x| := by
    rcases le_total 0 x with nonnegative | nonpositive
    · exact ⟨1,Or.inl rfl,by rw [one_mul,abs_of_nonneg nonnegative]⟩
    exact ⟨-1,Or.inr rfl,by rw [neg_one_mul,abs_of_nonpos nonpositive]⟩
  obtain ⟨σ,unit,first⟩ := sign (C.L t)
  obtain ⟨τ,unit',second⟩ := sign (1+C.n*t^2)
  exact ⟨σ,τ,unit,unit',regular,positive,away,first,second⟩

end EllipticReduction

-- PDF 348:37–46. Part (d) supplies the normalized chart. The term
-- in t² over the radical is the only integral left unevaluated.
theorem exercise_5_7_5_i (H : ℝ[X]) (degree : H.natDegree = 4) :
    ∃ C : Chart, C.Substitutes (fun x => H.eval x) ∧
      ∀ P Q : PlanePolynomial, EllipticReduction.OnBranches C (fun x => H.eval x) P Q := by
  obtain ⟨C,substitution⟩ := exercise_5_7_5_d H degree
  exact ⟨C,substitution,EllipticReduction.onBranches C substitution.1⟩

abbrev QuarticIntegralReduction := @exercise_5_7_5_i

end
end Zorich.MathematicalAnalysis1.Chapter05
