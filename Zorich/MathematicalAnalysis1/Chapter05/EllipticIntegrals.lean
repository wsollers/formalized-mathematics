import Zorich.MathematicalAnalysis1.Chapter05.LegendreFractions
import Zorich.MathematicalAnalysis1.Chapter05.EllipticCharts
import Zorich.MathematicalAnalysis1.Chapter05.EllipticReduction

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Polynomial Set QuarticReduction BinomialDifferentials EllipticReduction

namespace LegendreReduction

-- The three canonical integrals (5.185)–(5.187) suffice to
-- integrate every finite combination certified by the recurrence.
def HasIntegral (k : ℝ) (S : Set ℂ) (R : ℂ → ℂ) :=
  ∃ F : ℝ → ℂ, ∀ x : ℝ, 0 < ellipticPoly k x → (x:ℂ)^2 ∈ S →
    HasDerivAt F (R ((x:ℂ)^2) / (p345_l05 k x : ℂ)) x

structure BasicIntegrals (k : ℝ) (S : Set ℂ) : Prop where
  first : HasIntegral k S (fun _ => 1)
  second : HasIntegral k S (fun z => z)
  third : ∀ h : ℂ, (∀ z ∈ S, 1+h*z ≠ 0) → HasIntegral k S (fun z => 1/(1+h*z))

lemma Canonical.integrate {k : ℝ} {S : Set ℂ} {R : ℂ → ℂ}
    (reduction : Canonical k S R) (basic : BasicIntegrals k S) :
    HasIntegral k S R := by
  induction reduction with
  | first => exact basic.first
  | second => exact basic.second
  | third h regular => exact basic.third h regular
  | elementary _ _ _ _ rate => exact ⟨_,rate⟩
  | add _ _ left right =>
    obtain ⟨F,first⟩ := left
    obtain ⟨G,second⟩ := right
    refine ⟨F+G,fun x positive hx => ?_⟩
    rw [add_div]
    exact (first x positive hx).add (second x positive hx)
  | scale c _ known =>
    obtain ⟨F,rate⟩ := known
    refine ⟨fun x => c*F x,fun x positive hx => ?_⟩
    rw [mul_div_assoc]
    exact (rate x positive hx).const_mul c
  | congr _ equal known =>
    obtain ⟨F,rate⟩ := known
    exact ⟨F,fun x positive hx => by rw [← equal _ hx]; exact rate x positive hx⟩

-- Sorting the three distinct coefficients with zero as in (j)
-- also covers opposite coefficients of the same absolute value.
private lemma distinctChart (C : Chart) (left : C.m ≠ 0) (right : C.n ≠ 0)
    (different : C.m ≠ C.n) : Nonempty (EllipticCharts.Chart C.H) := by
  have order : ∃ p q r, 0 ≤ p ∧ r < q ∧ q < p ∧
      ∀ t, EllipticCharts.product p q r t = (1+C.m*t^2)*(1+C.n*t^2) := by
    rcases lt_trichotomy |C.n| |C.m| with less | same | greater
    · exact EllipticCharts.ordered less (abs_pos.mpr right)
    · have opposite := (abs_eq_abs.mp same).resolve_left different.symm
      rcases lt_or_gt_of_ne left with below | above
      · exact ⟨C.n,0,C.m,by linarith,below,by linarith,fun t => by
          unfold EllipticCharts.product
          ring⟩
      exact ⟨C.m,0,C.n,above.le,by linarith,above,fun t => by
        unfold EllipticCharts.product
        ring⟩
    obtain ⟨p,q,r,nonnegative,first,second,identity⟩ :=
      EllipticCharts.ordered greater (abs_pos.mpr left)
    exact ⟨p,q,r,nonnegative,first,second,fun t => (identity t).trans (mul_comm _ _)⟩
  obtain ⟨p,q,r,nonnegative,first,second,identity⟩ := order
  rcases C.sign with plus | minus
  · have same : C.H = EllipticCharts.product p q r := by
      ext t
      rw [identity,Chart.H,plus,one_mul]
    rw [same]
    exact ⟨EllipticCharts.positiveChart nonnegative first second⟩
  have same : C.H = (fun t => -EllipticCharts.product p q r t) := by
    ext t
    rw [identity,Chart.H,minus]
    ring
  rw [same]
  exact ⟨EllipticCharts.negativeChart nonnegative first second⟩

variable {S : Set ℝ}

-- If a coefficient vanishes, H = A + B t². The substitution
-- u = √H/t gives t² = A/(u²−B) and du = −A dt/(t²√H).
def euler (C : Chart) (t : ℝ) := √(C.H t)/t

def residual (C : Chart) (P Q : ℝ[X]) (t : ℝ) :=
  (P.eval (t^2)/Q.eval (t^2))/√(C.H t)

private lemma quadraticIntegral (C : Chart) (P Q : ℝ[X])
    (degenerate : C.m = 0 ∨ C.n = 0) (positive : ∀ t ∈ S, 0 < C.H t)
    (away : ∀ t ∈ S, Q.eval (t^2) ≠ 0) (offZero : ∀ t ∈ S, t ≠ 0) :
    Primitive (euler C) S (residual C P Q) := by
  let B := C.A*(C.m+C.n)
  have shape : C.H = fun t => C.A + B*t^2 := by
    ext t
    unfold Chart.H B
    rcases degenerate with left | right
    · rw [left]
      ring
    rw [right]
    ring
  have unit : C.A ≠ 0 := by rcases C.sign with h | h <;> simp [h]
  have identity (t) (ht : t ∈ S) : (euler C t ^ 2 - B) * t^2 = C.A := by
    have nonzero := offZero t ht
    rw [euler,div_pow,sq_sqrt (positive t ht).le,shape]
    dsimp only
    field_simp
    ring
  have square : RationalIn (euler C) S (fun t => t^2) := by
    have denominator (t) (ht : t ∈ S) : euler C t ^ 2 - B ≠ 0 :=
      left_ne_zero_of_mul ((identity t ht).trans_ne unit)
    apply ((RationalIn.const C.A).div
      ((RationalIn.variableRoot.power 2).sub (RationalIn.const B)) denominator).congr
    intro t ht
    exact (div_eq_iff (denominator t ht)).mpr ((identity t ht).symm.trans (mul_comm _ _))
  have rate (t) (ht : t ∈ S) : HasDerivAt (euler C) (-C.A/(t^2*√(C.H t))) t := by
    have nonzero := offZero t ht
    have pos := positive t ht
    have root := (sqrt_pos.mpr pos).ne'
    have slope : HasDerivAt C.H (2*B*t) t := by
      rw [shape]
      convert! (((hasDerivAt_pow 2 t).const_mul B).const_add C.A) using 1
      norm_num
      ring
    convert! (slope.sqrt pos.ne').fun_div (hasDerivAt_id' t) nonzero using 1
    field_simp
    ring_nf
    rw [sq_sqrt pos.le,shape]
    ring
  have fraction := (evaluate square P).div (evaluate square Q) away
  apply EllipticReduction.integrate ((fraction.mul square).div (RationalIn.const (-C.A))
    (fun _ _ => neg_ne_zero.mpr unit)) rate
  intro t ht
  have nonzero := offZero t ht
  unfold residual
  field_simp

-- Equal coefficients make the radical an absolute value. The
-- sign of its argument has already been fixed in part (i).
private lemma squareIntegral (C : Chart) (P Q : ℝ[X]) {τ : ℝ}
    (equal : C.m = C.n) (positive : ∀ t ∈ S, 0 < C.H t)
    (away : ∀ t ∈ S, Q.eval (t^2) ≠ 0)
    (branch : ∀ t ∈ S, τ*(1+C.n*t^2) = |1+C.n*t^2|) :
    Primitive (fun t => t) S (residual C P Q) := by
  have radical : RationalIn (fun t => t) S (fun t => √(C.H t)) := by
    apply ((RationalIn.const τ).mul ((RationalIn.const 1).add
      ((RationalIn.const C.n).mul (RationalIn.variableRoot.power 2)))).congr
    intro t ht
    have shape : C.H t = C.A * (1+C.n*t^2)^2 := by rw [Chart.H,equal]; ring
    rcases C.sign with plus | minus
    · rw [shape,plus,one_mul,sqrt_sq_eq_abs,branch t ht]
    have impossible := positive t ht
    rw [shape,minus] at impossible
    nlinarith [sq_nonneg (1+C.n*t^2)]
  have square : RationalIn (fun t => t) S (fun t => t^2) := RationalIn.variableRoot.power 2
  have fraction := (evaluate square P).div (evaluate square Q) away
  exact EllipticReduction.integrate (fraction.div radical (fun t ht => (sqrt_pos.mpr (positive t ht)).ne'))
    (fun t _ => hasDerivAt_id' t) (fun t _ => mul_one _)

-- The last alternative records the actual equality of differentials
-- under a real chart. No existence of elliptic primitives is assumed.
def Standard (C : Chart) (S : Set ℝ) (h : ℝ → ℝ) :=
  Primitive (fun t => t) S h ∨ Primitive (euler C) S h ∨
    ∃ (L : EllipticCharts.Chart C.H) (U : Set ℂ) (R : ℂ → ℂ),
      Canonical L.k U R ∧ ∀ t ∈ S, 0 < C.H t ∧ (L.x t : ℂ)^2 ∈ U ∧
        h t = (R ((L.x t : ℂ)^2)).re / p345_l05 L.k (L.x t) * deriv L.x t

private lemma transfer (C : Chart) (P Q : ℝ[X]) (L : EllipticCharts.Chart C.H)
    (positive : ∀ t ∈ S, 0 < C.H t) (away : ∀ t ∈ S, Q.eval (t^2) ≠ 0) :
    Standard C S (residual C P Q) := by
  obtain ⟨N,D,change⟩ := L.transfer P Q
  obtain ⟨R,canonical,values⟩ := p348_l78 L.modulus N D
  refine Or.inr (Or.inr ⟨L,_,R,canonical,fun t ht => ?_⟩)
  obtain ⟨_,same,rate⟩ := change t (positive t ht)
  obtain ⟨inside,value⟩ := values (L.x t) (same.mpr (away t ht))
  have chartRate := (L.valid t (positive t ht)).2.2.2
  let c := (N.eval (L.x t ^ 2) / D.eval (L.x t ^ 2)) / p345_l05 L.k (L.x t)
  have linear : HasDerivAt (fun u => c*u) c (L.x t) := by
    simpa using (hasDerivAt_id' (L.x t)).const_mul c
  have equality := (rate (away t ht) _ linear).unique (linear.comp t chartRate)
  refine ⟨positive t ht,inside,?_⟩
  rw [value,Complex.ofReal_re,chartRate.deriv]
  exact equality

-- A primitive is obtained by taking a real part only after all
-- the complex terms are combined.
lemma primitiveOfStandard {C : Chart} {h : ℝ → ℝ} (standard : Standard C S h)
    (basic : ∀ (k : ℝ) (_ : k ∈ Ioo 0 1) (U : Set ℂ), BasicIntegrals k U) :
    ∃ H : ℝ → ℝ, ∀ t ∈ S, HasDerivAt H (h t) t := by
  have elementary {z} (term : Primitive z S h) :
      ∃ H : ℝ → ℝ, ∀ t ∈ S, HasDerivAt H (h t) t := by
    obtain ⟨A,D,L,_,_,rate⟩ := term
    exact ⟨fun t => A.eval (z t) / D.eval (z t) + L (z t),fun t ht => (rate t ht).2.2⟩
  rcases standard with direct | conic | ⟨L,U,R,canonical,transform⟩
  · exact elementary direct
  · exact elementary conic
  obtain ⟨F,rate⟩ := canonical.integrate (basic _ L.modulus U)
  refine ⟨fun t => (F (L.x t)).re,fun t ht => ?_⟩
  obtain ⟨positive,inside,equal⟩ := transform t ht
  obtain ⟨realBranch,_,_,chartRate⟩ := L.valid t positive
  have projected := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (L.x t)
    (rate _ realBranch inside)
  rw [equal,chartRate.deriv]
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.div_ofReal_re] using
    projected.comp t chartRate

def Combined (C : Chart) (B : Set ℝ) (integrand : ℝ → ℝ) :=
  ∃ (T : Set ℝ) (f g h : ℝ → ℝ), T.Finite ∧
    Primitive (fun t => t) (B \ T) f ∧ Primitive (parameter C) (B \ T) g ∧
    Standard C (B \ T) h ∧ ∀ t ∈ B \ T, integrand t = f t + g t + h t

private lemma assemble {C : Chart} {F : ℝ → ℝ} (rep : C.Represents F)
    (P Q : PlanePolynomial) (σ τ : ℝ)
    (start : Reduced C (branchDomain C F Q σ τ) (differential C F P Q)) :
    Combined C (branchDomain C F Q σ τ) (differential C F P Q) := by
  let B := branchDomain C F Q σ τ
  obtain ⟨T,f,g,E,D,finite,first,second,identity⟩ := start
  let exceptional := if C.m = 0 ∨ C.n = 0 then insert 0 T else T
  let S := B \ exceptional
  have small : exceptional.Finite := by unfold exceptional; split; exact finite.insert _; exact finite
  have subset : S ⊆ B \ T := by
    intro t ht
    refine ⟨ht.1,fun member => ht.2 ?_⟩
    unfold exceptional
    split
    · exact mem_insert_of_mem _ member
    exact member
  have restrict {z h} (known : Primitive z (B \ T) h) : Primitive z S h := by
    obtain ⟨A,L,U,W,form,rate⟩ := known
    exact ⟨A,L,U,W,form,fun t ht => rate t (subset ht)⟩
  refine ⟨exceptional,f,g,residual C E D,small,restrict first,restrict second,?_,
    fun t ht => (identity t (subset ht)).2⟩
  have positive (t) (ht : t ∈ S) : 0 < C.H t := by
    have original := ht.1.2.1
    rw [rep t ht.1.1] at original
    have denominator := pow_pos (sq_pos_of_ne_zero ht.1.1) 2
    rw [← pow_mul] at denominator
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right denominator).mp original) (sq_nonneg _)
  have away (t) (ht : t ∈ S) := (identity t (subset ht)).1
  by_cases degenerate : C.m = 0 ∨ C.n = 0
  · have offZero (t) (ht : t ∈ S) : t ≠ 0 := by
      intro zero
      apply ht.2
      unfold exceptional
      rw [if_pos degenerate,zero]
      exact mem_insert _ _
    exact Or.inr (Or.inl (quadraticIntegral C E D degenerate positive away offZero))
  by_cases equal : C.m = C.n
  · exact Or.inl (squareIntegral C E D equal positive away (τ := τ) (fun _ ht => ht.1.2.2.2.2))
  obtain ⟨left,right⟩ := not_or.mp degenerate
  obtain ⟨L⟩ := distinctChart C left right equal
  exact transfer C E D L positive away

end LegendreReduction

-- PDF 348:78–88. Part (i) handles the rational and odd terms.
-- Finish the even term for every real quartic, allowing finite
-- combinations of the three forms and conjugate parameters.
theorem exercise_5_7_5_l_corrected (H : ℝ[X]) (degree : H.natDegree = 4) :
    ∃ C : Chart, C.Substitutes (fun x => H.eval x) ∧
      ∀ P Q : PlanePolynomial, OnBranches C (fun x => H.eval x) P Q ∧
        ∀ σ τ, LegendreReduction.Combined C
          (branchDomain C (fun x => H.eval x) Q σ τ)
          (differential C (fun x => H.eval x) P Q) := by
  obtain ⟨C,substitution,branches⟩ := exercise_5_7_5_i H degree
  exact ⟨C,substitution,fun P Q => ⟨branches P Q,fun σ τ =>
    LegendreReduction.assemble substitution.1 P Q σ τ ((branches P Q).2 σ τ)⟩⟩

abbrev QuarticCanonicalCombination := @exercise_5_7_5_l_corrected
end
end Zorich.MathematicalAnalysis1.Chapter05
