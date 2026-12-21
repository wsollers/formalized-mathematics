import Zorich.MathematicalAnalysis1.Chapter08.Expansion
import Zorich.MathematicalAnalysis1.Chapter05.Extrema
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Asymptotics Metric
variable {m n : ℕ} {f Q : Point m → ℝ} {x : Point m}

-- 482:61-67 Ordinary and strict local comparisons, with an ambient neighborhood in the domain; choose ≤, ≥, < or > for the comparison on the puncture.
def definition_8_4_1 (E : Set (Point m)) (f : Point m → ℝ) (x : Point m) (R : ℝ → ℝ → Prop) :=
  E ∈ 𝓝 x ∧ ∀ᶠ y in 𝓝[≠] x, R (f y) (f x)

-- 483:4-5 Local maximum or minimum at an interior point.
abbrev definition_8_4_2 (E : Set (Point m)) (f : Point m → ℝ) (x : Point m) := E ∈ 𝓝 x ∧ IsLocalExtr f x

-- 483:6-41 At a local extremum each existing partial vanishes, without total differentiability.
theorem theorem_8_4_5 (h : IsLocalExtr f x) (i : Fin m) {a : ℝ} (ha : HasLineDerivAt ℝ f a x (p447_l32 i)) : a = 0 := by
  have e : IsLocalExtr (f ∘ chord x (p447_l32 i)) 0 := by
    apply IsLocalExtr.comp_continuous (by simpa [chord] using h)
    exact (chord_deriv _ _ _).continuousAt
  exact ha.deriv.symm.trans e.deriv_eq_zero

-- 483:43-55 A single cubed coordinate is stationary at zero but has neither extremum there.
theorem p483_l43 (i : Fin m) : HasFDerivAt (fun z : Point m => (z i)^3) (0 : Point m →L[ℝ] ℝ) 0 ∧
    ¬ IsLocalExtr (fun z : Point m => (z i)^3) 0 := by
  refine ⟨by simpa using (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0:Point m) i).pow 3,fun h => ?_⟩
  have e : IsLocalExtr ((fun z : Point m => (z i)^3) ∘ chord 0 (p447_l32 i)) 0 :=
    IsLocalExtr.comp_continuous (by simpa [chord] using h) (chord_deriv _ _ _).continuousAt
  exact Chapter05.example_5_4_2.2.2 (by simpa [chord,p447_l32,Function.comp_def] using e)

-- 483:56-59 Extrema are nondifferentiable or have zero total differential.
theorem p483_l56 (h : IsLocalExtr f x) : ¬ DifferentiableAt ℝ f x ∨ HasFDerivAt f (0 : Point m →L[ℝ] ℝ) x := by
  by_cases d : DifferentiableAt ℝ f x
  · exact .inr (by rw [← h.fderiv_eq_zero]; exact d.hasFDerivAt)
  · exact .inl d

-- 484:4-6 Critical means differentiable with rank strictly below the smaller dimension.
def definition_8_4_3 (f : Point m → Point n) (x : Point m) := DifferentiableAt ℝ f x ∧
  (definition_8_2_3 f x).rank < min m n

-- 484:7-10 A row has deficient rank precisely when every entry vanishes, for positive input dimension.
theorem p484_l07 (hm : 0 < m) (A : Matrix (Fin 1) (Fin m) ℝ) : A.rank < min m 1 ↔ ∀ i, A 0 i = 0 := by
  rw [min_eq_right hm,Nat.lt_one_iff,Matrix.rank,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]
  constructor
  · intro h i
    simpa using congrFun (DFunLike.congr_fun h (Pi.single i 1)) 0
  · intro h
    have : A = 0 := by ext i j; fin_cases i; exact h j
    simp [this]

-- 484:15-49 Ordered Hessian contraction at a stationary point; (8.67) uses half this quadratic term.
theorem p484_l15 (h : Point m) (f : Point m → ℝ) (x : Point m) : jet h f 2 x = ∑ i, ∑ j, p477_l45 f j i x * h i * h j := by
  simp only [jet,Finset.mul_sum,p477_l45]
  apply Finset.sum_congr rfl; intros; apply Finset.sum_congr rfl; intros; ring

def secondModel (f : Point m → ℝ) (x : Point m) (Q : Point m → ℝ) :=
  (fun h => f (x+h)-f x-Q h/2) =o[𝓝 0] (fun h => ‖h‖^2)

-- 484:15-49 For continuous second partials the stationary hypothesis kills the entire term of order one.
theorem p484_l27 {G : Set (Point m)} (ho : IsOpen G) (hx : x∈G) (hf : p479_l63 G 2 f)
    (d : ∀ i, partialAt f i x=0) :
    secondModel f x (fun h => ∑ i, ∑ j, p477_l45 f j i x * h i * h j) := by
  have one (h : Point m) : jet h f 1 x=0 := by simp [jet,d]
  have zero (h : Point m) : jet h f 0 x=f x := rfl
  have h := p482_l27 (n:=1) ho hx hf
  unfold secondModel; norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,zero,one,p484_l15,
    Nat.factorial_zero,Nat.factorial_one,Nat.factorial_two,Nat.cast_one,Nat.cast_ofNat,div_one,zero_div,
    add_zero,← sub_sub] at h ⊢
  simpa [p484_l15,Nat.factorial] using h

-- 484:55-485:7 A continuous positive homogeneous quadratic has a uniform positive lower bound times squared length, by minimizing on the unit sphere.
theorem p484_l55 [NeZero m] (hc : Continuous Q) (hq : ∀ (a : ℝ) z, Q (a • z) = a^2 * Q z)
    (hp : ∀ z, z ≠ 0 → 0 < Q z) : ∃ c : ℝ, 0 < c ∧ ∀ z, c*‖z‖^2 ≤ Q z := by
  obtain ⟨u,hu,lo⟩ := (isCompact_sphere (0:Point m) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  refine ⟨Q u,hp u (by intro e; simp [e] at hu),fun z => ?_⟩
  by_cases hz : z = 0
  · simpa [hz] using (hq 0 z).symm.le
  have h : Q u ≤ Q (‖z‖⁻¹ • z) := lo (show ‖z‖⁻¹ • z ∈ sphere (0:Point m) 1 by rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])
  rw [hq,inv_pow,inv_mul_eq_div] at h
  exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))).mp h

-- 484:50-52 For the displayed second-order expansion, positive definiteness gives strict minimum, negative gives strict maximum. Sign σ=1 or −1 handles both.
theorem theorem_8_4_6_a [NeZero m] (e : secondModel f x Q) (hc : Continuous Q) (hq : ∀ (a : ℝ) z, Q (a • z) = a^2*Q z)
    (σ : ℝ) (hs : |σ| = 1) (hp : ∀ z, z ≠ 0 → 0 < σ*Q z) :
    ∀ᶠ h in 𝓝[≠] (0:Point m), 0 < σ*(f (x+h)-f x) := by
  obtain ⟨c,hc',b⟩ := p484_l55 (Q := fun z => σ*Q z) (continuous_const.mul hc)
    (by intro a z; rw [hq]; ring) hp
  filter_upwards [(e.bound (show 0 < c/4 by positivity)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with h hh hn
  have pos := mul_pos hc' (sq_pos_of_pos (norm_pos_iff.mpr (show h ≠ 0 from hn)))
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖h‖ : ℝ))] at hh
  have t : |σ*(f (x+h)-f x-Q h/2)| ≤ c/4*‖h‖^2 := by rw [abs_mul,hs,one_mul]; exact hh
  nlinarith [(abs_le.mp t).1,b h]

-- 484:53-485:41 Opposite nonzero signs yield opposite increments arbitrarily near the base, excluding extrema.
theorem theorem_8_4_6_b (e : secondModel f x Q) (hq : ∀ (a : ℝ) z, Q (a • z) = a^2*Q z)
    (u v : Point m) (hu : Q u < 0) (hv : 0 < Q v) : ¬ IsLocalExtr f x := by
  have raySign (w : Point m) (hw : Q w ≠ 0) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      |f (x+t • w)-f x-t^2*Q w/2| < t^2*|Q w|/2 := by
    let c := |Q w|/(2*(‖w‖^2+1))
    have hc : 0<c := by unfold c; positivity
    have z : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => t • w) by fun_prop).continuousWithinAt.tendsto (x := (0:ℝ)) (s := Ioi 0)
    filter_upwards [z.eventually (e.bound hc),self_mem_nhdsWithin] with t ht hpos
    have tp : 0 < t := hpos
    change ‖f (x+t • w)-f x-Q (t • w)/2‖ ≤ c*‖‖t • w‖^2‖ at ht
    simp only [Real.norm_eq_abs,norm_smul,abs_of_pos tp,abs_of_nonneg (sq_nonneg (t*‖w‖)),hq] at ht
    apply ht.trans_lt
    have q : c*(2*(‖w‖^2+1)) = |Q w| := by unfold c; field_simp
    rw [← q]; nlinarith [mul_pos hc (sq_pos_of_pos tp)]
  have z (w : Point m) : Tendsto (chord x w) (𝓝[>] 0) (𝓝 x) := by
    simpa [chord] using (chord_deriv x w 0).continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  rintro (a|b)
  · obtain ⟨t,h,k⟩ := ((z u).eventually a |>.and (raySign u hu.ne)).exists
    rw [abs_of_neg hu] at k; unfold chord at h; linarith [(abs_lt.mp k).2]
  · obtain ⟨t,h,k⟩ := ((z v).eventually b |>.and (raySign v hv.ne')).exists
    rw [abs_of_pos hv] at k; unfold chord at h; linarith [(abs_lt.mp k).1]

-- 485:44-486:13 Semidefinite test is inconclusive: quartic first derivatives vanish exactly at the origin and two flanking points.
theorem example_8_4_3 (x y : ℝ) : HasDerivAt (fun t => t^4+y^4-2*t^2) (4*x^3-4*x) x ∧
    HasDerivAt (fun t => x^4+t^4-2*x^2) (4*y^3) y ∧
    (4*x^3-4*x=0 ∧ 4*y^3=0 ↔ (x = -1 ∨ x = 0 ∨ x = 1) ∧ y = 0) := by
  refine ⟨?_,?_,?_⟩
  · convert! (((hasDerivAt_id' x).pow 4).add_const (y^4)).sub (((hasDerivAt_id' x).pow 2).const_mul 2) using 1; ring
  · convert! (((hasDerivAt_id' y).pow 4).const_add (x^4)).sub_const (2*x^2) using 1; ring
  · rw [show 4*x^3-4*x=4*(x+1)*x*(x-1) by ring]; simp [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,or_assoc]

-- 486:14-36 Hessian diagonal entries 12x²−4 and 12y²; strict isolated global minimizers at (±1,0); arbitrarily small opposite axial signs at zero.
theorem p486_l14 (x y : ℝ) : HasDerivAt (fun t => 4*t^3-4*t) (12*x^2-4) x ∧ HasDerivAt (fun t => 4*t^3) (12*y^2) y ∧
    -1 ≤ x^4+y^4-2*x^2 ∧ (x^4+y^4-2*x^2 = -1 ↔ x^2 = 1 ∧ y = 0) ∧
    (0 < |x| → |x| < 1 → x^4-2*x^2 < 0 ∧ 0 < x^4) := by
  refine ⟨?_,?_,by nlinarith [sq_nonneg (x^2-1),sq_nonneg (y^2)],?_,?_⟩
  · convert! (((hasDerivAt_id' x).pow 3).const_mul 4).sub ((hasDerivAt_id' x).const_mul 4) using 1; ring
  · convert! ((hasDerivAt_id' y).pow 3).const_mul 4 using 1; ring
  · rw [show x^4+y^4-2*x^2 = (x^2-1)^2+(y^2)^2-1 by ring]
    constructor
    · intro h; have a : (x^2-1)^2=0 := by nlinarith [sq_nonneg (y^2),sq_nonneg (x^2-1)]
      have b : (y^2)^2=0 := by linarith
      exact ⟨by nlinarith [pow_eq_zero_iff (n := 2) (by decide) |>.mp a],by simpa using b⟩
    rintro ⟨j,rfl⟩; norm_num [j]
  · intro hx hu; have p := sq_pos_of_ne_zero (abs_pos.mp hx)
    have t : x^2 < 1 := by nlinarith [sq_abs x]
    exact ⟨by nlinarith [mul_pos p (sub_pos.mpr t)],by nlinarith [sq_pos_of_pos p]⟩

section Sylvester
open Matrix

-- Border a positive definite block by one row and column. The last
-- square has coefficient det(bordered) / det(leading).
private theorem positiveBorder (bordered : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ)
    (symmetric : bordered.IsHermitian) (leadingPositive : bordered.toBlocks₁₁.PosDef)
    (detPositive : 0 < bordered.det) : bordered.PosSemidef := by
  let leading := bordered.toBlocks₁₁
  let column := bordered.toBlocks₁₂
  let corner := bordered.toBlocks₂₂
  letI : Invertible leading := leadingPositive.isUnit.invertible
  have reflected : column.conjTranspose = bordered.toBlocks₂₁ := by
    ext i j
    exact symmetric.apply (Sum.inr i) (Sum.inl j)
  have blocks : fromBlocks leading column column.conjTranspose corner = bordered := by
    rw [reflected]
    exact fromBlocks_toBlocks bordered
  let pivot := corner - column.conjTranspose * leading⁻¹ * column
  have determinant : bordered.det = leading.det * pivot.det := by
    rw [← blocks, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have pivotPositive : 0 < pivot.det := by
    rw [determinant] at detPositive
    exact pos_of_mul_pos_right detPositive leadingPositive.det_pos.le
  rw [← blocks, PosDef.fromBlocks₁₁ column corner leadingPositive]
  have scalar : pivot = diagonal (fun _ => pivot 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  change pivot.PosSemidef
  rw [scalar, posSemidef_diagonal_iff]
  rw [det_fin_one] at pivotPositive
  exact fun _ => pivotPositive.le

private theorem positiveOfLeadingMinors (A : Matrix (Fin m) (Fin m) ℝ)
    (symmetric : A.IsHermitian)
    (positive : ∀ k, ∀ fits : k ≤ m, 0 < (A.submatrix (Fin.castLE fits) (Fin.castLE fits)).det) :
    A.PosDef := by
  induction m with
  | zero =>
    apply PosDef.of_dotProduct_mulVec_pos symmetric
    intro v nonzero
    exact (nonzero (Subsingleton.elim v 0)).elim
  | succ size inductionHypothesis =>
    let split : Fin size ⊕ Fin 1 ≃ Fin (size + 1) := finSumFinEquiv
    let bordered := A.submatrix split split
    have symmetricBorder : bordered.IsHermitian := symmetric.submatrix split
    have leadingPositive : bordered.toBlocks₁₁.PosDef := by
      apply inductionHypothesis _ (symmetricBorder.submatrix Sum.inl)
      intro k fits
      exact positive k (Nat.le.step fits)
    have detPositive : 0 < A.det := by
      simpa only [Fin.castLE_rfl, submatrix_id_id] using positive (size + 1) le_rfl
    have borderDet : 0 < bordered.det := by
      rwa [show bordered.det = A.det from det_submatrix_equiv_self split A]
    have semidefinite : A.PosSemidef := (posSemidef_submatrix_equiv split).mp
      (positiveBorder bordered symmetricBorder leadingPositive borderDet)
    exact semidefinite.posDef_iff_det_ne_zero.mpr detPositive.ne'

-- 486:37-57 Leading minors suffice; restricting a definite form to
-- arbitrary coordinate subspaces gives the full principal-minor reading.
theorem remark_8_4_2 (A : Matrix (Fin m) (Fin m) ℝ) (symmetric : A.IsHermitian) :
    (A.PosDef ↔ ∀ k, ∀ fits : k ≤ m, 0 < (A.submatrix (Fin.castLE fits) (Fin.castLE fits)).det) ∧
    (A.PosDef ↔ ∀ k, ∀ indices : Fin k ↪ Fin m, 0 < (A.submatrix indices indices).det) ∧
    ((-A).PosDef ↔ ∀ k, ∀ fits : k ≤ m,
      0 < (-1 : ℝ)^k * (A.submatrix (Fin.castLE fits) (Fin.castLE fits)).det) ∧
    ((-A).PosDef ↔ ∀ k, ∀ indices : Fin k ↪ Fin m,
      0 < (-1 : ℝ)^k * (A.submatrix indices indices).det) := by
  have leading (B : Matrix (Fin m) (Fin m) ℝ) (symmetry : B.IsHermitian) :
      B.PosDef ↔ ∀ k, ∀ fits : k ≤ m, 0 < (B.submatrix (Fin.castLE fits) (Fin.castLE fits)).det :=
    ⟨fun definite _ fits => (definite.submatrix (Fin.castLE_injective fits)).det_pos,
      positiveOfLeadingMinors B symmetry⟩
  have principal (B : Matrix (Fin m) (Fin m) ℝ) (symmetry : B.IsHermitian) :
      B.PosDef ↔ ∀ k, ∀ indices : Fin k ↪ Fin m, 0 < (B.submatrix indices indices).det :=
    ⟨fun definite _ indices => (definite.submatrix indices.injective).det_pos,
      fun positive => (leading B symmetry).mpr fun k fits =>
        positive k ⟨Fin.castLE fits, Fin.castLE_injective fits⟩⟩
  have sign (k : ℕ) (indices : Fin k → Fin m) :
      ((-A).submatrix indices indices).det = (-1 : ℝ)^k * (A.submatrix indices indices).det := by
    change (-(A.submatrix indices indices)).det = _
    rw [det_neg, Fintype.card_fin]
  refine ⟨leading A symmetric, principal A symmetric, ?_, ?_⟩
  · simpa only [sign] using leading (-A) symmetric.neg
  · simpa only [sign] using principal (-A) symmetric.neg

end Sylvester

-- 486:58-487:44 Off the origin the axes give four unit points; the remaining four have equal coordinate squares and radius squared exp(−1).
theorem example_8_4_4 (x y : ℝ) (h : 0 < x^2+y^2) : let r := x^2+y^2
    let A := y*(Real.log r+2*x^2/r)
    let B := x*(Real.log r+2*y^2/r)
    HasDerivAt (fun t => t*y*Real.log (t^2+y^2)) A x ∧
    HasDerivAt (fun t => x*t*Real.log (x^2+t^2)) B y ∧
    (A=0 ∧ B=0 ↔ ((x=0 ∨ y=0) ∧ r=1) ∨ (x^2=y^2 ∧ r=Real.exp (-1))) := by
  intro r A B
  refine ⟨?_,?_,?_⟩
  · convert! ((hasDerivAt_id' x).mul_const y).mul ((((hasDerivAt_id' x).pow 2).add_const (y^2)).log h.ne') using 1
    unfold A r; simp only [Pi.pow_apply,Pi.add_apply,id_eq]; ring
  · convert! ((hasDerivAt_id' y).const_mul x).mul ((((hasDerivAt_id' y).pow 2).const_add (x^2)).log h.ne') using 1
    unfold B r; simp only [Pi.pow_apply,Pi.add_apply,id_eq]; ring
  have pos : 0 < r := h
  unfold A B
  simp only [mul_eq_zero]
  constructor
  · rintro ⟨u,v⟩
    by_cases z : x=0 ∨ y=0
    · left;refine ⟨z,Real.eq_one_of_pos_of_log_eq_zero pos ?_⟩
      rcases z with z|z
      · have ny : y≠0 := by intro e;rw [z,e] at h;norm_num at h
        simpa [z] using u.resolve_left ny
      have nx : x≠0 := by intro e;rw [z,e] at h;norm_num at h
      simpa [z] using v.resolve_left nx
    have z := not_or.mp z
    have d := u.resolve_left z.2
    have e := v.resolve_left z.1
    field_simp at d e
    have eq : x^2=y^2 := by linarith
    have log : Real.log r= -1 := by
      apply mul_right_cancel₀ pos.ne'
      linarith [show r=x^2+y^2 from rfl]
    exact .inr ⟨eq,by rw [← log,Real.exp_log pos]⟩
  rintro (⟨z,k⟩|⟨eq,k⟩)
  · rcases z with z|z <;> simp [k,z]
  have l : Real.log r= -1 := by rw [k,Real.log_exp]
  rw [l]
  constructor <;> right <;> field_simp <;> linarith [show r=x^2+y^2 from rfl]

-- 487:45-56 Each sign flip negates the value; simultaneous reversal preserves it. At unit axis points small transverse displacements have opposite signs.
theorem p487_l45 (x y : ℝ) : let g := fun a b : ℝ => a*b*Real.log (a^2+b^2)
    g (-x) y = -g x y ∧ g x (-y) = -g x y ∧ g (-x) (-y) = g x y ∧
    (0 < y → 0 < g 1 y ∧ g 1 (-y) < 0) := by
  simp only [neg_sq,neg_mul,mul_neg,neg_neg,one_mul,one_pow,true_and]; intro h
  have e := Real.log_pos (show 1 < 1+y^2 by nlinarith)
  exact ⟨by positivity,by simpa using mul_pos h e⟩

-- 487:64-70 At x=1,y=0 changing h from zero to one alters the logarithm.
theorem p487_l64_obstruction : Real.log (1^2+(0:ℝ)^2) ≠ Real.log (1^2+(1:ℝ)^2) := by norm_num; exact (Real.log_pos (by norm_num)).ne

-- 487:57-76 Differentiating the first row gives pure and mixed entries with y²; symmetry gives the other diagonal.
theorem p487_l64_corrected (x y : ℝ) (h : x^2+y^2 ≠ 0) :
    HasDerivAt (fun t => y*Real.log (t^2+y^2)+2*t^2*y/(t^2+y^2))
      (6*x*y/(x^2+y^2)-4*x^3*y/(x^2+y^2)^2) x ∧
    HasDerivAt (fun t => t*Real.log (x^2+t^2)+2*x^2*t/(x^2+t^2))
      (Real.log (x^2+y^2)+2-4*x^2*y^2/(x^2+y^2)^2) y := by
  constructor
  · have d := ((hasDerivAt_id' x).pow 2).add_const (y^2)
    convert! ((d.log h).const_mul y).add (((((hasDerivAt_id' x).pow 2).const_mul 2).mul_const y).div d h) using 1
    simp only [Pi.pow_apply,Pi.add_apply]; field_simp; ring
  have d := ((hasDerivAt_id' y).pow 2).const_add (x^2)
  convert! ((hasDerivAt_id' y).mul (d.log h)).add (((hasDerivAt_id' y).const_mul (2*x^2)).div d h) using 1
  simp only [Pi.pow_apply,Pi.add_apply]; field_simp; ring

-- 487:77-488:21 The unit disk bound is attained on the equal-sign and opposite-sign diagonals respectively.
theorem p487_l77 (x y : ℝ) (h : 0<x^2+y^2) (k : x^2+y^2 < 1) :
    let r := x^2+y^2
    let f := x*y*Real.log r;
    -Real.exp (-1)/2 ≤ f ∧ f ≤ Real.exp (-1)/2 ∧
    (r=Real.exp (-1) → (y=x → f= -Real.exp (-1)/2) ∧ (y= -x → f=Real.exp (-1)/2)) := by
  intro r f
  have pos : 0 < r := h
  have l : Real.log r < 0 := Real.log_neg pos k
  have e := Real.log_le_sub_one_of_pos (show 0 < Real.exp (-1)/r by positivity)
  rw [Real.log_div (Real.exp_pos _).ne' pos.ne',Real.log_exp] at e
  have b := (le_div_iff₀ pos).mp (show -Real.log r ≤ Real.exp (-1)/r by linarith)
  have u := mul_le_mul_of_nonpos_right (show 2*x*y ≤ r by unfold r; nlinarith [sq_nonneg (x-y)]) l.le
  have v := mul_le_mul_of_nonpos_right (show -2*x*y ≤ r by unfold r; nlinarith [sq_nonneg (x+y)]) l.le
  unfold f
  refine ⟨by nlinarith,by nlinarith,fun d => ?_⟩
  rw [d,Real.log_exp,← d]
  unfold r; constructor <;> intro j <;> rw [j] <;> ring

-- 487:77-488:21 At the diagonal critical points the Hessian is 2σI for y=σx.
theorem p487_l77_hessian (x σ : ℝ) (s : σ^2=1) (h : 2*x^2=Real.exp (-1)) :
    let y := σ*x
    let r := x^2+y^2
    6*x*y/r-4*x^3*y/r^2=2*σ ∧ Real.log r+2-4*x^2*y^2/r^2=0 ∧ 6*x*y/r-4*x*y^3/r^2=2*σ := by
  intro y r
  have a : y^2=x^2 := by unfold y; rw [mul_pow,s,one_mul]
  have b : r=2*x^2 := by unfold r;rw [a];ring
  have l : Real.log r = -1 := by rw [b,h,Real.log_exp]
  have n : x≠0 := by intro e; rw [e] at h; norm_num at h;linarith [Real.exp_pos (-1)]
  rw [l,b,a,show y^3=y*x^2 by rw [← a];ring]
  unfold y; refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

-- 488:22-27 A relative extremum occurs at a boundary point or satisfies the interior alternatives.
theorem remark_8_4_3 {G : Set (Point m)} (hx : x ∈ G) (e : IsLocalMinOn f G x ∨ IsLocalMaxOn f G x) :
    x ∈ frontier G ∨ ¬ DifferentiableAt ℝ f x ∨ HasFDerivAt f (0 : Point m →L[ℝ] ℝ) x := by
  by_cases h : x ∈ interior G
  · right; apply p483_l56; simpa [IsLocalMinOn,IsLocalMaxOn,IsLocalExtr,IsExtrFilter,IsLocalMin,IsLocalMax,
      nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp h)] using e
  exact .inl ⟨subset_closure hx,h⟩

-- 488:28-35 An attained minimum on the whole space must be the unique stationary point, irrespective of upper unboundedness.
theorem p488_l28 (h : ∃ y, ∀ z, f y ≤ f z) (u : ∀ y, fderiv ℝ f y = 0 → y = x) : ∀ z, f x ≤ f z := by
  obtain ⟨y,hy⟩ := h
  rwa [← u y (IsLocalMin.fderiv_eq_zero (Eventually.of_forall hy))]

-- 488:36-46 Positive masses and reversed relative velocity select the central elastic collision branch, conserving momentum and twice kinetic energy.
theorem example_8_4_5 (a b u v : ℝ) (ha : 0<a) (hb : 0<b) :
    let p := ((a-b)*u+2*b*v)/(a+b)
    let q := ((b-a)*v+2*a*u)/(a+b)
    a*p+b*q = a*u+b*v ∧ a*p^2+b*q^2 = a*u^2+b*v^2 ∧ p-q = v-u := by
  dsimp; refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

-- 488:47-53 For nonnegative incident speed and target mass between zero and incident positive mass the transferred speed lies between V and 2V.
theorem p488_l47 (m M V : ℝ) (hm : 0≤m) (h : m≤M) (hM : 0<M) (hv : 0≤V) :
    V ≤ 2*M/(m+M)*V ∧ 2*M/(m+M)*V ≤ 2*V := by
  have d : 0 < m+M := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ d,div_le_iff₀ d]; constructor <;> nlinarith

-- 488:54-489:30 n intermediate masses give n+1 transfers; the factor 2 occurs at every collision.
theorem p488_l54 (a : ℕ → ℝ) (n : ℕ) (V : ℝ) :
    (∏ i ∈ Finset.range (n+1), 2*a (i+1)/(a i + a (i+1))) * V =
      2^(n+1)*(∏ i ∈ Finset.range (n+1), a (i+1)/(a i + a (i+1))) * V := by
  simp_rw [mul_div_assoc,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]

-- 489:31-45 The two adjacent nonconstant factors have zero derivative exactly at the geometric mean; equivalently adjacent ratios agree.
theorem p489_l31 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    HasDerivAt (fun t => t/(a+t)*(c/(t+c))) 0 b ↔ a*c=b^2 := by
  have d := ((hasDerivAt_id' b).div ((hasDerivAt_id' b).const_add a) (by positivity)).mul
    ((hasDerivAt_const b c).div ((hasDerivAt_id' b).add_const c) (by positivity))
  constructor
  · intro h; have e := h.unique d; simp only [Pi.div_apply] at e; field_simp at e; apply mul_left_cancel₀ hc.ne'; linear_combination -e
  · intro h; convert! d using 1; simp only [Pi.div_apply]; field_simp; linear_combination -c*h

-- 489:46-60 Constant successive ratio q gives the displayed speed, including one transfer; maximality is treated in Exercise 9.
theorem p489_l46 (n : ℕ) (q V : ℝ) : (∏ _i ∈ Finset.range (n+1), 2*q/(1+q))*V = (2*q/(1+q))^(n+1)*V := by simp [div_pow]

-- 489:61-63 As the mass ratio root q diverges the speed tends to 2^(n+1)V.
theorem p489_l61 (n : ℕ) (V : ℝ) : Tendsto (fun q : ℝ => (2*q/(1+q))^(n+1)*V) atTop (𝓝 (2^(n+1)*V)) := by
  have e : Tendsto (fun q : ℝ => 2*q/(1+q)) atTop (𝓝 2) := by
    have t := (tendsto_const_nhds (x := (2:ℝ))).div
      (tendsto_inv_atTop_zero.add_const (1:ℝ)) (by norm_num)
    simp only [zero_add,div_one] at t
    apply t.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with q h; change 2/(q⁻¹+1) = 2*q/(1+q); field_simp
  exact (e.pow _).mul_const _

abbrev InteriorExtremumTests := @definition_8_4_1
abbrev InteriorFermatAlternative := @definition_8_4_2
abbrev FermatAlongAxes := @theorem_8_4_5
abbrev FlatCoordinateCube := @p483_l43
abbrev ExtremumCandidates := @p483_l56
abbrev DeficientJacobianPoint := @definition_8_4_3
abbrev ScalarStationarity := @p484_l07
abbrev StationaryHessian := @p484_l15
abbrev StationaryPeanoModel := @p484_l27
abbrev UniformQuadraticBound := @p484_l55
abbrev DefiniteHessian := @theorem_8_4_6_a
abbrev IndefiniteHessian := @theorem_8_4_6_b
abbrev QuarticStationary := @example_8_4_3
abbrev QuarticClassification := @p486_l14
abbrev SylvesterCriterion := @remark_8_4_2
abbrev LogStationaryLocus := @example_8_4_4
abbrev LogParity := @p487_l45
abbrev FreeMixedVariable := @p487_l64_obstruction
abbrev LogSecondPartials := @p487_l64_corrected
abbrev DiskLogExtrema := @p487_l77
abbrev LogDiagonalHessian := @p487_l77_hessian
abbrev BoundaryCandidates := @remark_8_4_3
abbrev UniqueCandidate := @p488_l28
abbrev ElasticExchange := @example_8_4_5
abbrev RestingBall := @p488_l47
abbrev VelocityCascade := @p488_l54
abbrev HuygensStationary := @p489_l31
abbrev GeometricSpeed := @p489_l46
abbrev LightTargetLimit := @p489_l61

end
end Zorich.MathematicalAnalysis1.Chapter08
