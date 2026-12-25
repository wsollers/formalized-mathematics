import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.KoebeArea
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Families

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Function Filter Complex Metric
open scoped Topology
namespace Koebe
variable {f g : ℂ → ℂ}

lemma origin : (0:ℂ) ∈ disc := mem_ball_self one_pos

/-- Take a square root with prescribed value one at the origin. -/
lemma squareRoot (hol : DifferentiableOn ℂ g disc)
    (normalized : g 0 = 1) (nonzero : ∀ x ∈ disc, g x ≠ 0) :
    ∃ S : ℂ → ℂ, DifferentiableOn ℂ S disc ∧ S 0 = 1 ∧
      (∀ x ∈ disc, (S x)^2 = g x) ∧ 2*deriv S 0 = deriv g 0 := by
  have simply : IsSimplyConnected disc := by
    letI := (convex_ball (0:ℂ) 1).contractibleSpace ⟨_,origin⟩
    change SimplyConnectedSpace disc
    infer_instance
  obtain ⟨L,analytic,equal⟩ := theorem_B_16 isOpen_ball simply hol nonzero
  let S (x : ℂ) := exp ((L x - L 0)/2)
  have regular : DifferentiableOn ℂ S disc :=
    ((analytic.sub (differentiableOn_const _)).div_const 2).cexp
  have atZero : S 0 = 1 := by simp [S]
  have square (x) (hx : x ∈ disc) : (S x)^2 = g x := by
    have atX : exp (L x) = g x := equal hx
    have start : exp (L 0) = 1 := (equal origin).trans normalized
    unfold S
    rw [pow_two,← exp_add,add_halves,exp_sub,atX,start,div_one]
  refine ⟨S,regular,atZero,square,?_⟩
  have near : (S ^ 2) =ᶠ[𝓝 0] g :=
    mem_of_superset (isOpen_ball.mem_nhds origin) (fun _ i => square _ i)
  have derivative := (regular.differentiableAt (isOpen_ball.mem_nhds origin)).hasDerivAt.pow 2
  rw [← near.deriv_eq,derivative.deriv,atZero]
  norm_num

lemma squareInside {z : ℂ} (inside : z ∈ disc) : z^2 ∈ disc := by
  have less := mem_ball_zero_iff.mp inside
  rw [disc,mem_ball_zero_iff,norm_pow,sq]
  exact (mul_le_of_le_one_right (norm_nonneg _) less.le).trans_lt less

lemma squareOffZero {z : ℂ} (inside : z ∈ punctured) : z^2 ∈ punctured :=
  ⟨squareInside inside.1,pow_ne_zero 2 inside.2⟩

/-- Form the odd function S(z²)/z. Its square is g(z²)/z², so
injectivity follows by separating the two square roots using oddness.
The analytic part after removing 1/z has first coefficient S′(0). -/
lemma coefficient (hol : DifferentiableOn ℂ g disc)
    (normalized : g 0 = 1) (nonzero : ∀ x ∈ disc, g x ≠ 0)
    (injective : InjOn (fun x => g x / x) punctured) : ‖deriv g 0‖ ≤ 2 := by
  obtain ⟨S,analytic,atZero,square,derivative⟩ := squareRoot hol normalized nonzero
  let h (z : ℂ) := z * dslope S 0 (z^2)
  have divided := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds origin)).mpr analytic
  have inner : DifferentiableOn ℂ (fun z => dslope S 0 (z^2)) disc :=
    divided.comp (differentiableOn_id.pow 2) (fun _ hz => squareInside hz)
  have regular : DifferentiableOn ℂ h disc := differentiableOn_id.mul inner
  have first : deriv h 0 = deriv S 0 := by
    simpa [h,dslope_same] using!
      ((hasDerivAt_id' (0:ℂ)).mul
        (inner.differentiableAt (isOpen_ball.mem_nhds origin)).hasDerivAt).deriv
  have quotient (z : ℂ) (hz : z ∈ punctured) : exterior h z = S (z^2)/z := by
    have nz : z ≠ 0 := hz.2
    unfold exterior h
    rw [dslope_of_ne _ (pow_ne_zero 2 nz),slope_def_field,atZero,sub_zero]
    field_simp
    ring
  have squared (z : ℂ) (hz : z ∈ punctured) : (exterior h z)^2 = g (z^2)/z^2 := by
    rw [quotient z hz,div_pow,square _ (squareInside hz.1)]
  have avoids (z : ℂ) (hz : z ∈ punctured) : exterior h z ≠ 0 := by
    intro vanishes
    have ne := div_ne_zero (nonzero _ (squareInside hz.1))
      (pow_ne_zero 2 (show z ≠ 0 from hz.2))
    apply ne
    rw [← squared z hz,vanishes]
    simp
  have oneToOne : InjOn (exterior h) punctured := by
    intro x hx y hy equal
    have relation : x^2 = y^2 := by
      apply injective (squareOffZero hx) (squareOffZero hy)
      dsimp only
      rw [← squared x hx,← squared y hy,equal]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp relation with same|opposite
    · exact same
    have odd : exterior h x = -exterior h y := by
      rw [quotient x hx,quotient y hy,relation,opposite,div_neg_eq_neg_div]
    exfalso
    apply avoids y hy
    linear_combination (equal.symm.trans odd) / 2
  have bound := firstCoefficient regular avoids oneToOne
  rw [first] at bound
  rw [← derivative,norm_mul,Complex.norm_ofNat]
  linarith

/-- Subtracting a constant from g(z)/z changes the first coefficient
of g by that constant. Apply the estimate before and after the shift. -/
lemma omitted (hol : DifferentiableOn ℂ g disc)
    (normalized : g 0 = 1) (nonzero : ∀ x ∈ disc, g x ≠ 0)
    (injective : InjOn (fun x => g x / x) punctured)
    {c : ℂ} (misses : ∀ x ∈ punctured, g x / x ≠ c) : ‖c‖ ≤ 4 := by
  let shifted (x : ℂ) := g x - c*x
  have analytic : DifferentiableOn ℂ shifted disc := hol.sub (differentiableOn_id.const_mul c)
  have atZero : shifted 0 = 1 := by simp [shifted,normalized]
  have avoids (x) (hx : x ∈ disc) : shifted x ≠ 0 := by
    by_cases zero : x = 0
    · rw [zero,atZero]
      exact one_ne_zero
    exact sub_ne_zero.mpr (fun e => misses x ⟨hx,zero⟩ ((div_eq_iff zero).mpr e))
  have shift (x) (hx : x ∈ punctured) : shifted x / x = g x / x - c := by
    unfold shifted
    rw [sub_div,mul_div_cancel_right₀ _ (show x ≠ 0 from hx.2)]
  have inj : InjOn (fun x => shifted x / x) punctured := by
    intro x hx y hy eq
    dsimp only at eq
    rw [shift x hx,shift y hy] at eq
    exact injective hx hy (sub_left_inj.mp eq)
  have difference : deriv shifted 0 = deriv g 0 - c := by
    simpa only [mul_one] using!
      ((hol.differentiableAt (isOpen_ball.mem_nhds origin)).hasDerivAt.sub
        ((hasDerivAt_id' (0:ℂ)).const_mul c)).deriv
  have after := coefficient analytic atZero avoids inj
  rw [difference] at after
  have before := coefficient hol normalized nonzero injective
  have triangle := norm_sub_le (deriv g 0) (deriv g 0 - c)
  rw [sub_sub_cancel] at triangle
  linarith

end Koebe

open Koebe
local notation "𝔻" => ball (0:ℂ) 1

/-- Koebe's quarter theorem (B.35, p. 214). Supplied proof.
The sharpness statement is proved separately by the Koebe function. -/
theorem theorem_B_35 {f : ℂ → ℂ} (hol : DifferentiableOn ℂ f 𝔻) (injective : InjOn f 𝔻) :
    ball (f 0) (‖deriv f 0‖/4) ⊆ f '' 𝔻 := by
  have regular := Chapter01.p044_l19 isOpen_ball hol injective origin
  -- The quotient g(x)/x is f′(0)/(f(x)−f(0)). A missing value of
  -- f thus gives a missing value for the function with a simple pole.
  let g (x) := deriv f 0 / dslope f 0 x
  have divided := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds origin)).mpr hol
  have unequal (x) (hx : x ∈ punctured) : f x - f 0 ≠ 0 :=
    sub_ne_zero.mpr (fun equal => hx.2 (injective hx.1 origin equal))
  have nonzero (x) (hx : x ∈ disc) : dslope f 0 x ≠ 0 := by
    by_cases center : x = 0
    · rw [center,dslope_same]
      exact regular
    rw [dslope_of_ne _ center,slope_def_field,sub_zero]
    exact div_ne_zero (unequal x ⟨hx,center⟩) center
  have analytic : DifferentiableOn ℂ g disc := (differentiableOn_const _).div divided nonzero
  have normalized : g 0 = 1 := by unfold g; rw [dslope_same,div_self regular]
  have avoids (x) (hx : x ∈ disc) : g x ≠ 0 := div_ne_zero regular (nonzero x hx)
  have reciprocal (x) (hx : x ∈ punctured) :
      g x / x = deriv f 0 / (f x - f 0) := by
    have nx : x ≠ 0 := hx.2
    unfold g
    rw [dslope_of_ne _ nx,slope_def_field,sub_zero,div_div_eq_mul_div,div_right_comm,
      mul_div_cancel_right₀ _ nx]
  have cancel {x y : ℂ} (equal : deriv f 0 / x = deriv f 0 / y) : x = y := by
    rw [div_eq_mul_inv,div_eq_mul_inv] at equal
    exact inv_injective (mul_left_cancel₀ regular equal)
  have inj : InjOn (fun x => g x / x) punctured := by
    intro x hx y hy equal
    dsimp only at equal
    rw [reciprocal x hx,reciprocal y hy] at equal
    exact injective hx.1 hy.1 (sub_left_inj.mp (cancel equal))
  intro w near
  by_contra missing
  have away : w-f 0 ≠ 0 := sub_ne_zero.mpr fun eq => missing ⟨0,origin,eq.symm⟩
  have misses (x) (hx : x ∈ punctured) : g x / x ≠ deriv f 0 / (w-f 0) := by
    rw [reciprocal x hx]
    exact fun equal => missing ⟨x,hx.1,sub_left_inj.mp (cancel equal)⟩
  have estimate := omitted analytic normalized avoids inj misses
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr away)] at estimate
  rw [mem_ball,dist_eq_norm] at near
  linarith

abbrev KoebeQuarterTheorem := @theorem_B_35

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
