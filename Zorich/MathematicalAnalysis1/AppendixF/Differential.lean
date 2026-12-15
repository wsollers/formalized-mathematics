import Zorich.MathematicalAnalysis1.AppendixF.Existence
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Abel

namespace Zorich.MathematicalAnalysis1.AppendixF
noncomputable section
open Filter Topology Set Asymptotics ContinuousLinearMap

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F : X × Y → Z} {a : X} {f : X → Y}

-- The graph characterized in (F.9), recorded as a germ.
structure Branch (F : X × Y → Z) (f : X → Y) (a : X) : Prop where
  cont : ContinuousAt f a
  graph : ∀ᶠ z in 𝓝 (a,f a), F z = 0 ↔ z.2 = f z.1

lemma Branch.of_graph {U : Set X} {V : Set Y} {b : Y} (u : U ∈ 𝓝 a) (v : V ∈ 𝓝 b)
    (base : f a = b) (c : ContinuousAt f a)
    (g : ∀ x y, ((x,y) ∈ U ×ˢ V ∧ F (x,y) = 0) ↔ x ∈ U ∧ y = f x) :
    Branch F f a := by
  refine ⟨c, ?_⟩
  rw [base]
  filter_upwards [prod_mem_nhds u v] with q hq
  exact ⟨fun h => ((g q.1 q.2).mp ⟨hq,h⟩).2, fun h => ((g q.1 q.2).mpr ⟨hq.1,h⟩).2⟩

lemma Branch.roots (b : Branch F f a) : ∀ᶠ x in 𝓝 a, F (x,f x) = 0 :=
  ((tendsto_id.prodMk_nhds b.cont.tendsto).eventually b.graph).mono fun _ h => h.mpr rfl

theorem p612_l21 [CompleteSpace Y] {A : Y →L[ℝ] Z} (i : A.IsInvertible) :
    ∀ᶠ B in 𝓝 A, B.IsInvertible :=
  ContinuousLinearEquiv.isOpen.eventually_mem i
abbrev InvertibleOperatorsFormAnOpenSet := @p612_l21

theorem p612_l12 [CompleteSpace Y] (b : Branch F f a)
    (h : Regular F (a,f a))
    (c : ∀ᶠ z in 𝓝 (a,f a), ContinuousAt F z ∧ ContinuousAt (vertical F) z) :
    ∀ᶠ x in 𝓝 a, Branch F f x ∧ (vertical F (x,f x)).IsInvertible := by
  have t : Tendsto (fun x => (x,f x)) (𝓝 a) (𝓝 (a,f a)) :=
    tendsto_id.prodMk_nhds b.cont.tendsto
  filter_upwards [b.roots, t.eventually c, t.eventually (eventually_eventually_nhds.mpr b.graph),
    t.eventually (eventually_eventually_nhds.mpr h.slices),
    t.eventually (h.vary.eventually (p612_l21 h.unit))] with x r k g d i
  have fresh : Regular F (x,f x) := ⟨r,k.1,d,k.2,i⟩
  obtain ⟨u,U,V,oU,_,m,_,_,base,cu,gu⟩ := equation_f_9 fresh (W := univ) univ_mem
  have t' : Tendsto (fun y => (y,u y)) (𝓝 x) (𝓝 (x,f x)) := by
    simpa only [base,id_eq] using (tendsto_id.prodMk_nhds cu.tendsto)
  have eq : f =ᶠ[𝓝 x] u := by
    filter_upwards [t'.eventually g, oU.mem_nhds m.1] with y hy um
    exact (hy.mp ((gu y (u y)).mpr ⟨um,rfl⟩).2).symm
  exact ⟨⟨cu.congr eq.symm,g⟩,i⟩
abbrev ContinuityByRecentering := @p612_l12

def horizontal (F : X × Y → Z) (p : X × Y) :=
  fderiv ℝ (fun x => F (x,p.2)) p.1

lemma splitDerivative {p : X × Y} (d : DifferentiableAt ℝ F p) :
    HasFDerivAt F ((horizontal F p).coprod (vertical F p)) p := by
  have l : horizontal F p = fderiv ℝ F p ∘L inl ℝ X Y :=
    (d.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv
  have r : vertical F p = fderiv ℝ F p ∘L inr ℝ X Y :=
    (d.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  convert d.hasFDerivAt using 1
  rw [l, r]
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  simp [coprod_apply, comp_apply, ← map_add, inl_apply, inr_apply]

theorem p612_l36 {p : X × Y} (d : DifferentiableAt ℝ F p) :
    (fun z => F z - F p -
      (horizontal F p (z.1-p.1) + vertical F p (z.2-p.2))) =o[𝓝 p]
      (fun z : X × Y => ‖z.1-p.1‖ + ‖z.2-p.2‖) := by
  apply (splitDerivative d).isLittleO.trans_isBigO
  refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun z => ?_⟩
  rw [Prod.norm_def, one_mul, Real.norm_of_nonneg (by positivity)]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
abbrev TwoPartialFirstOrderExpansion := @p612_l36

theorem equation_f_15 (b : Branch F f a) (d : DifferentiableAt ℝ F (a,f a))
    (i : (vertical F (a,f a)).IsInvertible) :
    let A := horizontal F (a,f a)
    let B := vertical F (a,f a)
    let R := fun x => -(A (x-a) + B (f x-f a))
    R =o[𝓝 a] (fun x => ‖x-a‖ + ‖f x-f a‖) ∧
      ∀ x, f x-f a = -(B.inverse (A (x-a))) - B.inverse (R x) := by
  intro A B R
  constructor
  · have t : Tendsto (fun x => (x,f x)) (𝓝 a) (𝓝 (a,f a)) :=
      tendsto_id.prodMk_nhds b.cont.tendsto
    refine ((p612_l36 d).comp_tendsto t).congr' ?_ EventuallyEq.rfl
    filter_upwards [b.roots] with x hx
    simp [Function.comp_def, R, A, B, hx, b.roots.self_of_nhds]
  · intro x
    have h : B.inverse (B (f x-f a)) = f x-f a := i.inverse_apply_self _
    rw [show R x = -(A (x-a) + B (f x-f a)) from rfl, map_neg, map_add, h]
    abel
abbrev SolveLinearizedEquationWithRemainder := @equation_f_15

theorem p613_l22 {A : X →L[ℝ] Z} {B : Y →L[ℝ] Z} {R : X → Z} {s : X → ℝ}
    (h : R =o[𝓝 a] s) :
    (fun x => B.inverse (R x)) =o[𝓝 a] s ∧
      ‖B.inverse ∘L A‖ ≤ ‖B.inverse‖ * ‖A‖ := by
  refine ⟨IsBigO.trans_isLittleO ?_ h, B.inverse.opNorm_comp_le A⟩
  exact isBigO_iff.mpr ⟨‖B.inverse‖, Eventually.of_forall fun x => B.inverse.le_opNorm (R x)⟩
abbrev BoundedInversePreservesSmallErrors := @p613_l22

theorem p613_l58_obstruction :
    let G := fun p : ℝ × ℝ => p.2
    Regular G (0,0) ∧ Branch G (fun _ => 0) 0 ∧ DifferentiableAt ℝ G (0,0) ∧
    horizontal G (0,0) = 0 ∧
    ∀ δ : ℝ, 0 < δ → ∃ x : ℝ, 0 < |x| ∧ |x| < δ ∧
      |(0:ℝ)| ≤ (0+0)/(1-0) * |x| ∧ ¬ (0+0)/(1-0) * |x| < 2*0*|x| := by
  intro G
  have e : vertical G = fun _ => ContinuousLinearMap.id ℝ ℝ :=
    funext fun p => (hasFDerivAt_id (𝕜 := ℝ) p.2).fderiv
  refine ⟨⟨rfl, continuous_snd.continuousAt, Eventually.of_forall fun _ => differentiableAt_id,
    by rw [e]; exact continuousAt_const, by rw [e]; exact ⟨.refl ℝ ℝ,rfl⟩⟩,
    ⟨continuousAt_const, Eventually.of_forall fun _ => Iff.rfl⟩, differentiableAt_snd,
    (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) (0:ℝ)).fderiv, fun δ h => ?_⟩
  refine ⟨δ/2, ?_⟩
  simp [abs_of_pos (half_pos h), half_pos h, half_lt_self h]
abbrev FlatBranchDefeatsStrictDoubleBound := @p613_l58_obstruction

theorem p613_l58_corrected {u v A α : ℝ} (h : v ≤ A*u + α*(u+v)) (k : α < 1) :
    v ≤ (A+α)/(1-α)*u ∧
    (0 < u → α*(1+2*A) < A → (A+α)/(1-α)*u < 2*A*u) ∧
    (0 ≤ u → 0 ≤ v → α ≤ 1/2 → v ≤ (2*A+1)*u) := by
  have p := sub_pos.mpr k
  refine ⟨?_, fun hu e => mul_lt_mul_of_pos_right ((div_lt_iff₀ p).mpr (by nlinarith)) hu, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ p]; nlinarith
  · intro hu hv ha
    nlinarith [mul_le_mul_of_nonneg_right ha (add_nonneg hu hv)]
abbrev AbsorbWithoutDividingBySlope := @p613_l58_corrected

theorem equation_f_14 (b : Branch F f a) (d : DifferentiableAt ℝ F (a,f a))
    (i : (vertical F (a,f a)).IsInvertible) :
    HasFDerivAt f (-((vertical F (a,f a)).inverse ∘L horizontal F (a,f a))) a := by
  let A := horizontal F (a,f a)
  let B := vertical F (a,f a)
  let R := fun x => -(A (x-a) + B (f x-f a))
  let s := fun x => ‖x-a‖ + ‖f x-f a‖
  let L := B.inverse ∘L A
  obtain ⟨h, e⟩ := equation_f_15 b d i
  obtain ⟨small, bound⟩ := p613_l22 (A := A) (B := B) (R := R) (s := s) h
  let C := ‖B.inverse‖ * ‖A‖
  have big : s =O[𝓝 a] (fun x => x-a) := by
    refine isBigO_iff.mpr ⟨2*C+2, ?_⟩
    filter_upwards [small.bound (show (0:ℝ) < 1/2 by norm_num)] with x hx
    have eq : f x-f a = -(L (x-a)) - B.inverse (R x) := e x
    have hs : ‖s x‖ = ‖x-a‖ + ‖f x-f a‖ := Real.norm_of_nonneg (by unfold s; positivity)
    rw [hs] at hx ⊢
    have v : ‖f x-f a‖ ≤ C * ‖x-a‖ + 1/2 * (‖x-a‖ + ‖f x-f a‖) := by
      calc
        _ ≤ ‖-(L (x-a))‖ + ‖B.inverse (R x)‖ := by
          rw [eq]; exact norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_neg]
          exact add_le_add ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))) hx
    linarith [(p613_l58_corrected v (by norm_num)).2.2 (norm_nonneg _) (norm_nonneg _) le_rfl]
  apply HasFDerivAt.of_isLittleO
  refine (small.trans_isBigO big).neg_left.congr_left fun x => ?_
  change -B.inverse (R x) = f x-f a - -(L (x-a))
  rw [show f x-f a = -(L (x-a)) - B.inverse (R x) from e x]
  abel
abbrev PointwiseImplicitDifferential := @equation_f_14

end
end Zorich.MathematicalAnalysis1.AppendixF
