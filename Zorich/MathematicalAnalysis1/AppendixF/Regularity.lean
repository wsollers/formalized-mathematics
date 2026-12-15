import Zorich.MathematicalAnalysis1.AppendixF.Differential
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Zorich.MathematicalAnalysis1.AppendixF
noncomputable section
open Filter Topology Set ContinuousLinearMap
open scoped ContDiff

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {F : X × Y → Z} {a : X} {f : X → Y} {p : X × Y}

def Partials (F : X × Y → Z) (z : X × Y) : Prop :=
  DifferentiableAt ℝ (fun x => F (x,z.2)) z.1 ∧
  DifferentiableAt ℝ (fun y => F (z.1,y)) z.2 ∧
  ContinuousAt (horizontal F) z ∧ ContinuousAt (vertical F) z

lemma partials_total (c : ∀ᶠ z in 𝓝 p, Partials F z) : DifferentiableAt ℝ F p := by
  have r := c.self_of_nhds
  exact (hasStrictFDerivAt_uncurry_coprod (f := fun x y => F (x,y))
    (f₁ := fun x y => horizontal F (x,y)) (f₂ := fun x y => vertical F (x,y))
    (u := p) (c.mono fun _ h => h.1.hasFDerivAt)
    (c.mono fun _ h => h.2.1.hasFDerivAt) r.2.2.1 r.2.2.2).hasFDerivAt.differentiableAt

lemma blockEq (d : DifferentiableAt ℝ F p) :
    horizontal F p = fderiv ℝ F p ∘L inl ℝ X Y ∧
    vertical F p = fderiv ℝ F p ∘L inr ℝ X Y :=
  ⟨(d.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).fderiv,
   (d.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv⟩

lemma smoothBlocks {n : ℕ} (c : ContDiffAt ℝ ((n:ℕ∞ω)+1) F p) :
    ContDiffAt ℝ n (horizontal F) p ∧ ContDiffAt ℝ n (vertical F) p := by
  have dc := c.fderiv_right_succ
  have e := (c.eventually (by simp)).mono (fun _ h => blockEq (h.differentiableAt (by simp)))
  exact ⟨(dc.clm_comp (contDiffAt_const (c := inl ℝ X Y))).congr_of_eventuallyEq
    (e.mono fun _ h => h.1), (dc.clm_comp (contDiffAt_const (c := inr ℝ X Y))).congr_of_eventuallyEq
    (e.mono fun _ h => h.2)⟩

lemma partials_of_one (c : ContDiffAt ℝ 1 F p) : Partials F p := by
  have d := c.differentiableAt_one.hasFDerivAt
  have b := smoothBlocks (n := 0) (by simpa using c : ContDiffAt ℝ ((0:ℕ∞ω)+1) F p)
  exact ⟨(d.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)).differentiableAt,
    (d.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).differentiableAt,
    b.1.continuousAt, b.2.continuousAt⟩

lemma Branch.regular (b : Branch F f a) (i : (vertical F (a,f a)).IsInvertible)
    (c : ∀ᶠ z in 𝓝 (a,f a), Partials F z) : Regular F (a,f a) :=
  ⟨b.roots.self_of_nhds, (partials_total c).continuousAt,
    c.mono fun _ h => h.2.1, c.self_of_nhds.2.2.2, i⟩

variable [CompleteSpace Y]

theorem p613_l96 {A : Y →L[ℝ] Z} (i : A.IsInvertible) :
    ContinuousAt (inverse : (Y →L[ℝ] Z) → Z →L[ℝ] Y) A :=
  (i.contDiffAt_map_inverse (n := 1)).continuousAt
abbrev ContinuityOfOperatorInversion := @p613_l96

def slope (F : X × Y → Z) (f : X → Y) (x : X) :=
  -((vertical F (x,f x)).inverse ∘L horizontal F (x,f x))

theorem equation_f_14_prime (b : Branch F f a) (i : (vertical F (a,f a)).IsInvertible)
    (c : ∀ᶠ z in 𝓝 (a,f a), Partials F z) :
    ∀ᶠ x in 𝓝 a, HasFDerivAt f (slope F f x) x ∧ ContinuousAt (slope F f) x := by
  have k := eventually_eventually_nhds.mpr c
  have e := p612_l12 b (b.regular i c) (k.mono fun _ h =>
    ⟨(partials_total h).continuousAt, h.self_of_nhds.2.2.2⟩)
  filter_upwards [e, (tendsto_id.prodMk_nhds b.cont.tendsto).eventually k] with x hx h
  have g : ContinuousAt (fun t => (t,f t)) x := continuousAt_id.prodMk hx.1.cont
  have p : Partials F (x,f x) := h.self_of_nhds
  exact ⟨equation_f_14 hx.1 (partials_total h) hx.2,
    (((p613_l96 hx.2).comp p.2.2.2).clm_comp p.2.2.1).neg.comp (f := fun t => (t,f t)) g⟩
abbrev ImplicitDifferentialAlongGraph := @equation_f_14_prime

theorem p613_l70 (b : Branch F f a) (i : (vertical F (a,f a)).IsInvertible)
    (c : ∀ᶠ z in 𝓝 (a,f a), Partials F z) : ContDiffAt ℝ 1 f a := by
  have h := equation_f_14_prime b i c
  exact contDiffAt_one_iff.mpr ⟨slope F f, {x | HasFDerivAt f (slope F f x) x ∧
    ContinuousAt (slope F f) x}, h, fun _ hx => hx.2.continuousWithinAt, fun _ hx => hx.1⟩
abbrev ContinuousPartialsGiveContinuousDerivative := @p613_l70

theorem p614_l20 {A : Y →L[ℝ] Z} (i : A.IsInvertible) :
    ContDiffAt ℝ ∞ (inverse : (Y →L[ℝ] Z) → Z →L[ℝ] Y) A :=
  i.contDiffAt_map_inverse
abbrev SmoothOperatorInversion := @p614_l20

-- One more derivative uses the preceding order of the branch, not the new order.
theorem p614_l08 (b : Branch F f a) (i : (vertical F (a,f a)).IsInvertible)
    {n : ℕ} (c : ContDiffAt ℝ ((n:ℕ∞ω)+1) F (a,f a)) (prev : ContDiffAt ℝ n f a) :
    ContDiffAt ℝ ((n:ℕ∞ω)+1) f a := by
  have g : ContDiffAt ℝ n (fun x => (x,f x)) a := contDiffAt_id.prodMk prev
  have blocks := smoothBlocks c
  have sc : ContDiffAt ℝ n (slope F f) a :=
    (((i.contDiffAt_map_inverse (n := n)).comp a (blocks.2.comp a g)).clm_comp
      (blocks.1.comp a g)).neg
  have c₁ : ContDiffAt ℝ 1 F (a,f a) := c.of_le (by simp)
  have h := equation_f_14_prime b i ((c₁.eventually (by simp)).mono fun _ => partials_of_one)
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨slope F f,
    ⟨{x | HasFDerivAt f (slope F f x) x}, h.mono fun _ hx => hx.1, fun _ hx => hx⟩, sc⟩
abbrev DifferentiateTheSlopeFormula := @p614_l08

theorem p614_l05 (b : Branch F f a) (i : (vertical F (a,f a)).IsInvertible)
    {k : ℕ} (hk : 0 < k) (c : ContDiffAt ℝ k F (a,f a)) : ContDiffAt ℝ k f a := by
  induction k with
  | zero => exact False.elim ((lt_irrefl _) hk)
  | succ k ih =>
    cases k with
    | zero =>
      have d : ContDiffAt ℝ 1 F (a,f a) := by simpa using c
      simpa using p613_l70 b i ((d.eventually (by simp)).mono fun _ => partials_of_one)
    | succ k =>
      rw [Nat.cast_succ] at c ⊢
      exact p614_l08 b i c (ih (Nat.succ_pos k) (c.of_le (le_add_of_nonneg_right (by simp))))
abbrev ImplicitFiniteSmoothnessByInduction := @p614_l05

end
end Zorich.MathematicalAnalysis1.AppendixF
