import Lebl.BasicAnalysis1.Chapter04.SecantTransfer

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology

variable {I : Set ℝ} {f g F : ℝ → ℝ} {a b c K : ℝ}

theorem boundedSlopes (ord : I.OrdConnected) (df : DerivativesOn f F I)
    (h : ∀ x ∈ I, |F x| ≤ K) : SlopeBound f I K := by
  apply p141_l41.mpr
  have step {x y} (hx : x ∈ I) (hy : y ∈ I) (lt : x < y) : |slope f x y| ≤ K := by
    obtain ⟨z,_,m,e⟩ := segmentIncrement ord df hx hy lt
    rw [slope_def_field,e,mul_div_cancel_right₀ _ (sub_ne_zero.mpr lt.ne')]
    exact h z m
  intro x hx y hy ne
  rw [← slope_def_field]
  rcases ne.lt_or_gt with l|l
  · rw [slope_comm]; exact step hx hy l
  exact step hy hx l

theorem exercise_4_2_3 (df : Differentiable ℝ f) (h : BoundedOn (deriv f) univ) :
    Lip f univ := by
  obtain ⟨K,hK⟩ := h
  exact ⟨K,boundedSlopes ordConnected_univ (fun x _ => (df x).hasDerivAt.hasDerivWithinAt) hK⟩
abbrev BoundedDerivativeLipschitz := @exercise_4_2_3

theorem p169_l51 (h : ∀ x y, |f x-f y| ≤ |x-y|^2) (c : ℝ) : HasDerivAt f 0 c := by
  rw [← hasDerivWithinAt_univ,definition_4_1_1,definition_3_1_3 (clusterReal c)]
  refine fun ε he => ⟨ε,he,fun x hx hxε => ?_⟩
  have p := abs_pos.mpr (sub_ne_zero.mpr (show x ≠ c from hx.2))
  rw [sub_zero,abs_div,div_lt_iff₀ p]
  exact (h x c).trans_lt (by rw [sq]; exact mul_lt_mul_of_pos_right hxε p)
abbrev SuperlinearControlFlat := @p169_l51

theorem exercise_4_2_5 (h : ∀ x y, |f x-f y| ≤ |x-y|^2) : ∃ C, ∀ x, f x = C :=
  ⟨f 0,fun x => proposition_4_2_6 ordConnected_univ
    (fun z _ => (p169_l51 h z).hasDerivWithinAt) (mem_univ x) (mem_univ 0)⟩
abbrev QuadraticControlConstant := @exercise_4_2_5

theorem equalDerivativeDifference (ord : I.OrdConnected)
    (df : DerivativesOn f F I) (dg : DerivativesOn g F I) {x y} (hx : x ∈ I) (hy : y ∈ I) :
    f x - g x = f y - g y := by
  apply proposition_4_2_6 (f := fun t => f t - g t) ord _ hx hy
  intro t ht
  simpa using! (df t ht).sub (dg t ht)

theorem exercise_4_2_8 (ab : a < b) (df : InteriorD f F a b) (dg : InteriorD g F a b) :
    ∃ C, ∀ x ∈ Ioo a b, f x = g x+C := by
  obtain ⟨c,hc⟩ := nonempty_Ioo.mpr ab
  refine ⟨f c-g c,fun x hx => ?_⟩
  linarith [equalDerivativeDifference (F := F) ordConnected_Ioo
    (fun t m => (df t m).hasDerivWithinAt) (fun t m => (dg t m).hasDerivWithinAt) hx hc]
abbrev SameDerivativeUpToConstant := @exercise_4_2_8

theorem exercise_4_2_10 (ab : a < b) (df : DerivativesOn f F (Ioo a b))
    (h : ¬ BoundedOn f (Ioo a b)) : ¬ BoundedOn F (Ioo a b) := by
  rintro ⟨K,k⟩
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr ab
  have lip := boundedSlopes ordConnected_Ioo df k
  refine h ⟨K*(b-a)+|f x|,fun y hy => ?_⟩
  have s : |y-x| ≤ b-a := abs_le.mpr (by constructor <;> linarith [hx.1,hx.2,hy.1,hy.2])
  linarith [abs_sub_abs_le_abs_sub (f y) (f x),lip y hy x hx,
    mul_le_mul_of_nonneg_left s ((abs_nonneg _).trans (k x hx))]
abbrev UnboundedRequiresUnboundedDerivative := @exercise_4_2_10

theorem p169_l73 : Differentiable ℝ (id : ℝ → ℝ) ∧ ¬ BoundedOn id univ ∧
    BoundedOn (deriv (id : ℝ → ℝ)) univ := by
  refine ⟨differentiable_id,?_,1,fun x _ => by simp⟩
  rintro ⟨M,h⟩
  have s : |M+1| ≤ M := h (M+1) (mem_univ _)
  linarith [le_abs_self (M+1)]
abbrev IdentityOnUnboundedDomain := p169_l73

theorem p170_l06 (p : Polynomial ℝ) {x y : ℝ}
    (lt : x < y) (e : p.eval x = p.eval y) : ∃ z ∈ Ioo x y, p.derivative.eval z = 0 :=
  theorem_4_2_3 (f := fun x => p.eval x) (F := fun x => p.derivative.eval x)
    lt (HasDerivAt.continuousOn (fun t _ => exercise_4_1_4 p t))
    (fun t _ => exercise_4_1_4 p t) e
abbrev TwoRootsGiveIntermediateCriticalPoint := @p170_l06

theorem exercise_4_2_11 (p : Polynomial ℝ) (ab : a < b)
    (_ : p.derivative.eval a = 0) (_ : p.derivative.eval b = 0)
    (nz : ∀ x ∈ Ioo a b, p.derivative.eval x ≠ 0) :
    {x ∈ Ioo a b | p.eval x = 0}.Subsingleton := by
  have step {x y} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
      (lt : x < y) (e : p.eval x = p.eval y) : False := by
    obtain ⟨z,m,h⟩ := p170_l06 p lt e
    exact nz z ⟨hx.1.trans m.1,m.2.trans hy.2⟩ h
  rintro x ⟨hx,h⟩ y ⟨hy,k⟩
  rcases lt_trichotomy x y with u|u|u
  · exact (step hx hy u (h.trans k.symm)).elim
  · exact u
  · exact (step hy hx u (k.trans h.symm)).elim
abbrev RootsBetweenConsecutiveCriticalPoints := @exercise_4_2_11

theorem exercise_4_2_12 (a b : ℝ) (f : ℝ → ℝ) :
    ((∀ x, HasDerivAt f a x) ∧ f 0 = b) ↔ f = fun x => a*x+b := by
  constructor
  · rintro ⟨df,h⟩
    funext x
    have s := equalDerivativeDifference (F := fun _ => a) ordConnected_univ
      (fun z _ => (df z).hasDerivWithinAt)
      (fun z _ => (example_4_1_3 a b z).2.hasDerivWithinAt) (mem_univ x) (mem_univ 0)
    simpa [h, sub_eq_zero] using s
  · rintro rfl
    exact ⟨fun x => (example_4_1_3 a b x).2,by simp⟩
abbrev UniqueAffineInitialValueSolution := exercise_4_2_12

end Lebl.BasicAnalysis1.Chapter04
