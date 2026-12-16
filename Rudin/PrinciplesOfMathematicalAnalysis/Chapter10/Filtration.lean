import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Poincare

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "d" => definition_10_18
variable {k n : ℕ} {E : Set (R n)}
variable {A : (Fin k → Fin n) → (R n) → ℝ}


variable {B : (Fin (k+1) → Fin n) → (R n) → ℝ} {p : Fin n}

theorem theorem_10_39_later (h : definition_10_34_closed E B)
    (s : ∀ I, ¬StrictMono I → B I = 0)
    (u : ∀ I, (∃ x ∈ E, B I x ≠ 0) → ∀ i, I i ≤ p)
    (I : Fin (k+1) → Fin n) (x : R n) (hx : x ∈ E) (j : Fin n) (hj : j > p) :
    fderiv ℝ (B I) x (vec j) = 0 := by
  let C (L) (y : R n) := fderiv ℝ (B L) y (vec j)
  have c (L) : ContinuousOn (C L) E :=
    ((h.2.1 L).continuousOn_fderiv_of_isOpen h.1 le_rfl).clm_apply continuousOn_const
  have b (L) (e : ¬StrictMono L) : C L = 0 := by
    funext y; simp [C,s L e]
  by_cases a : StrictMono I
  case neg => exact congrFun (b I a) x
  refine theorem_10_15 h.1 c b (helper_value_eq ?_) a hx
  intro y hy W
  simp only [helper_value,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
  unfold C
  rw [← helper_closed_value h hy (vec j) W]
  apply Finset.sum_eq_zero
  intro l _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro L _
  by_cases q : ∃ z ∈ E, B L z ≠ 0
  · have e (i) : L i ≠ j := ne_of_lt (lt_of_le_of_lt (u L q i) hj)
    simp [helper_minor_column,Pi.single_apply,e]
  push Not at q
  have e : B L =ᶠ[𝓝 y] (0 : (R n) → ℝ) := by
    filter_upwards [h.1.mem_nhds hy] with z hz
    exact q z hz
  simp [e.fderiv_eq]
noncomputable abbrev UnusedCoordinateDerivative := @theorem_10_39_later

theorem theorem_10_39_split
    (s : ∀ I, ¬StrictMono I → B I = 0)
    (u : ∀ I, (∃ x ∈ E, B I x ≠ 0) → ∀ i, I i ≤ p)
    (I : Fin (k+1) → Fin n) {x : R n} (hx : x ∈ E) (b : B I x ≠ 0) :
    (∀ i, I i < p) ∨ (I (Fin.last k) = p ∧ ∀ i : Fin k, I i.castSucc < p) := by
  have a : StrictMono I := by
    by_contra h
    exact b (congrFun (s I h) x)
  rcases (u I ⟨x,hx,b⟩ (Fin.last k)).lt_or_eq with l|l
  · exact Or.inl fun i => lt_of_le_of_lt (a.monotone (Fin.le_last i)) l
  exact Or.inr ⟨l,fun i => (a (Fin.castSucc_lt_last i)).trans_eq l⟩
noncomputable abbrev SplitHighestIndex := @theorem_10_39_split

theorem theorem_10_39_primitives (v : Convex ℝ E) (h : definition_10_34_closed E B)
    (s : ∀ I, ¬StrictMono I → B I = 0)
    (u : ∀ I, (∃ x ∈ E, B I x ≠ 0) → ∀ i, I i ≤ p) :
    ∃ G : (Fin (k+1) → Fin n) → (R n) → ℝ, ∀ I,
      ContDiffOn ℝ 1 (G I) E ∧ ∀ x ∈ E,
      fderiv ℝ (G I) x (vec p) = B I x ∧ ∀ j > p, fderiv ℝ (G I) x (vec j) = 0 := by
  choose G c r using fun I => theorem_10_38 h.1 v (h.2.1 I) (theorem_10_39_later h s u I)
  exact ⟨G,fun I => ⟨c I,r I⟩⟩
noncomputable abbrev HighestIndexPrimitives := @theorem_10_39_primitives

open scoped Classical in
def theorem_10_39_beta (p : Fin n) (G : (Fin (k+1) → Fin n) → (R n) → ℝ)
    (I : Fin k → Fin n) :=
  if StrictMono I ∧ (∀ i, I i < p) then G (Fin.snoc I p) else 0
noncomputable abbrev LowerDegreeAuxiliary := @theorem_10_39_beta

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
