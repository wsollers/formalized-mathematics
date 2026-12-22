import Laures.ABasicCourseInTopology.Chapter01.FiniteSpaces
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Fintype.Prod

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open FiniteSpaces

namespace DirectedTriangle
abbrev Point := Fin 3 × Fin 3

/-- Three chains of height three; an extra comparison from each bottom
to the next top gives the cycle a direction. -/
def relation (x y : Point) : Bool :=
  decide ((x.2 = y.2 ∧ x.1 ≤ y.1) ∨ (x.1 = 0 ∧ y.1 = 2 ∧ y.2 = x.2 + 1))

private theorem valid : Valid relation := by decide

def shift (k : Fin 3) : Point ≃ Point where
  toFun x := (x.1,x.2+k)
  invFun x := (x.1,x.2-k)
  left_inv x := by simp
  right_inv x := by simp

abbrev Symmetry := @Homeomorph Point Point (space relation) (space relation)

def rotation (k : Fin 3) : Symmetry := by
  have h : ∀ j, Matches relation relation (shift j) := by decide
  exact realize (shift k) (h k)

private theorem chain : ∀ a b c : Point, a ≠ b → b ≠ c →
    relation a b = true → relation b c = true →
    ∃ j : Fin 3, a = (0,j) ∧ b = (1,j) ∧ c = (2,j) := by decide

private theorem parts (g : Symmetry) (i : Fin 3) :
    ∃ j : Fin 3, ∀ l : Fin 3, g (l,i) = (l,j) := by
  letI : TopologicalSpace Point := space relation
  have m := reflects valid valid g
  obtain ⟨j,h₀,h₁,h₂⟩ := chain (g (0,i)) (g (1,i)) (g (2,i))
    (g.injective.ne (by simp)) (g.injective.ne (by simp))
    (by rw [← m]; simp [relation]) (by rw [← m]; simp [relation])
  refine ⟨j,fun l => ?_⟩
  fin_cases l
  exacts [h₀,h₁,h₂]

theorem bijective : Function.Bijective rotation := by
  letI : TopologicalSpace Point := space relation
  constructor
  · intro i j he
    have h : ((0 : Fin 3),0+i) = (0,0+j) := DFunLike.congr_fun he (0,0)
    simpa using h
  · intro g
    choose f hf using parts g
    have m := reflects valid valid g
    have step (i : Fin 3) : f (i+1) = f i + 1 := by
      have h : relation (0,f i) (2,f (i+1)) = true := by
        rw [← hf,← hf,← m]
        simp [relation]
      have hne : f i ≠ f (i+1) := by
        intro he
        have e : g (0,i) = g (0,i+1) := by rw [hf,hf,he]
        have e' : i = i+1 := congrArg Prod.snd (g.injective e)
        have bad : ∀ j : Fin 3, j ≠ j+1 := by decide
        exact bad i e'
      simpa [relation,hne] using h
    have shift_eq (i : Fin 3) : f i = i + f 0 := by
      fin_cases i
      · simp
      · change f 1 = 1 + f 0
        exact (show f 1 = f 0 + 1 from step 0).trans (add_comm _ _)
      · change f 2 = 2 + f 0
        have e : f 2 = f 1 + 1 := step 1
        have d : f 1 = f 0 + 1 := step 0
        rw [e,d,add_assoc,add_comm (f 0)] <;> rfl
    refine ⟨f 0,?_⟩
    apply DFunLike.ext
    rintro ⟨l,i⟩
    change (l,i + f 0) = g (l,i)
    rw [hf,shift_eq i]

end DirectedTriangle

theorem exercise_1_4_23_b :
    ∃ (X : Type) (t : TopologicalSpace X), Nat.card X = 9 ∧
      Nat.card (@Homeomorph X X t t) = 3 := by
  refine ⟨DirectedTriangle.Point,space DirectedTriangle.relation,?_,?_⟩
  · simp [DirectedTriangle.Point, Nat.card_eq_fintype_card]
  · rw [← Nat.card_eq_of_bijective DirectedTriangle.rotation DirectedTriangle.bijective,
      Nat.card_fin]
abbrev NinePointsThreeSymmetries := exercise_1_4_23_b

end Laures.ABasicCourseInTopology.Chapter01
