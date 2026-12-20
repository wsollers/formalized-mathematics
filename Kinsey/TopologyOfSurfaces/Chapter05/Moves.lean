import Kinsey.TopologyOfSurfaces.Chapter05.Cells
import Kinsey.TopologyOfSurfaces.Chapter04.Polygons
import Kinsey.TopologyOfSurfaces.Chapter04.Sums
import Mathlib.Tactic.FinCases

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04

structure Census where
  v : ℕ
  e : ℕ
  f : ℕ
  deriving DecidableEq

def Census.chi (a : Census) := euler a.v a.e a.f

inductive Move : Census → Census → Prop
  | diagonal (v e f) : Move ⟨v,e,f⟩ ⟨v,e+1,f+1⟩
  | spoke (v e f) : Move ⟨v,e,f⟩ ⟨v+1,e+1,f⟩
  | bisect (v e f) : Move ⟨v,e,f⟩ ⟨v+1,e+1,f⟩

theorem p111_l12 {a b} (h : Move a b) : a.chi = b.chi := by
  cases h <;> simp only [Census.chi,euler] <;> omega
abbrev ThreeElementaryCountChanges := @p111_l12

theorem p112_l09 {a b} (h : Relation.EqvGen Move a b) : a.chi = b.chi := by
  induction h with
  | rel _ _ h => exact p111_l12 h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh
abbrev EulerAlongMovesAndInverses := @p112_l09

/-- A state lists the active cyclic face first. A spoke visits the new
center and returns. Each diagonal then cuts off the first small triangle. -/
inductive FanStep : List (List ℕ) → List (List ℕ) → Prop
  | rotate (l r : List ℕ) : FanStep [l ++ r] [r ++ l]
  | split (l r : List ℕ) (a b w : ℕ) :
      FanStep [l ++ a :: b :: r] [l ++ a :: w :: b :: r]
  | close (l : List ℕ) (a z : ℕ) :
      FanStep [a :: l] [a :: (l ++ [a,z])]
  | slice (a b : ℕ) (l : List ℕ) (z : ℕ) (t : List (List ℕ)) :
      FanStep ((a :: b :: (l ++ [z])) :: t) ((b :: (l ++ [z])) :: [a,b,z] :: t)

theorem exercise_5_9 :
    Relation.ReflTransGen FanStep [[0,1,2]]
      [[5,0,6],[2,5,6],[4,2,6],[1,4,6],[3,1,6],[0,3,6]] ∧
    Relation.EqvGen Move ⟨3,3,1⟩ ⟨7,12,6⟩ := by
  constructor
  · have h := Relation.ReflTransGen.single (FanStep.split [] [2] 0 1 3)
    have h := h.tail (FanStep.split [0,3] [] 1 2 4)
    -- Rotate the last bisection to the closing side by choosing its initial endpoint.
    have h' : Relation.ReflTransGen FanStep [[2,0,3,1,4]] [[2,5,0,3,1,4]] :=
      .single (.split [] [3,1,4] 2 0 5)
    have h := h.tail (FanStep.rotate [0,3,1,4] [2])
    have h := (h.trans h').tail (FanStep.rotate [2,5] [0,3,1,4])
    have h := h.tail (FanStep.close [3,1,4,2,5] 0 6)
    have h := h.tail (FanStep.slice 0 3 [1,4,2,5,0] 6 _)
    have h := h.tail (FanStep.slice 3 1 [4,2,5,0] 6 _)
    have h := h.tail (FanStep.slice 1 4 [2,5,0] 6 _)
    have h := h.tail (FanStep.slice 4 2 [5,0] 6 _)
    exact h.tail (FanStep.slice 2 5 [0] 6 _)
  · have step {a b} (h : Move a b) : Relation.EqvGen Move a b := .rel _ _ h
    exact .trans _ _ _ (step (.bisect 3 3 1))
      (.trans _ _ _ (step (.bisect 4 4 1))
      (.trans _ _ _ (step (.bisect 5 5 1))
      (.trans _ _ _ (step (.spoke 6 6 1))
      (.trans _ _ _ (step (.diagonal 7 7 1))
      (.trans _ _ _ (step (.diagonal 7 8 2))
      (.trans _ _ _ (step (.diagonal 7 9 3))
      (.trans _ _ _ (step (.diagonal 7 10 4)) (step (.diagonal 7 11 5)))))))))
abbrev TriangleSubdivisionSequence := exercise_5_9

def squareCensus (side corner : Fin 4 → Fin 4) : Census :=
  ⟨(Finset.univ.image corner).card,(Finset.univ.image side).card,1⟩

def Classes (p : Pairs 4) (q : Fin 4 → Fin 4) :=
  ∀ i j, identified p i j ↔ q i = q j

private lemma classes {p : Pairs 4} {q : Fin 4 → Fin 4} (h : fits q p)
    (rep : ∀ (B : Type) (c : Fin 4 → B), fits c p → ∀ i, c i = c (q i)) :
    Classes p q := by
  refine fun i j => ⟨fun e => e _ q h,fun e B c hc => ?_⟩
  exact (rep B c hc i).trans ((congrArg c e).trans (rep B c hc j).symm)

private lemma twoSeams : Classes [(0,2),(1,3)] ![0,1,0,1] := by
  apply classes (by simp [fits])
  intro B c h i
  simp only [fits] at h
  fin_cases i <;> simp <;> grind

private lemma oneSeam : Classes [(1,3)] ![0,1,2,1] := by
  apply classes (by simp [fits])
  intro B c h i
  simp only [fits] at h
  fin_cases i <;> simp <;> grind

theorem exercise_5_7_torus :
    Classes [(0,2),(1,3)] ![0,1,0,1] ∧
    Classes [(0,3),(1,2),(1,0),(2,3)] ![0,0,0,0] ∧
    (squareCensus ![0,1,0,1] ![0,0,0,0]).chi = 0 := by
  refine ⟨twoSeams,classes (by simp [fits]) ?_,by decide⟩
  intro B c h i
  simp only [fits] at h
  fin_cases i <;> simp <;> grind
abbrev TorusEuler := exercise_5_7_torus

theorem exercise_5_7_projective :
    Classes [(0,2),(1,3)] ![0,1,0,1] ∧
    Classes [(0,2),(1,3),(1,3),(2,0)] ![0,1,0,1] ∧
    (squareCensus ![0,1,0,1] ![0,1,0,1]).chi = 1 := by
  refine ⟨twoSeams,classes (by simp [fits]) ?_,by decide⟩
  intro B c h i
  simp only [fits] at h
  fin_cases i <;> simp <;> grind
abbrev ProjectiveEuler := exercise_5_7_projective

theorem exercise_5_7_klein :
    Classes [(0,2),(1,3)] ![0,1,0,1] ∧
    Classes [(0,2),(1,3),(1,0),(2,3)] ![0,0,0,0] ∧
    (squareCensus ![0,1,0,1] ![0,0,0,0]).chi = 0 := by
  refine ⟨twoSeams,classes (by simp [fits]) ?_,by decide⟩
  intro B c h i
  simp only [fits] at h
  fin_cases i <;> simp <;> grind
abbrev KleinEuler := exercise_5_7_klein

theorem exercise_5_7_cylinder :
    Classes [(1,3)] ![0,1,2,1] ∧ Classes [(1,0),(2,3)] ![0,0,2,2] ∧
    (squareCensus ![0,1,2,1] ![0,0,2,2]).chi = 0 := by
  refine ⟨oneSeam,classes (by simp [fits]) ?_,by decide⟩
  intro B c h i
  simp only [fits] at h
  fin_cases i <;> simp <;> grind
abbrev CylinderEuler := exercise_5_7_cylinder

theorem exercise_5_7_band :
    Classes [(1,3)] ![0,1,2,1] ∧ Classes [(1,3),(2,0)] ![0,1,0,1] ∧
    (squareCensus ![0,1,2,1] ![0,1,0,1]).chi = 0 := by
  refine ⟨oneSeam,classes (by simp [fits]) ?_,by decide⟩
  intro B c h i
  simp only [fits] at h
  fin_cases i <;> simp <;> grind
abbrev TwistedBandEuler := exercise_5_7_band

theorem table_5_2 (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    euler 2 1 1 = 2 ∧ euler 1 ((HandleWord n).length / 2) 1 = 2 - 2*(n : ℤ) ∧
    euler 1 ((CrosscapWord m).length / 2) 1 = 2 - (m : ℤ) := by
  rw [(p076_l05 n).1,(p076_l05 m).2]
  unfold euler
  omega
abbrev StandardWordEulerTable := table_5_2

theorem exercise_5_10_17_3 :
    euler 7 6 1 = 2 ∧ Nonempty (Quotient (Setoid.ker zipper) ≃ₜ Chapter01.Globe) :=
  ⟨by decide,exercise_4_17_3.2⟩
abbrev NestedFoldsReclassified := exercise_5_10_17_3

theorem exercise_5_11_1_cells (v e f w d g k : ℕ) :
    euler (v+w+k) (e+d+k) (f+g) =
      euler (v+k) (e+k) (f+1) + euler (w+k) (d+k) (g+1) - 2 := by
  unfold euler; omega
abbrev SumAlongMatchedPolygonBoundaries := exercise_5_11_1_cells

def joined (a : ℤ) : ℕ → ℤ
  | 0 => 2
  | n+1 => joined a n + a - 2

theorem exercise_5_11_2 (n : ℕ) :
    joined 0 n = 2 - 2*(n : ℤ) ∧ joined 1 n = 2 - (n : ℤ) := by
  induction n with
  | zero => simp [joined]
  | succ n ih => rw [joined,joined,ih.1,ih.2]; omega
abbrev IteratedSumCharacteristics := exercise_5_11_2

end Kinsey.TopologyOfSurfaces.Chapter05
