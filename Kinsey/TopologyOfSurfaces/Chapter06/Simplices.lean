import Kinsey.TopologyOfSurfaces.Chapter06.Boundary
import Mathlib.GroupTheory.Perm.Sign

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section

open Equiv
variable {V : Type} {n : ℕ}

def p132_l02 (V : Type) (n : ℕ) := Fin (n+1) ↪ V
abbrev OrderedSimplex := p132_l02

def figure_6_14 (p : Perm (Fin (n+1))) := Perm.sign p
abbrev OrientationRelativeToOrder := @figure_6_14

theorem p132_l15 (p : Perm (Fin (n+1))) {i j : Fin (n+1)} (h : i ≠ j) :
    figure_6_14 (p * swap i j) = -figure_6_14 p := by
  simp [figure_6_14,Perm.sign_swap h]
abbrev TranspositionReverses := @p132_l15

theorem p132_l18 (p : Perm (Fin 3)) :
    figure_6_14 (p * swap 0 1 * swap 1 2) = figure_6_14 p := by
  rw [p132_l15 _ (show (1 : Fin 3) ≠ 2 by decide),
    p132_l15 _ (show (0 : Fin 3) ≠ 1 by decide),neg_neg]
abbrev CyclicTriangleOrder := p132_l18

/-- Ordered faces use the inherited order. Internally the empty list
records the final deletion; the actual degree-zero differential is zero. -/
def prepend (v : V) : Chain (List V) →ₗ[ℤ] Chain (List V) :=
  definition_6_7 (fun t => atom (v :: t))

def omissions : List V → Chain (List V)
  | [] => 0
  | v :: t => atom t - prepend v (omissions t)

def deletion (V : Type) := definition_6_7 (omissions (V := V))

def p132_l26 (V : Type) : ℕ → Chain (List V) →ₗ[ℤ] Chain (List V)
  | 0 => 0
  | _+1 => deletion V
abbrev SimplexBoundary := p132_l26

theorem p132_l22 (u v w : V) :
    SimplexBoundary V 2 (atom [u,v,w]) = atom [v,w] - atom [u,w] + atom [u,v] := by
  simp [SimplexBoundary,p132_l26,deletion,omissions,prepend] <;> abel
abbrev ThreeSignedOmissions := @p132_l22

lemma coneIdentity (v : V) :
    (deletion V).comp (prepend v) =
      LinearMap.id - (prepend v).comp (deletion V) := by
  apply cells_ext
  intro t
  simp [deletion,prepend,omissions]

lemma deleteTwice (t : List V) : deletion V (omissions t) = 0 := by
  induction t with
  | nil => simp [omissions]
  | cons v t ih =>
    rw [omissions,map_sub,← LinearMap.comp_apply (deletion V) (prepend v),coneIdentity]
    simp only [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,ih,map_zero,sub_zero]
    simp [deletion]

theorem lemma_6_11 (k : ℕ) (t : List V) :
    SimplexBoundary V k (SimplexBoundary V (k+1) (atom t)) = 0 := by
  cases k with
  | zero => rfl
  | succ k =>
    change deletion V (definition_6_7 omissions (atom t)) = 0
    rw [onAtom,deleteTwice]
abbrev SimplexBoundarySquared := @lemma_6_11

theorem theorem_6_10_ordered (k : ℕ) (c : Chain (List V)) :
    SimplexBoundary V k (SimplexBoundary V (k+1) c) = 0 :=
  onGenerators ((SimplexBoundary V k).comp (SimplexBoundary V (k+1)))
    (lemma_6_11 k) c
abbrev TriangulatedBoundarySquared := @theorem_6_10_ordered

theorem theorem_6_10_subdivision {I J K : Type} (k : ℕ)
    (d : Chain J →ₗ[ℤ] Chain I) (b : Chain K →ₗ[ℤ] Chain J)
    (i : Chain I →ₗ[ℤ] Chain (List V)) (j : Chain J →ₗ[ℤ] Chain (List V))
    (l : Chain K →ₗ[ℤ] Chain (List V)) (hi : Function.Injective i)
    (lower : ∀ t, i (d (atom t)) = SimplexBoundary V k (j (atom t)))
    (upper : ∀ t, j (b (atom t)) = SimplexBoundary V (k+1) (l (atom t)))
    (c : Chain K) : d (b c) = 0 := by
  have h : i.comp d = (SimplexBoundary V k).comp j := cells_ext lower
  have g : j.comp b = (SimplexBoundary V (k+1)).comp l := cells_ext upper
  apply hi
  rw [map_zero,← LinearMap.comp_apply i d,h,LinearMap.comp_apply,
    ← LinearMap.comp_apply j b,g,LinearMap.comp_apply,theorem_6_10_ordered]
abbrev BoundarySquaredViaSubdivision := @theorem_6_10_subdivision

theorem exercise_6_7_0 (v : V) :
    SimplexBoundary V 0 (atom [v]) = 0 ∧ SimplexBoundary V 0 (SimplexBoundary V 0 (atom [v])) = 0 :=
  ⟨rfl,rfl⟩
abbrev PointHasNoSides := @exercise_6_7_0

theorem exercise_6_7_1 (u v : V) :
    SimplexBoundary V 1 (atom [u,v]) = atom [v] - atom [u] ∧
    SimplexBoundary V 0 (atom [v] - atom [u]) = 0 := by
  simp [SimplexBoundary,p132_l26,deletion,omissions,prepend]
abbrev SegmentEndsHaveNoBoundary := @exercise_6_7_1

theorem exercise_6_7_2 (u v w : V) :
    SimplexBoundary V 1 (SimplexBoundary V 2 (atom [u,v,w])) =
      (atom [w] - atom [v]) - (atom [w] - atom [u]) + (atom [v] - atom [u]) ∧
    (atom [w] - atom [v]) - (atom [w] - atom [u]) + (atom [v] - atom [u]) = 0 := by
  rw [p132_l22,map_add,map_sub,(exercise_6_7_1 v w).1,(exercise_6_7_1 u w).1,
    (exercise_6_7_1 u v).1]
  exact ⟨rfl,by abel⟩
abbrev TriangleCornersCancel := @exercise_6_7_2

end
end Kinsey.TopologyOfSurfaces.Chapter06
