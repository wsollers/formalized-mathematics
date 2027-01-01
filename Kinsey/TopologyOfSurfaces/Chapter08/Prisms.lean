import Kinsey.TopologyOfSurfaces.Chapter08.Geometry
import Kinsey.TopologyOfSurfaces.Chapter08.Triangle

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter06 Chapter07
noncomputable section
variable {V : Type}

def top (v : V) := (v,true)
def bottom (v : V) := (v,false)

/-- Top prefix through the pivot, then bottom suffix starting there.
Each shift of the pivot contributes one sign change. -/
def p185_l29 : List V → Chain (List (V × Bool))
  | [] => 0
  | v::t => atom (top v :: bottom v :: t.map bottom) - prepend (top v) (p185_l29 t)
abbrev TopFirstStaircase := @p185_l29

theorem figure_8_9 (v w : V) :
    -p185_l29 [v,w] = atom [top v,top w,bottom w] - atom [top v,bottom v,bottom w] := by
  simp [p185_l29,prepend] <;> abel
abbrev DirectedRectangleTiles := @figure_8_9

theorem figure_8_10 (u v w : V) :
    p185_l29 [u,v,w] = atom [top u,top v,top w,bottom w] -
      atom [top u,top v,bottom v,bottom w] + atom [top u,bottom u,bottom v,bottom w] := by
  simp [p185_l29,prepend] <;> abel
abbrev DirectedTriangularPrismTiles := @figure_8_10

def staircase (V : Type) := definition_6_7 (p185_l29 (V := V))

lemma onPrefix (v : V) (z : Chain (List V)) :
    staircase V (prepend v z) =
      prepend (top v) (prepend (bottom v) (rename bottom z) - staircase V z) := by
  have e : (staircase V).comp (prepend v) =
      (prepend (top v)).comp ((prepend (bottom v)).comp (rename bottom) - staircase V) := by
    apply cells_ext
    intro t
    simp [staircase,p185_l29,prepend,rename]
  exact LinearMap.congr_fun e z

theorem p185_l29_orientation (t : List V) :
    deletion _ (p185_l29 t) = atom (t.map bottom) - atom (t.map top) -
      staircase V (omissions t) := by
  induction t with
  | nil => simp [p185_l29,omissions]
  | cons v t ih =>
    rw [p185_l29,map_sub,← LinearMap.comp_apply (deletion _) (prepend _),coneIdentity,
      LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,ih]
    rw [show deletion _ (atom (top v :: bottom v :: t.map bottom)) =
          omissions (top v :: bottom v :: t.map bottom) by rw [deletion,onAtom],
      omissions,omissions,omissions_map,omissions,map_sub (staircase V),onPrefix]
    simp only [List.map_cons,map_sub,staircase,onAtom,prepend]
    abel
abbrev TopFirstHasReversedEnds := @p185_l29_orientation

-- Sign changed because of Errata Kinsey-022.
def corrected (V : Type) := -staircase V

theorem p185_l29_corrected (t : List V) :
    deletion _ (corrected V (atom t)) = atom (t.map top) - atom (t.map bottom) -
      corrected V (omissions t) := by
  rw [corrected,LinearMap.neg_apply,LinearMap.neg_apply,map_neg,
    show staircase V (atom t) = p185_l29 t from onAtom _ _,p185_l29_orientation]
  abel
abbrev ReverseWholePrismOrientation := @p185_l29_corrected

theorem p185_l29_counterexample :
    deletion _ (p185_l29 [0,1]) ≠ atom [top (0 : ℕ),top 1] - atom [bottom 0,bottom 1] -
      staircase ℕ (omissions [0,1]) := by
  rw [p185_l29_orientation]
  intro e
  have eq := congrArg (fun z : Chain (List (ℕ × Bool)) => z [top 0,top 1]) e
  simp [atom,Finsupp.single_apply,top,bottom] at eq <;> omega
abbrev RectangleEndpointSignObstruction := p185_l29_counterexample

theorem exercise_8_8_2_counterexample :
    deletion _ (p185_l29 [0,1,2]) ≠
      atom [top (0 : ℕ),top 1,top 2] - atom [bottom 0,bottom 1,bottom 2] -
      staircase ℕ (omissions [0,1,2]) := by
  rw [p185_l29_orientation]
  intro e
  have eq := congrArg (fun z : Chain (List (ℕ × Bool)) => z [top 0,top 1,top 2]) e
  simp [atom,Finsupp.single_apply,top,bottom] at eq <;> omega
abbrev TriangularPrismEndpointSignObstruction := exercise_8_8_2_counterexample

theorem exercise_8_8_1 (v w : V) :
    deletion _ (atom [top v,top w,bottom w] - atom [top v,bottom v,bottom w]) =
      atom [top v,top w] - atom [bottom v,bottom w] -
        (-atom [top w,bottom w] - -atom [top v,bottom v]) := by
  simp [deletion,omissions,prepend] <;> abel
abbrev RectangleWithConsistentOrientation := @exercise_8_8_1

theorem exercise_8_8_2_corrected (u v w : V) :
    deletion _ (corrected V (atom [u,v,w])) =
      atom [top u,top v,top w] - atom [bottom u,bottom v,bottom w] -
      corrected V (atom [v,w] - atom [u,w] + atom [u,v]) := by
  rw [p185_l29_corrected]
  simp [omissions,prepend] <;> abel
abbrev TriangularPrismWithConsistentOrientation := @exercise_8_8_2_corrected

def intervalGroup : ℕ → Type
  | 0 => ℤ × ℤ
  | 1 => ℤ
  | _+2 => Null

instance (k : ℕ) : AddCommGroup (intervalGroup k) := by
  match k with
  | 0 => exact inferInstanceAs (AddCommGroup (ℤ × ℤ))
  | 1 => exact inferInstanceAs (AddCommGroup ℤ)
  | _+2 => exact inferInstanceAs (AddCommGroup Null)

def intervalD : ∀ k, intervalGroup (k+1) →ₗ[ℤ] intervalGroup k
  | 0 => side
  | _+1 => 0

def intervalPair : Graded where
  C := intervalGroup
  d := intervalD
  square := by intro k x; exact map_zero (intervalD k)

def collapse : ∀ k, intervalGroup k →ₗ[ℤ] intervalGroup k
  | 0 => sumTwo.prod 0
  | _+1 => 0

def contractLeft : Action intervalPair intervalPair where
  m := collapse
  comm := by
    intro k z
    cases k with
    | zero => change side 0 = (sumTwo (side z),0); simp [side,sumTwo]
    | succ k => exact map_zero _

def keepInterval : Action intervalPair intervalPair where
  m _ := LinearMap.id
  comm _ _ := rfl

def slide : ∀ k, intervalGroup k →ₗ[ℤ] intervalGroup (k+1)
  | 0 => LinearMap.snd ℤ ℤ ℤ
  | _+1 => 0

-- Errata Kinsey-010: `theorem_8_18` states the conclusion for cycles only.
theorem p188_l33_counterexample :
    ChainFunctionHomotopy (fun _ : unitInterval => (0 : unitInterval)) id
      contractLeft keepInterval ∧
    ¬ Homologous (intervalPair.d 1) (keepInterval.m 1 (1 : ℤ))
      (contractLeft.m 1 (1 : ℤ)) := by
  have e : Equations contractLeft keepInterval slide := by
    constructor
    · rintro ⟨x,y⟩
      change (-y,y) = ((x,y) - (x+y,0) : ℤ × ℤ)
      exact Prod.ext (show -y = x - (x+y) by abel) (show y = y - 0 by simp)
    · intro k x
      cases k with
      | zero =>
        change ℤ at x
        change (0 : ℤ) + x = x - 0
        simp
      | succ k =>
        have z : x = 0 := Subsingleton.elim (α := Null) _ _
        rw [z]
        simp
  obtain ⟨A,hA⟩ := cylinderOf e
  constructor
  · exact ⟨⟨continuous_const,contractLeft.comm⟩,⟨continuous_id,keepInterval.comm⟩,
      fun z => z.2 * z.1,A,⟨continuous_snd.mul continuous_fst,A.comm⟩,
      fun x => by simp,hA⟩
  · rintro ⟨z,hz⟩
    change (0 : ℤ) = 1 - 0 at hz
    norm_num at hz
abbrev NoncycleNeedNotDifferByBoundary := p188_l33_counterexample

end
end Kinsey.TopologyOfSurfaces.Chapter08
