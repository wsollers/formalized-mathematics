import Laures.ABasicCourseInTopology.Chapter07.TorusShape
import Laures.ABasicCourseInTopology.Chapter07.Puncture
import Laures.ABasicCourseInTopology.Chapter07.NeckJoin
import Laures.ABasicCourseInTopology.Chapter07.SurfaceWords

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter02 Chapter06 ContinuousMap Topology Set
open scoped unitInterval

/-- Joining two surfaces along a neck multiplies their rim words. -/
theorem Shape.join {X Y F G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group F] [Group G]
    {w : F} {v : G} (S : Shape X w) (T : Shape Y v) (a : Turnable w) (b : Turnable v)
    (n : Neck X Y) :
    Shape (neckSum n) (Monoid.Coprod.inl w * Monoid.Coprod.inr v : Monoid.Coprod F G) := by
  letI := S.t2
  letI := T.t2
  obtain ⟨e,i,d,j,⟨J⟩⟩ := neckJoined S.charts T.charts n
  letI := S.punctured (e middle)
  letI := T.punctured (d middle)
  letI := J.t2
  obtain ⟨D,k,c,R⟩ := J.puncture S.charts T.charts i j (S.rims e i) (T.rims d j)
  obtain ⟨E,h⟩ := straighten w b
  exact Shape.ofDisk (J.charted S.charts T.charts) D k (h ▸ Spells.trans R E) (a.product b)

/-- Adding one index at the end of a finite list of pairs. -/
def lastPair (g : ℕ) : Pairs g ⊕ Bool ≃ Pairs (g+1) where
  toFun := Sum.elim (fun p => (p.1.castSucc,p.2)) fun b => (Fin.last g,b)
  invFun p := Fin.lastCases (motive := fun _ => Pairs g ⊕ Bool) (.inr p.2) (fun i => .inl (i,p.2)) p.1
  left_inv p := by rcases p with ⟨i,b⟩|b <;> simp
  right_inv p := by
    obtain ⟨i,b⟩ := p
    cases i using Fin.lastCases <;> simp

def lastSingle (k : ℕ) : Fin k ⊕ Unit ≃ Fin (k+1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last k
  invFun := Fin.lastCases (motive := fun _ => Fin k ⊕ Unit) (.inr ()) .inl
  left_inv p := by rcases p with i|b <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

theorem handles_succ (g : ℕ) :
    joinFree (lastPair g) (Monoid.Coprod.inl (handles g) *
      Monoid.Coprod.inr (BoundaryWord (FreeGroup.of false) (FreeGroup.of true))) =
      handles (g+1) := by
  rw [map_mul,joinFree_inl,joinFree_inr,handles,handles,map_list_prod,List.map_ofFn,
    List.ofFn_succ_last,List.prod_append,List.prod_singleton]
  congr 1

theorem squares_succ (k : ℕ) :
    joinFree (lastSingle k) (Monoid.Coprod.inl (squares k) *
      Monoid.Coprod.inr (FreeGroup.of () ^ 2)) = squares (k+1) := by
  rw [map_mul,joinFree_inl,joinFree_inr,squares,squares,map_list_prod,List.map_ofFn,
    List.ofFn_succ_last,List.prod_append,List.prod_singleton]
  congr 1

def firstPair : FreeGroup Bool ≃* FreeGroup (Pairs 1) :=
  FreeGroup.freeGroupCongr ((Equiv.uniqueProd Bool (Fin 1)).symm)

theorem handles_one : firstPair (BoundaryWord (FreeGroup.of false) (FreeGroup.of true)) =
    handles 1 := by
  simp [firstPair,handles,BoundaryWord,p155_l25]

def firstSingle : FreeGroup Unit ≃* FreeGroup (Fin 1) :=
  FreeGroup.freeGroupCongr (Equiv.ofUnique Unit (Fin 1))

theorem squares_one : firstSingle (FreeGroup.of () ^ 2) = squares 1 := by
  simp [firstSingle,squares]

theorem handlesTurnable : ∀ g, Turnable (handles (g+1))
  | 0 => handles_one ▸ commutatorTurnable.along firstPair
  | g+1 => handles_succ (g+1) ▸
      ((handlesTurnable g).product commutatorTurnable).along (joinFree (lastPair (g+1)))

theorem squaresTurnable : ∀ k, Turnable (squares (k+1))
  | 0 => squares_one ▸ squareTurnable.along firstSingle
  | k+1 => squares_succ (k+1) ▸
      ((squaresTurnable k).product squareTurnable).along (joinFree (lastSingle (k+1)))

/-- Every orientable model of positive genus has its standard relation as rim word. -/
theorem handleShape {g : ℕ} {X : TopCat} (h : HandleModels (g+1) X) : Shape X (handles (g+1)) := by
  generalize hm : g+1 = m at h
  induction h generalizing g with
  | sphere => omega
  | torus => exact handles_one ▸ torusShape.trans firstPair
  | @attach k X h n ih =>
    have S := ih rfl
    exact handles_succ (k+1) ▸ (S.join torusShape (handlesTurnable k) commutatorTurnable n).trans
      (joinFree (lastPair (k+1)))
end Laures.ABasicCourseInTopology.Chapter07
