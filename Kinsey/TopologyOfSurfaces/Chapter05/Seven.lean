import Kinsey.TopologyOfSurfaces.Chapter05.Heawood
import Mathlib.Tactic.FinCases

namespace Kinsey.TopologyOfSurfaces.Chapter05

namespace Seven
open Finset

abbrev Country := Fin 7
abbrev Joint := Country × Bool
abbrev Border := Country × Fin 3

/-- Representatives for the unordered pairs are the three positive
steps in the cyclic group of order seven. `false` and `true` distinguish
the two orbits of triangles of `cyclicSeven`. -/
def countries : Links Country Border := fun (i,j) b =>
  if b then i + ![1,2,3] j else i

def joints : Links Joint Border := fun (i,j) b =>
  if b then (![i-2,i,i] j,true) else (![i,i-1,i] j,false)

private lemma onCycle (p : Country → Prop) (h : ∀ i, p i = p (i+1)) (i : Country) :
    p i = p 0 := by
  have a : p 0 = p 1 := h 0
  have b : p 1 = p 2 := h 1
  have c : p 2 = p 3 := h 2
  have d : p 3 = p 4 := h 3
  have e : p 4 = p 5 := h 4
  have f : p 5 = p 6 := h 5
  fin_cases i <;> grind

private lemma primal : Spans joints univ := by
  refine ⟨⟨(0,false)⟩,fun x y p hp => ?_⟩
  have both (i : Country) : p (i,false) = p (i,true) := hp (i,2) (mem_univ _)
  have step (i : Country) : p (i,false) = p (i+1,false) := by
    have h : p (i+1-1,false) = p (i+1,true) := hp (i+1,1) (mem_univ _)
    rw [(by decide : ∀ j : Country, j+1-1 = j) i] at h
    exact h.trans (both _).symm
  have all (j : Joint) : p j = p (0,false) := by
    obtain ⟨i,b⟩ := j
    cases b
    · exact onCycle (fun a => p (a,false)) step i
    exact (both i).symm.trans (onCycle (fun a => p (a,false)) step i)
  exact (all x).trans (all y).symm

private lemma dual : Spans countries univ := by
  refine ⟨⟨0⟩,fun x y p hp => ?_⟩
  have h (i) : p i = p (i+1) := hp (i,0) (mem_univ _)
  exact (onCycle p h x).trans (onCycle p h y).symm

private def rim (x : Country) : Fin 6 → Border :=
  ![(x,0),(x-2,1),(x-3,2),(x-1,0),(x,1),(x,2)]

private def corner (x : Country) : Fin 6 → Joint :=
  ![(x,false),(x-2,true),(x-3,false),(x-3,true),(x-1,false),(x,true)]

private def step (i : Fin 6) := i+1

private lemma bypass (p : Fin 6 → Prop) (k : Fin 6)
    (h : ∀ i, i ≠ k → p i = p (step i)) : p k = p (step k) := by
  have turns : ∀ i : Fin 6, step i ≠ i ∧ step (step i) ≠ i ∧
      step (step (step i)) ≠ i ∧ step (step (step (step i))) ≠ i ∧
      step (step (step (step (step i)))) ≠ i ∧
      step (step (step (step (step (step i))))) = i := by decide
  obtain ⟨a,b,c,d,e,f⟩ := turns k
  exact ((h _ a).trans ((h _ b).trans ((h _ c).trans ((h _ d).trans
    ((h _ e).trans (congrArg p f)))))).symm

def mapData : RegionData Joint Border Country where
  vertex := joints
  country := countries
  primal := primal
  dual := dual
  circuit := by
    have cover : ∀ x e, single countries x e ↔ ∃ i, rim x i = e := by
      unfold single
      decide
    have uniq : ∀ x i j, rim x i = rim x j → i = j := by decide
    have ends : ∀ x i, (joints (rim x i) false = corner x i ∧
        joints (rim x i) true = corner x (step i)) ∨
        (joints (rim x i) true = corner x i ∧
        joints (rim x i) false = corner x (step i)) := by decide
    intro x p e he cross
    obtain ⟨k,rfl⟩ := (cover x e).mp he
    have turn (i) : p (joints (rim x i) false) = p (joints (rim x i) true) ↔
        p (corner x i) = p (corner x (step i)) := by
      rcases ends x i with ⟨a,b⟩ | ⟨a,b⟩
      · rw [a,b]
      rw [a,b]
      exact eq_comm
    by_contra no
    apply cross
    apply (turn k).mpr
    apply bypass (fun i => p (corner x i)) k
    intro i hi
    apply (turn i).mp
    by_contra hn
    exact no ⟨rim x i,fun eq => hi (uniq x i k eq),(cover x _).mpr ⟨i,rfl⟩,hn⟩

end Seven

theorem theorem_5_22_sharp :
    Seven.mapData.chi = 0 ∧ ∀ k : ℕ, Seven.mapData.p115_l24.Colorable k ↔ 7 ≤ k := by
  have h : Seven.mapData.chi = 0 := by
    simp [RegionData.chi,Seven.Joint,Seven.Border,Seven.Country]
  refine ⟨h,fun k => ⟨?_,fun hk => SimpleGraph.Colorable.mono hk
    (Seven.mapData.theorem_5_22_incidence h)⟩⟩
  have pairs : ∀ x y : Seven.Country, x ≠ y →
      ∃ e, endsOf Seven.countries e = {x,y} := by decide
  rintro ⟨c⟩
  have inj : Function.Injective c := fun {x y} eq =>
    Classical.byContradiction fun ne => c.valid
      (show Seven.mapData.p115_l24.Adj x y from ⟨ne,pairs x y ne⟩) eq
  simpa [Seven.Country] using Fintype.card_le_of_injective c inj
abbrev SharpZeroCharacteristicIncidenceBound := theorem_5_22_sharp

end Kinsey.TopologyOfSurfaces.Chapter05
