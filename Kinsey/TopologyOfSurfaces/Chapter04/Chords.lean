import Kinsey.TopologyOfSurfaces.Chapter04.Boundary
import Kinsey.TopologyOfSurfaces.Chapter04.Incidence

namespace Kinsey.TopologyOfSurfaces.Chapter04

private lemma obstruction {m n : ℕ} (L : Mesh m n) (a b c d : Fin n)
    (i j k l : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbd : b ≠ d) (hij : i ≠ j)
    (hi : a ∈ L i ∧ b ∈ L i) (hj : a ∈ L j ∧ b ∈ L j)
    (hk : ∀ t, a ∈ L t ∧ c ∈ L t ↔ t = k)
    (hl : ∀ t, b ∈ L t ∧ d ∈ L t ↔ t = l) : ¬ noChord L := by
  have ha : rimVertex L a := by
    refine ⟨{a,c},⟨by simp [hac],k,?_⟩,by simp⟩
    ext t
    simpa [edgeStar] using hk t
  have hb : rimVertex L b := by
    refine ⟨{b,d},⟨by simp [hbd],l,?_⟩,by simp⟩
    ext t
    simpa [edgeStar] using hl t
  have mem (t : Fin m) : t ∈ edgeStar L {a,b} ↔ a ∈ L t ∧ b ∈ L t := by
    simp [edgeStar]
  intro h
  obtain ⟨_,p,hp⟩ := h {a,b} (by simp [hab]) ⟨i,(mem i).mpr hi⟩ (by simp [ha,hb])
  have x := (mem i).mpr hi
  have y := (mem j).mpr hj
  rw [hp,Set.mem_singleton_iff] at x y
  exact hij (x.trans y.symm)

def punctured₁ : Mesh 9 9 :=
  ![{0,1,6},{1,6,7},{1,2,7},{2,3,7},{3,7,8},{3,4,8},{6,7,8},{0,6,8},{4,5,8}]

theorem p095_l05_chord : ¬ noChord punctured₁ := by
  apply obstruction punctured₁ 3 8 4 5 4 5 5 8 <;> decide
abbrev FirstBoundaryMeshHasChord := p095_l05_chord

def punctured₂ : Mesh 10 10 :=
  ![{0,3,7},{0,3,5},{0,5,6},{2,5,6},{2,5,8},{2,8,9},{1,8,9},{1,4,9},{1,4,7},{3,4,7}]

theorem p095_l06_chord : ¬ noChord punctured₂ := by
  apply obstruction punctured₂ 0 3 7 5 0 1 0 1 <;> decide
abbrev SecondBoundaryMeshHasChord := p095_l06_chord

def punctured₄ : Mesh 15 10 :=
  ![{2,3,7},{1,2,7},{1,6,7},{5,6,9},{2,4,9},{1,2,9},{1,8,9},{0,1,8},
    {0,5,8},{5,7,8},{4,5,7},{2,3,4},{4,5,9},{3,4,7},{1,5,6}]

theorem p095_l11_chord : ¬ noChord punctured₄ := by
  apply obstruction punctured₄ 5 9 1 6 3 12 14 3 <;> decide
abbrev FourthBoundaryMeshHasChord := p095_l11_chord

end Kinsey.TopologyOfSurfaces.Chapter04
