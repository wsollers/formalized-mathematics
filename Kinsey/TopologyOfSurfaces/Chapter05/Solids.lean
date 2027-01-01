import Kinsey.TopologyOfSurfaces.Chapter05.PastedFlags
import Kinsey.TopologyOfSurfaces.Chapter05.Polyhedra
import Kinsey.TopologyOfSurfaces.Chapter04.Script
import Kinsey.TopologyOfSurfaces.Chapter04.Spheres

/-! The five Platonic solids: their faces as polygons, pasted along common sides, give spheres. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Function Chapter04 Chapter04.Words

/-- The faces of a solid, given by their vertices in order, as polygons to be pasted. The letter on a
side names its two ends and points from the smaller to the larger. -/
def outline (F : List (List ℕ)) : List Word := F.map fun c => (List.range c.length).map fun i =>
  let a := c.getD i 0
  let b := c.getD ((i+1)%c.length) 0
  ⟨20*min a b+max a b,decide (a < b)⟩

/-- The vertex at which a side starts. -/
def startOf (F : List (List ℕ)) (f : Slice (outline F)) : ℕ := (F.getD f.1.val []).getD f.2.val 0

/-- A list of faces passes when every side is shared by exactly two faces which run along it in opposite
directions, `m` faces meet at each vertex, and the three counts satisfy Euler's formula. -/
def Checks (F : List (List ℕ)) (n m : ℕ) : Prop :=
  outline F ≠ [] ∧ (∀ w ∈ outline F, w.length = n) ∧
  (∀ f, (Finset.univ.filter fun g => (letter (outline F) g).label = (letter (outline F) f).label).card = 2) ∧
  (∀ f g, (letter (outline F) f).label = (letter (outline F) g).label → f = g ∨
    ((letter (outline F) f).along ^^ (letter (outline F) g).along) = true ∧
      startOf F g = startOf F (follow _ f) ∧ startOf F (follow _ g) = startOf F f) ∧
  (∀ f, (Finset.univ.filter fun g => startOf F g = startOf F f).card = m) ∧
  (Finset.univ.image (startOf F)).card+(outline F).length =
    (Finset.univ.image fun f => (letter (outline F) f).label).card+2

instance (F : List (List ℕ)) (n m : ℕ) : Decidable (Checks F n m) := inferInstanceAs (Decidable (_ ∧ _))

/-- Once the faces paste to a sphere, sides starting at the same listed vertex start at the same
point, so that the faces form a regular polyhedron. -/
theorem outline_regular {F : List (List ℕ)} {n m : ℕ} (hn : 0 < n) (h : Checks F n m)
    (e : Pasted (outline F) ≃ₜ Chapter01.Globe) : RegularPile (outline F) n m := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
  have ne : ∀ w ∈ outline F, w ≠ [] := fun w hw k => by
    have := h2 w hw
    rw [k] at this
    exact hn.ne this
  have k := pasted_sphere h1 ne e
  have keep {f g} (k : nook (outline F) f = nook (outline F) g) : startOf F f = startOf F g := by
    let ν (x : Spot (outline F)) : ℕ := if x.2 then startOf F (follow _ x.1) else startOf F x.1
    have hν : ∀ x y, Beside (outline F) x y → ν x = ν y := by
      rintro _ _ (f | @⟨f,g,b,e⟩)
      · rfl
      · rcases h4 f g e with rfl | ⟨e1,e2,e3⟩
        · rw [Bool.xor_self,Bool.xor_false]
        · rw [e1]
          cases b
          · exact e3.symm
          · exact e2.symm
    exact congrArg (Quot.lift ν hν) (place_iff.mp k)
  classical
  let φ : Pasted (outline F) → ℕ := fun p => if c : ∃ f, nook (outline F) f = p then startOf F c.choose else 0
  have hφ (f) : φ (nook (outline F) f) = startOf F f := by
    have c : ∃ g, nook (outline F) g = nook (outline F) f := ⟨f,rfl⟩
    change (if c : _ then _ else _) = _
    rw [dif_pos c]
    exact keep c.choose_spec
  have im : (nooks (outline F)).image φ = Finset.univ.image (startOf F) := by
    ext y
    simp only [Finset.mem_image,nooks,Set.Finite.mem_toFinset,Set.mem_range,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨f,rfl⟩,rfl⟩
      exact ⟨f,(hφ f).symm⟩
    · rintro ⟨f,rfl⟩
      exact ⟨_,⟨f,rfl⟩,hφ f⟩
  have count : ((nooks (outline F)).image φ).card = (nooks (outline F)).card := by
    rw [im]
    have l : labels (outline F) = Finset.univ.image fun f => (letter (outline F) f).label := by
      ext; simp [labels]
    rw [l] at k
    unfold euler at k
    omega
  have inj := Finset.card_image_iff.mp count
  have mem (f) : nook (outline F) f ∈ (nooks (outline F) : Set (Pasted (outline F))) := by
    simp [nooks]
  have same (f g) : nook (outline F) g = nook (outline F) f ↔ startOf F g = startOf F f :=
    ⟨keep,fun k => inj (mem g) (mem f) ((hφ g).trans (k.trans (hφ f).symm))⟩
  refine ⟨h1,h2,fun f => ?_,fun f => ?_⟩
  · convert h3 f
  · rw [Finset.filter_congr fun g _ => same f g]
    convert h5 f

def tetrahedron : List (List ℕ) := [[0,1,2], [0,2,3], [0,3,1], [1,3,2]]

theorem tetrahedron_sphere : Nonempty (Pasted (outline tetrahedron) ≃ₜ Chapter01.Globe) := by
  obtain ⟨e⟩ := run_same (W := outline tetrahedron) (V := [[⟨2,true⟩,⟨2,false⟩]]) [.roll 1, .pick 2, .pick 1, .join 1,
    .roll 1, .pick 2, .pick 1, .join 22, .roll 4, .flip 23, .zip 23, .roll 1, .flip 43, .pick 1, .roll 2, .pick 1,
    .join 43, .roll 3, .zip 3] (by decide +kernel)
  obtain ⟨g⟩ := sphere_word 2
  exact ⟨e.trans g⟩

theorem tetrahedron_checks : Checks tetrahedron 3 3 := by decide +kernel

def cube : List (List ℕ) := [[0,1,5,4], [0,2,3,1], [0,4,6,2], [1,3,7,5], [2,6,7,3], [4,5,7,6]]

theorem cube_sphere : Nonempty (Pasted (outline cube) ≃ₜ Chapter01.Globe) := by
  obtain ⟨e⟩ := run_same (W := outline cube) (V := [[⟨107,true⟩,⟨107,false⟩]]) [.roll 1, .pick 1, .pick 1, .join 1,
    .roll 1, .pick 2, .pick 1, .join 25, .roll 6, .flip 23, .zip 23, .roll 1, .pick 2, .roll 3, .pick 1, .join 67,
    .roll 6, .zip 43, .roll 1, .pick 1, .roll 3, .pick 1, .join 46, .roll 6, .zip 2, .roll 1, .flip 4, .zip 4, .roll
    1, .pick 1, .pick 1, .join 86, .roll 4, .flip 85, .zip 85, .roll 3, .flip 127, .zip 127, .flip 107]
    (by decide +kernel)
  obtain ⟨g⟩ := sphere_word 107
  exact ⟨e.trans g⟩

theorem cube_checks : Checks cube 4 3 := by decide +kernel

def octahedron : List (List ℕ) := [[0,2,4], [0,3,5], [0,4,3], [0,5,2], [1,2,5], [1,3,4], [1,4,2], [1,5,3]]

theorem octahedron_sphere : Nonempty (Pasted (outline octahedron) ≃ₜ Chapter01.Globe) := by
  obtain ⟨e⟩ := run_same (W := outline octahedron) (V := [[⟨64,true⟩,⟨64,false⟩]]) [.roll 1, .pick 3, .pick 1, .join
    2, .roll 1, .pick 5, .roll 2, .pick 1, .join 44, .roll 1, .flip 4, .pick 2, .roll 1, .pick 1, .join 4, .roll 1,
    .pick 1, .pick 1, .join 5, .roll 6, .flip 3, .zip 3, .roll 1, .pick 3, .roll 2, .pick 1, .join 65, .roll 1,
    .flip 45, .pick 1, .roll 2, .pick 1, .join 45, .roll 6, .zip 25, .roll 2, .zip 22, .roll 1, .pick 1, .pick 1,
    .join 24, .roll 3, .flip 23, .zip 23] (by decide +kernel)
  obtain ⟨g⟩ := sphere_word 64
  exact ⟨e.trans g⟩

theorem octahedron_checks : Checks octahedron 3 4 := by decide +kernel

def icosahedron : List (List ℕ) := [[0,2,8], [0,4,6], [0,6,9], [1,3,11], [1,4,10], [1,6,4], [2,5,8], [2,7,5],
    [3,5,7], [3,7,11], [4,8,10], [5,10,8], [6,11,9], [7,9,11], [8,4,0], [9,2,0], [9,7,2], [10,3,1], [10,5,3],
    [11,6,1]]

theorem icosahedron_sphere : Nonempty (Pasted (outline icosahedron) ≃ₜ Chapter01.Globe) := by
  obtain ⟨e⟩ := run_same (W := outline icosahedron) (V := [[⟨24,true⟩,⟨24,false⟩]]) [.roll 1, .pick 15, .roll 2, .pick
    1, .join 2, .roll 1, .pick 6, .pick 1, .join 48, .roll 1, .flip 8, .pick 13, .pick 1, .join 8, .roll 1, .pick 2,
    .pick 1, .join 9, .roll 1, .flip 49, .pick 12, .pick 1, .join 49, .roll 1, .pick 5, .pick 1, .join 45, .roll 8,
    .flip 47, .zip 47, .roll 1, .flip 107, .pick 5, .roll 2, .pick 1, .join 107, .roll 1, .pick 7, .pick 1, .join
    108, .roll 1, .flip 88, .pick 6, .roll 1, .pick 1, .join 88, .roll 9, .flip 170, .zip 170, .roll 1, .flip 90,
    .pick 3, .roll 2, .pick 1, .join 90, .roll 1, .flip 4, .pick 1, .roll 1, .pick 1, .join 4, .roll 1, .flip 6,
    .zip 6, .roll 1, .pick 4, .pick 1, .join 129, .roll 1, .flip 149, .pick 4, .roll 1, .pick 1, .join 149, .roll 9,
    .flip 191, .zip 191, .roll 1, .flip 151, .pick 3, .roll 2, .pick 1, .join 151, .roll 1, .zip 67, .roll 1, .pick
    4, .roll 2, .pick 1, .join 65, .roll 1, .flip 110, .zip 110, .roll 1, .flip 30, .pick 3, .pick 1, .join 30,
    .roll 6, .zip 70, .roll 1, .flip 23, .pick 1, .roll 1, .pick 1, .join 23, .roll 5, .flip 71, .zip 71, .roll 1,
    .flip 31, .pick 2, .pick 1, .join 31, .roll 4, .zip 131, .roll 1, .flip 26, .pick 1, .roll 1, .pick 1, .join 26,
    .roll 3, .zip 86, .flip 24] (by decide +kernel)
  obtain ⟨g⟩ := sphere_word 24
  exact ⟨e.trans g⟩

theorem icosahedron_checks : Checks icosahedron 3 5 := by decide +kernel

def dodecahedron : List (List ℕ) := [[0,8,10,2,16], [0,12,14,4,8], [0,16,18,1,12], [1,18,3,11,9], [2,13,3,18,16],
    [3,13,15,7,11], [4,14,5,19,17], [4,17,6,10,8], [5,9,11,7,19], [6,17,19,7,15], [9,5,14,12,1], [10,6,15,13,2]]

theorem dodecahedron_sphere : Nonempty (Pasted (outline dodecahedron) ≃ₜ Chapter01.Globe) := by
  obtain ⟨e⟩ := run_same (W := outline dodecahedron) (V := [[⟨155,true⟩,⟨155,false⟩]]) [.roll 1, .pick 1, .pick 1,
    .join 8, .roll 1, .pick 6, .roll 4, .pick 1, .join 170, .roll 8, .zip 88, .roll 1, .pick 5, .pick 1, .join 97,
    .roll 9, .flip 94, .zip 94, .roll 1, .flip 114, .pick 7, .roll 2, .pick 1, .join 114, .roll 10, .zip 254, .roll
    1, .flip 32, .pick 1, .roll 4, .pick 1, .join 32, .roll 11, .zip 12, .roll 1, .flip 16, .zip 16, .roll 1, .pick
    2, .roll 4, .pick 1, .join 338, .roll 10, .zip 56, .roll 1, .pick 5, .roll 4, .pick 1, .join 53, .roll 11, .flip
    50, .zip 50, .roll 1, .zip 130, .roll 1, .pick 4, .pick 1, .join 135, .roll 10, .flip 137, .zip 137, .roll 1,
    .flip 359, .zip 359, .roll 1, .flip 159, .pick 3, .roll 4, .pick 1, .join 159, .roll 9, .zip 119, .roll 1, .flip
    109, .zip 109, .roll 1, .pick 1, .roll 4, .pick 1, .join 191, .roll 8, .zip 29, .roll 1, .flip 38, .zip 38,
    .roll 1, .zip 78, .roll 1, .pick 1, .pick 1, .join 71, .roll 5, .flip 73, .zip 73, .roll 4, .zip 151, .roll 3,
    .flip 275, .zip 275, .flip 155] (by decide +kernel)
  obtain ⟨g⟩ := sphere_word 155
  exact ⟨e.trans g⟩

theorem dodecahedron_checks : Checks dodecahedron 5 3 := by decide +kernel

end Kinsey.TopologyOfSurfaces.Chapter05
