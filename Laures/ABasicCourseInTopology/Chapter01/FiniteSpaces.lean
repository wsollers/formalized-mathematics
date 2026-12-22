import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open Set

namespace FiniteSpaces
variable {A B : Type*}

abbrev Valid (r : A → A → Bool) :=
  (∀ x, r x x = true) ∧ ∀ x y z, r x y = true → r y z = true → r x z = true

def space (r : A → A → Bool) : TopologicalSpace A where
  IsOpen U := ∀ x y, r x y = true → y ∈ U → x ∈ U
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter _ _ h k x y e hy := ⟨h x y e hy.1,k x y e hy.2⟩
  isOpen_sUnion _ h x y e hy := by
    obtain ⟨U,hU,hu⟩ := mem_sUnion.mp hy
    exact mem_sUnion.mpr ⟨U,hU,h U hU x y e hu⟩

open Classical in
def spec (t : TopologicalSpace A) (x y : A) := decide (@Specializes A t x y)

theorem spec_iff (t : TopologicalSpace A) (x y : A) :
    spec t x y = true ↔ @Specializes A t x y := by simp [spec]

theorem spec_valid (t : TopologicalSpace A) : Valid (spec t) := by
  letI := t
  simp only [Valid,spec_iff]
  exact ⟨specializes_refl,fun _ _ _ => Specializes.trans⟩

theorem recover [Finite A] (t : TopologicalSpace A) : space (spec t) = t := by
  letI := t
  refine TopologicalSpace.ext_iff.mpr fun U => ?_
  change (∀ x y, spec t x y = true → y ∈ U → x ∈ U) ↔ IsOpen U
  simp only [spec_iff,isOpen_iff_forall_specializes]

theorem readSpec {r : A → A → Bool} (h : Valid r) : spec (space r) = r := by
  funext x y
  letI := space r
  apply Bool.eq_iff_iff.mpr
  rw [spec_iff, specializes_iff_forall_open]
  exact ⟨fun k => k {z | r z y = true} (fun a b => h.2 a b y) (h.1 y),
    fun k _ ho => ho x y k⟩

abbrev Matches (r : A → A → Bool) (s : B → B → Bool) (f : A → B) :=
  ∀ x y, r x y = s (f x) (f y)

def realize {r : A → A → Bool} {s : B → B → Bool} (e : A ≃ B)
    (h : Matches r s e) : @Homeomorph A B (space r) (space s) := by
  letI := space r
  letI := space s
  exact {
    toEquiv := e
    continuous_toFun := continuous_def.mpr fun _ ho x y he =>
      ho (e x) (e y) ((h x y).symm.trans he)
    continuous_invFun := continuous_def.mpr fun _ ho x y he =>
      ho (e.symm x) (e.symm y) (by rw [h (e.symm x) (e.symm y)]; simpa using he) }

theorem reflects {r : A → A → Bool} {s : B → B → Bool} (hr : Valid r) (hs : Valid s)
    (e : @Homeomorph A B (space r) (space s)) : Matches r s e := by
  letI := space r
  letI := space s
  intro x y
  apply Bool.eq_iff_iff.mpr
  have aux : x ⤳ y ↔ e x ⤳ e y :=
    ⟨fun h => h.map e.continuous,fun h => by simpa using h.map e.symm.continuous⟩
  have reflected := (spec_iff (space r) x y).trans
    (aux.trans (spec_iff (space s) (e x) (e y)).symm)
  rwa [readSpec hr, readSpec hs] at reflected

variable {n m k : ℕ}
structure Labels (n m : ℕ) where
  row : Fin m → Fin n → Fin n
  inj : ∀ i x y, row i x = row i y → x = y
  sep : ∀ i j, (∀ x, row i x = row j x) → i = j
  size : m = n.factorial

def Labels.perm (p : Labels n m) (i : Fin m) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (p.row i) ⟨fun _ _ => p.inj i _ _,
    Finite.surjective_of_injective (fun _ _ => p.inj i _ _)⟩

theorem Labels.all (p : Labels n m) : Function.Surjective p.perm := by
  have h : Function.Bijective p.perm := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    exact ⟨fun i j e => p.sep i j fun x => DFunLike.congr_fun e x,
      by rw [Nat.card_fin,Nat.card_perm,Nat.card_fin,p.size]⟩
  exact h.2

abbrev Classifies (T : Fin k → TopologicalSpace (Fin n)) :=
  ∀ t : TopologicalSpace (Fin n), ∃! i, Nonempty (@Homeomorph _ _ t (T i))

theorem census (p : Labels n m) (R : Fin k → Fin n → Fin n → Bool)
    (valid : ∀ i, Valid (R i))
    (cover : ∀ r, Valid r → ∃ i j, Matches r (R i) (p.row j))
    (distinct : ∀ i l j, Matches (R i) (R l) (p.row j) → i = l) :
    Classifies (fun i => space (R i)) := by
  intro t
  obtain ⟨i,j,h⟩ := cover (spec t) (spec_valid t)
  have e : @Homeomorph _ _ t (space (R i)) := by
    rw [← recover t]
    exact realize (p.perm j) h
  refine ⟨i,⟨e⟩,?_⟩
  rintro l ⟨e'⟩
  let g := @Homeomorph.trans _ _ _ (space (R l)) t (space (R i))
    (@Homeomorph.symm _ _ t (space (R l)) e') e
  obtain ⟨a,ha⟩ := p.all (@Homeomorph.toEquiv _ _ (space (R l)) (space (R i)) g)
  apply distinct l i a
  change Matches _ _ (p.perm a)
  rw [ha]
  exact reflects (valid l) (valid i) g

def pairs : Labels 2 2 where
  row := ![![0,1],![1,0]]
  inj := by decide
  sep := by decide
  size := rfl

def two (a b : Bool) : Fin 2 → Fin 2 → Bool := ![![true,a],![b,true]]
def representatives₂ : Fin 3 → Fin 2 → Fin 2 → Bool :=
  ![two false false,two true false,two true true]

def triples : Labels 3 6 where
  row := ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]]
  inj := by decide
  sep := by decide
  size := rfl

def three (a b c d e f : Bool) : Fin 3 → Fin 3 → Bool :=
  ![![true,a,b],![c,true,d],![e,f,true]]

def representatives₃ : Fin 9 → Fin 3 → Fin 3 → Bool :=
  ![three false false false false false false,
    three true false false false false false,
    three true true false false false false,
    three false false true false true false,
    three true true false true false false,
    three true false true false false false,
    three true true true true false false,
    three true false true false true true,
    three true true true true true true]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem threeCensus : Classifies (fun i => space (representatives₃ i)) := by
  refine census triples representatives₃ (by decide) ?_ (by decide)
  have all : ∀ a b c d e f : Bool, Valid (three a b c d e f) →
      ∃ i j, Matches (three a b c d e f) (representatives₃ i) (triples.row j) := by decide
  intro r hr
  have he : r = three (r 0 1) (r 0 2) (r 1 0) (r 1 2) (r 2 0) (r 2 1) := by
    funext x y
    fin_cases x <;> fin_cases y <;> first | rfl | exact hr.1 _
  rw [he]
  exact all _ _ _ _ _ _ (by rw [← he]; exact hr)

def autos (r : Fin 3 → Fin 3 → Bool) : Finset (Fin 6) :=
  Finset.univ.filter fun j => Matches r r (triples.row j)

theorem countAutos {r : Fin 3 → Fin 3 → Bool} (hr : Valid r) :
    Nat.card (@Homeomorph _ _ (space r) (space r)) = (autos r).card := by
  letI := space r
  let F (j : ↥(autos r)) : @Homeomorph _ _ (space r) (space r) :=
    realize (triples.perm j.val) (Finset.mem_filter.mp j.property).2
  have hb : Function.Bijective F := by
    constructor
    · intro i j h
      exact Subtype.ext (triples.sep _ _ fun x => DFunLike.congr_fun h x)
    · intro g
      obtain ⟨j,hj⟩ := triples.all g.toEquiv
      have h : Matches r r (triples.perm j) := by rw [hj]; exact reflects hr hr g
      exact ⟨⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩, Homeomorph.toEquiv_injective hj⟩
  rw [← Nat.card_eq_of_bijective F hb, Nat.card_eq_fintype_card, Fintype.card_coe]

end FiniteSpaces
open FiniteSpaces

theorem example_1_2_3 : Classifies (fun i => space (representatives₃ i)) := threeCensus
abbrev NineThreePointSpaces := example_1_2_3

theorem exercise_1_4_22 : Classifies (fun i => space (representatives₂ i)) := by
  refine census pairs representatives₂ (by decide) ?_ (by decide)
  have all : ∀ a b : Bool, ∃ i j, Matches (two a b) (representatives₂ i) (pairs.row j) := by decide
  intro r hr
  have he : r = two (r 0 1) (r 1 0) := by
    funext x y
    fin_cases x <;> fin_cases y <;> first | rfl | exact hr.1 _
  rw [he]
  exact all _ _
abbrev ThreeTwoPointSpaces := exercise_1_4_22

theorem exercise_1_4_23_subgroup (X : Type*) [TopologicalSpace X] :
    (∃ f : (X ≃ₜ X) →* Equiv.Perm X, Function.Injective f) ∧
    Nat.card (Equiv.Perm (Fin 3)) = 6 :=
  ⟨⟨{ toFun := Homeomorph.toEquiv, map_one' := rfl, map_mul' := fun _ _ => rfl },
    Homeomorph.toEquiv_injective⟩, by rw [Nat.card_perm,Nat.card_fin]; rfl⟩
abbrev SymmetrySubgroup := @exercise_1_4_23_subgroup

private def conjugateHomeomorphs {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) : (A ≃ₜ A) ≃ (B ≃ₜ B) where
  toFun f := (e.symm.trans f).trans e
  invFun f := (e.trans f).trans e.symm
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

theorem exercise_1_4_23_a (t : TopologicalSpace (Fin 3)) :
    Nat.card (@Homeomorph _ _ t t) ≠ 3 := by
  obtain ⟨i,⟨e⟩,_⟩ := example_1_2_3 t
  let conj := @conjugateHomeomorphs _ _ t (space (representatives₃ i)) e
  have v : ∀ j, Valid (representatives₃ j) := by decide
  have c : ∀ j, (autos (representatives₃ j)).card ≠ 3 := by decide
  rw [Nat.card_congr conj, countAutos (v i)]
  exact c i
abbrev NoThreePointGroupOfOrderThree := exercise_1_4_23_a

end Laures.ABasicCourseInTopology.Chapter01
