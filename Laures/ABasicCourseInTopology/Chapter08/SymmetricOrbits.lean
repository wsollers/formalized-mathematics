import Laures.ABasicCourseInTopology.Chapter08.ThreeSheets
import Laures.ABasicCourseInTopology.Chapter08.Orbits
import Mathlib.GroupTheory.Perm.Sign

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory MulAction

namespace ThreeLetters

abbrev G := Equiv.Perm SheetLabel
abbrev fixing (i : SheetLabel) := stabilizer G i
private abbrev a : G := Equiv.swap 0 1
private abbrev b : G := Equiv.swap 1 2
private abbrev c : G := Equiv.swap 0 2
private abbrev turn : G := a * b

private theorem elements (g : G) :
    g = 1 ∨ g = turn ∨ g = turn⁻¹ ∨ g = a ∨ g = b ∨ g = c := by
  rcases enumeratePermutations g with row|row|row|row|row|row
  · exact Or.inl (Equiv.ext row)
  · exact Or.inr (Or.inl (Equiv.ext fun i => (row i).trans (by fin_cases i <;> rfl)))
  · right; right; left; exact Equiv.ext fun i => (row i).trans (by fin_cases i <;> rfl)
  · right; right; right; left; exact Equiv.ext fun i => (row i).trans (by fin_cases i <;> rfl)
  · right; right; right; right; left; exact Equiv.ext fun i => (row i).trans (by fin_cases i <;> rfl)
  · right; right; right; right; right; exact Equiv.ext fun i => (row i).trans (by fin_cases i <;> rfl)

-- The other three-cycle is the inverse, so only four membership tests matter.
private def tests (H : Subgroup G) : Bool × Bool × Bool × Bool := by
  classical
  exact (decide (a ∈ H),decide (b ∈ H),decide (c ∈ H),decide (turn ∈ H))

theorem sixSubgroups : Nat.card (Subgroup G) = 6 := by
  classical
  let codes := {t : Bool × Bool × Bool × Bool //
    (t.1 → t.2.1 → t.2.2.2) ∧ (t.2.1 → t.2.2.1 → t.2.2.2) ∧ (t.2.2.1 → t.1 → t.2.2.2) ∧
    (t.2.2.2 → t.1 → t.2.2.1) ∧ (t.2.2.2 → t.2.1 → t.1) ∧ (t.2.2.2 → t.2.2.1 → t.2.1)}
  let encode (H : Subgroup G) : codes := ⟨tests H,by
    simp only [tests,decide_eq_true_eq]
    have product {g h k : G} (eq : g * h = k) (first : g ∈ H) (second : h ∈ H) : k ∈ H :=
      eq ▸ H.mul_mem first second
    refine ⟨product rfl,product ?_,product ?_,product ?_,product ?_,product ?_⟩ <;>
      apply Equiv.ext <;> intro i <;> fin_cases i <;> rfl⟩
  have injective : Function.Injective encode := by
    intro H K eq
    have same : tests H = tests K := congrArg Subtype.val eq
    simp [tests] at same
    ext g
    rcases elements g with rfl|rfl|rfl|rfl|rfl|rfl
    · simp
    · exact same.2.2.2
    · simpa only [Subgroup.inv_mem_iff] using same.2.2.2
    · exact same.1
    · exact same.2.1
    · exact same.2.2.1
  have surjective : Function.Surjective encode := by
    rintro ⟨⟨x,y,z,r⟩,closed⟩
    cases x <;> cases y <;> cases z <;> cases r <;> simp at closed
    · refine ⟨⊥,Subtype.ext ?_⟩
      simp [encode,tests,Prod.ext_iff] <;> decide
    · refine ⟨(Equiv.Perm.sign (α := SheetLabel)).ker,Subtype.ext ?_⟩
      simp [encode,tests,Prod.ext_iff,MonoidHom.mem_ker,turn,a,b,c,Equiv.Perm.sign_swap'] <;> decide
    · refine ⟨fixing 1,Subtype.ext ?_⟩
      simp [encode,tests,Prod.ext_iff,fixing,mem_stabilizer_iff] <;> decide
    · refine ⟨fixing 0,Subtype.ext ?_⟩
      simp [encode,tests,Prod.ext_iff,fixing,mem_stabilizer_iff] <;> decide
    · refine ⟨fixing 2,Subtype.ext ?_⟩
      simp [encode,tests,Prod.ext_iff,fixing,mem_stabilizer_iff] <;> decide
    · exact ⟨⊤,Subtype.ext (by simp [encode,tests])⟩
  rw [Nat.card_congr (Equiv.ofBijective encode ⟨injective,surjective⟩),Nat.card_eq_fintype_card]
  decide

private theorem onlyFixedLetter (i j : SheetLabel) (fixed : ∀ g ∈ fixing i, (g : G) j = j) :
    j = i := by
  have criterion : ∀ x y : SheetLabel,
      (a x = x → a y = y) → (b x = x → b y = y) → (c x = x → c y = y) → y = x := by decide
  exact criterion i j (fixed a) (fixed b) (fixed c)

theorem distinct : Function.Injective fixing := by
  intro i j equal
  exact onlyFixedLetter j i fun g member => show g ∈ fixing i by rw [equal]; exact member

private def permuteLetter (g : G) (i : SheetLabel) : SheetLabel := g i

def letters : Actions G where
  obj _ := SheetLabel
  map g := ↾(permuteLetter g)
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

def labelOrbit (i : SheetLabel) : cosets (fixing i) ≅ letters := by
  let identify := Equiv.ofBijective (ofQuotientStabilizer G i)
    ⟨injective_ofQuotientStabilizer G i,fun j =>
      ⟨QuotientGroup.mk (Equiv.swap i j),Equiv.swap_apply_left i j⟩⟩
  exact NatIso.ofComponents (fun _ => identify.toIso)
    (fun {_ _} g => ConcreteCategory.hom_ext _ _ fun q => ofQuotientStabilizer_smul G i g q)

theorem rigid : Subsingleton (Aut letters) := by
  have fixed (f : Aut letters) (i : SheetLabel) : f.hom.app (SingleObj.star G) i = i := by
    apply onlyFixedLetter i
    intro g member
    have natural := ConcreteCategory.congr_hom
      (f.hom.naturality (X := SingleObj.star G) (Y := SingleObj.star G) g) i
    change f.hom.app (SingleObj.star G) (g i) = g (f.hom.app (SingleObj.star G) i) at natural
    rw [show g i = i from member] at natural
    exact natural.symm
  refine ⟨fun f h => Iso.ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun i => ?_))⟩
  exact (fixed f i).trans (fixed h i).symm

end ThreeLetters

open ThreeLetters in
theorem example_8_5_4_symmetric :
    Nat.card (Subgroup G) = 6 ∧ Function.Injective fixing ∧
    (∀ i j, Nonempty (cosets (fixing i) ≅ cosets (fixing j))) ∧
    ∀ i, Nat.card (G ⧸ fixing i) = 3 ∧ Subsingleton (Aut (cosets (fixing i))) := by
  refine ⟨sixSubgroups,distinct,fun i j => ⟨labelOrbit i ≪≫ (labelOrbit j).symm⟩,fun i => ?_⟩
  let identify := ((labelOrbit i).app (SingleObj.star G)).toEquiv
  have size : Nat.card SheetLabel = 3 := by simp [SheetLabel]
  let transfer := Aut.autMulEquivOfIso (labelOrbit i)
  letI := rigid
  exact ⟨(Nat.card_congr identify).trans size,
    ⟨fun f h => transfer.injective (Subsingleton.elim _ _)⟩⟩
abbrev SymmetricThreeOrbits := example_8_5_4_symmetric

end Laures.ABasicCourseInTopology.Chapter08
