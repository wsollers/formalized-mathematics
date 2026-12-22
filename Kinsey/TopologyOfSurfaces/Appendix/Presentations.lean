import Kinsey.TopologyOfSurfaces.Appendix.Groups
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Abel

namespace Kinsey.TopologyOfSurfaces.Appendix
noncomputable section

abbrev p254_l36 {ι : Type} (relations : Set (FreeGroup ι)) := PresentedGroup relations
abbrev GroupByRelators := @p254_l36

theorem p254_l38 {ι G : Type} [Group G] (x : ι → G)
    (h : Subgroup.closure (Set.range x) = ⊤) :
    Function.Surjective (FreeGroup.lift x) := by
  have hs : Subgroup.closure (Set.range x) ≤ (FreeGroup.lift x).range := by
    apply (Subgroup.closure_le _).2
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeGroup.of i, by simp⟩
  rw [h] at hs
  exact fun a => hs (show a ∈ (⊤ : Subgroup G) from trivial)
abbrev EveryElementHasAWord := @p254_l38

theorem p254_l42 {G : Type} [Group G] {a b c : G} (h : a*b = c) : a*b*c = c^2 := by
  rw [h, sq]
abbrev SubstituteWordRelation := @p254_l42

theorem p255_l02 {G : Type} [AddCommGroup G] (a b c : G) :
    -b + 2 • c + b + 3 • a = 3 • a + 2 • c ∧
    a+b+c+a+b+c+a+b+c = 3 • (a+b+c) := by
  constructor <;> simp only [three_nsmul] <;> abel
abbrev CollectAbelianWords := @p255_l02

abbrev Relations (ι : Type) := ∀ (A : Type) [AddCommGroup A], (ι → A) → Prop

/-- Both preservation and unique extension are needed: a list of true
equations alone need not be a complete set of defining relations. -/
def p255_l03 {ι G : Type} [AddCommGroup G] (x : ι → G) (R : Relations ι) : Prop :=
  ∀ (A : Type) [AddCommGroup A],
    (∀ f : G →+ A, R A (f ∘ x)) ∧
    ∀ y : ι → A, R A y → ∃! f : G →+ A, ∀ i, f (x i) = y i
abbrev Presents := @p255_l03

variable {G H A ι κ : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup A]

lemma cyclic_ext {n : ℕ} {f g : ZMod n →+ A} (he : f 1 = g 1) : f = g := by
  ext x
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [← zsmul_one, map_zsmul, map_zsmul, he]

def sendResidue {n : ℕ} (a : A) (h : n • a = 0) : ZMod n →+ A :=
  ZMod.lift n ⟨zmultiplesHom A a, by simpa using h⟩

@[simp] lemma sendResidue_one {n : ℕ} (a : A) (h : n • a = 0) :
    sendResidue a h 1 = a := by
  rw [← Int.cast_one (R := ZMod n), sendResidue, ZMod.lift_coe]
  exact one_zsmul a

def orderRelation (n : ℕ) : Relations Unit := fun (A : Type) [AddCommGroup A] x => n • x () = 0
def noRelation : Relations Unit := fun (A : Type) [AddCommGroup A] _ => True

theorem p255_l09 (n : ℕ) : Presents (fun _ : Unit => (1 : ZMod n)) (orderRelation n) := by
  intro B _
  constructor
  · intro f
    change n • f 1 = 0
    rw [← map_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_self, map_zero]
  · intro y hy
    refine ⟨sendResidue (y ()) hy, by rintro ⟨⟩; simp, ?_⟩
    exact fun g hg => cyclic_ext ((hg ()).trans (sendResidue_one _ hy).symm)
abbrev SingleCyclicRelation := p255_l09

theorem p255_l07 : Presents (fun _ : Unit => (1 : ZMod 2)) (orderRelation 2) := p255_l09 2
abbrev InvolutionPresentation := p255_l07

theorem p255_l09_free : Presents (fun _ : Unit => (1 : ℤ)) noRelation := by
  intro B _
  refine ⟨fun _ => trivial, fun y _ => ⟨zmultiplesHom B (y ()), ?_, ?_⟩⟩
  · rintro ⟨⟩; simp
  · intro f hf
    apply AddMonoidHom.ext_int
    simpa using hf ()
abbrev FreeIntegerGenerator := p255_l09_free

theorem p255_l11 (a : G) (k m : ℤ) :
    (0 : ℤ) • a = 0 ∧ (-1 : ℤ) • a = -a ∧ (k+m) • a = k • a + m • a := by
  simp [add_smul]
abbrev IntegerMultiples := @p255_l11

abbrev p255_l15 (G : Type) [AddCommGroup G] := Module.FinitePresentation ℤ G
abbrev FiniteGeneratorsAndRelations := p255_l15

theorem p255_l15_bridge :
    FiniteGeneratorsAndRelations G ↔ Module.Finite ℤ G :=
  Module.finitePresentation_iff_finite ℤ G
abbrev FinitePresentationCriterion := @p255_l15_bridge

def joined (R : Relations ι) (S : Relations κ) : Relations (ι ⊕ κ) :=
  fun (A : Type) [AddCommGroup A] y => R A (y ∘ Sum.inl) ∧ S A (y ∘ Sum.inr)

def paired (x : ι → G) (y : κ → H) : ι ⊕ κ → G × H :=
  Sum.elim (fun i => (x i,0)) (fun j => (0,y j))

theorem definition_a_4 {x : ι → G} {y : κ → H} {R : Relations ι} {S : Relations κ}
    (hx : Presents x R) (hy : Presents y S) :
    Presents (paired x y) (joined R S) := by
  intro B _
  constructor
  · intro f
    exact ⟨(hx B).1 (f.comp (AddMonoidHom.inl G H)), (hy B).1 (f.comp (AddMonoidHom.inr G H))⟩
  · rintro z ⟨hl, hr⟩
    obtain ⟨f, hf, uf⟩ := (hx B).2 (z ∘ Sum.inl) hl
    obtain ⟨g, hg, ug⟩ := (hy B).2 (z ∘ Sum.inr) hr
    refine ⟨f.coprod g, ?_, ?_⟩
    · rintro (i | j) <;> simp [paired, hf, hg]
    · intro t ht
      have e := uf (t.comp (AddMonoidHom.inl G H)) (fun i => ht (.inl i))
      have d := ug (t.comp (AddMonoidHom.inr G H)) (fun j => ht (.inr j))
      rw [← e, ← d, AddMonoidHom.coprod_unique]
abbrev DirectSumPresentation := @definition_a_4

theorem p255_l10 :
    Presents (paired (fun _ : Unit => (1 : ZMod 2)) (fun _ : Unit => (1 : ZMod 2)))
      (joined (orderRelation 2) (orderRelation 2)) :=
  definition_a_4 p255_l07 p255_l07
abbrev TwoIndependentInvolutions := p255_l10

theorem p256_l08 :
    AddMonoidHom.inl (ZMod 2) (ZMod 2) 1 = ((1,0) : Four) ∧
    AddMonoidHom.inr (ZMod 2) (ZMod 2) 1 = ((0,1) : Four) ∧
    ∀ x : Four, x = (x.1,0) + (0,x.2) := by simp
abbrev CoordinateInvolutions := p256_l08

theorem p256_l15 :
    Presents (paired (fun _ : Unit => (1 : ℤ)) (fun _ : Unit => (1 : ℤ)))
      (joined noRelation noRelation) ∧
    ∀ x : ℤ × ℤ, x = x.1 • ((1,0) : ℤ × ℤ) + x.2 • ((0,1) : ℤ × ℤ) := by
  exact ⟨definition_a_4 p255_l09_free p255_l09_free, by intro x; ext <;> simp⟩
abbrev FreePlanePresentation := p256_l15

theorem p256_l20 :
    Presents (paired (fun _ : Unit => (1 : ℤ)) (fun _ : Unit => (1 : ZMod 2)))
      (joined noRelation (orderRelation 2)) ∧
    ∀ x : ℤ × ZMod 2, ∃ k : ℤ, x = (k,0) ∨ x = (k,1) := by
  refine ⟨definition_a_4 p255_l09_free p255_l07, ?_⟩
  rintro ⟨k,b⟩
  exact ⟨k, by simpa using p254_l12.2.2.2 b⟩
abbrev IntegerWithOneBit := p256_l20

theorem exercise_a_3_1 :
    Presents (paired (fun _ : Unit => (1 : ZMod 2)) (fun _ : Unit => (1 : ZMod 3)))
      (joined (orderRelation 2) (orderRelation 3)) ∧
    Nonempty ((ZMod 2 × ZMod 3) ≃+ ZMod 6) :=
  ⟨definition_a_4 p255_l07 (p255_l09 3),
    ⟨(ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)).symm.toAddEquiv⟩⟩
abbrev TwoAndThreeMakeSix := exercise_a_3_1

theorem exercise_a_3_2 :
    Presents (paired (fun _ : Unit => (1 : ZMod 2))
      (paired (fun _ : Unit => (1 : ZMod 2)) (fun _ : Unit => (1 : ZMod 2))))
      (joined (orderRelation 2) (joined (orderRelation 2) (orderRelation 2))) ∧
    Fintype.card (ZMod 2 × Four) = 8 ∧ ∀ x : ZMod 2 × Four, x+x = 0 :=
  ⟨definition_a_4 p255_l07 p255_l10, by simp [Four, ZMod.card], by decide⟩
abbrev ThreeBits := exercise_a_3_2

theorem exercise_a_3_3 :
    Presents (paired (fun _ : Unit => (1 : ℤ)) (fun _ : Unit => (1 : ZMod 3)))
      (joined noRelation (orderRelation 3)) ∧
    ∀ x : ℤ × ZMod 3, ∃ k : ℤ, x = (k,0) ∨ x = (k,1) ∨ x = (k,2) := by
  refine ⟨definition_a_4 p255_l09_free (p255_l09 3), ?_⟩
  rintro ⟨k,b⟩
  exact ⟨k, by simpa using p254_l17.2.2.2.2 b⟩
abbrev IntegerWithTernaryCoordinate := exercise_a_3_3

end
end Kinsey.TopologyOfSurfaces.Appendix
