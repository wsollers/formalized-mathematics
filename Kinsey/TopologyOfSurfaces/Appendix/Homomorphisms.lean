import Kinsey.TopologyOfSurfaces.Appendix.Quotients
import Mathlib.Data.Fintype.Prod

namespace Kinsey.TopologyOfSurfaces.Appendix
noncomputable section

theorem p260_l02 {G H : Type} [Group G] [Group H] {s : Set G}
    (hs : Subgroup.closure s = ⊤) (f g : G →* H) (he : Set.EqOn f g s) : f = g :=
  MonoidHom.eq_of_eqOn_dense hs he
abbrev DeterminedByGenerators := @p260_l02

theorem p260_l03 {G H : Type} [AddCommGroup G] [AddGroup H]
    (f : G →+ H) (a b c : G) (h : Submodule.span ℤ {a,b,c} = ⊤) (x : G) :
    ∃ k l m : ℤ, k • a + l • b + m • c = x ∧
      f x = k • f a + l • f b + m • f c := by
  have hx : x ∈ Submodule.span ℤ {a,b,c} := by rw [h]; trivial
  obtain ⟨k,l,m,rfl⟩ := Submodule.mem_span_triple.mp hx
  exact ⟨k,l,m,rfl, by simp only [map_add, map_zsmul]⟩
abbrev ThreeGeneratorFormula := @p260_l03

theorem p260_l08 (f : ℤ →+ ZMod 2) :
    (f = 0 ∨ f = Int.castAddHom (ZMod 2)) ∧
    (0 : ℤ →+ ZMod 2) ≠ Int.castAddHom (ZMod 2) := by
  constructor
  · rcases p254_l12.2.2.2 (f 1) with h | h
    · exact Or.inl (AddMonoidHom.ext_int h)
    · right; apply AddMonoidHom.ext_int; simpa using h
  · intro he
    have h := DFunLike.congr_fun he 1
    simpa using h
abbrev TwoIntegerToBitMaps := p260_l08

theorem p260_l08_functions : Infinite (ℤ → ZMod 2) := inferInstance
abbrev InfinitelyManyBitFunctions := p260_l08_functions

theorem p260_l12 (x : ℤ) :
    Int.castAddHom (ZMod 2) x = (if Even x then 0 else 1) ∧
    Int.castAddHom (ZMod 2) 2 = 0 ∧ Int.castAddHom (ZMod 2) 3 = 1 :=
  ⟨p258_l09 x, by decide, by decide⟩
abbrev ParityHom := p260_l12

lemma generatorKilled {n : ℕ} {G : Type} [AddCommGroup G] (f : ZMod n →+ G) :
    n • f 1 = 0 := by
  rw [← map_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_self, map_zero]

theorem p260_l16 (f : ZMod 2 →+ ℤ) : f = 0 := by
  have h := generatorKilled f
  rw [two_nsmul] at h
  apply cyclic_ext
  change f 1 = 0
  omega
abbrev BitHasNoNonzeroIntegralImage := p260_l16

theorem exercise_a_12_1 (f : ℤ →+ ZMod 3) :
    (f = zmultiplesHom _ 0 ∨ f = zmultiplesHom _ 1 ∨ f = zmultiplesHom _ 2) ∧
    Function.Injective (zmultiplesHom (ZMod 3)) := by
  refine ⟨?_, (zmultiplesHom _).injective⟩
  rcases p254_l17.2.2.2.2 (f 1) with h | h | h
  · left; apply AddMonoidHom.ext_int; simpa using h
  · right; left; apply AddMonoidHom.ext_int; simpa using h
  · right; right; apply AddMonoidHom.ext_int; simpa using h
abbrev ThreeIntegerToResidueMaps := exercise_a_12_1

theorem exercise_a_12_2 (f : ZMod 3 →+ ℤ) : f = 0 := by
  have h := generatorKilled f
  rw [three_nsmul] at h
  apply cyclic_ext
  change f 1 = 0
  omega
abbrev TernaryToIntegerMap := exercise_a_12_2

def bitToSix := sendResidue (n := 2) (3 : ZMod 6) (by decide)

theorem exercise_a_12_3 (f : ZMod 2 →+ ZMod 6) :
    (f = 0 ∨ f = bitToSix) ∧ bitToSix 1 = 3 ∧ bitToSix ≠ 0 := by
  have h : bitToSix 1 = 3 := sendResidue_one ..
  refine ⟨?_, h, ?_⟩
  · have cases6 : ∀ t : ZMod 6, 2 • t = 0 → t = 0 ∨ t = 3 := by decide
    rcases cases6 _ (generatorKilled f) with e | e
    · exact Or.inl (cyclic_ext e)
    · exact Or.inr (cyclic_ext (e.trans h.symm))
  · intro he; rw [he] at h; exact (by decide : (0 : ZMod 6) ≠ 3) h
abbrev TwoBitToSixMaps := exercise_a_12_3

def sixToBit := sendResidue (n := 6) (1 : ZMod 2) (by decide)

theorem exercise_a_12_4 (f : ZMod 6 →+ ZMod 2) :
    (f = 0 ∨ f = sixToBit) ∧ sixToBit 1 = 1 ∧ sixToBit ≠ 0 := by
  have h : sixToBit 1 = 1 := sendResidue_one ..
  refine ⟨?_, h, ?_⟩
  · rcases p254_l12.2.2.2 (f 1) with e | e
    · exact Or.inl (cyclic_ext e)
    · exact Or.inr (cyclic_ext (e.trans h.symm))
  · intro he; rw [he] at h; exact zero_ne_one h
abbrev TwoSixToBitMaps := exercise_a_12_4

theorem exercise_a_12_5 (f : ℤ →+ ℤ) :
    (∃! k : ℤ, ∀ x, f x = x*k) ∧ (∀ k x : ℤ, zmultiplesHom ℤ k x = x*k) := by
  refine ⟨⟨f 1, ?_, ?_⟩, by simp [zsmul_eq_mul]⟩
  · intro x; simpa [zsmul_eq_mul] using AddMonoidHom.apply_int ℤ f x
  · intro k hk; simpa using (hk 1).symm
abbrev IntegerEndomorphisms := exercise_a_12_5

end
end Kinsey.TopologyOfSurfaces.Appendix
