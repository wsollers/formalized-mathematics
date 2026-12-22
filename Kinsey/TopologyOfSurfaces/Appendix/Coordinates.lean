import Kinsey.TopologyOfSurfaces.Appendix.Homomorphisms
import Mathlib.Algebra.Module.BigOperators

namespace Kinsey.TopologyOfSurfaces.Appendix
noncomputable section
open Matrix

variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {n m : ℕ}

def p260_l29 (g : Fin n → G) (c : Fin n → ℤ) := ∑ i, c i • g i
abbrev Decode := @p260_l29

abbrev integralGenerator : Unit → ℤ := fun _ => 1
abbrev cyclicGenerator (k : ℕ) : Unit → ZMod k := fun _ => 1

theorem p260_l30_model :
    Presents (paired integralGenerator (paired (cyclicGenerator 2) integralGenerator))
      (joined noRelation (joined (orderRelation 2) noRelation)) :=
  definition_a_4 p255_l09_free (definition_a_4 p255_l07 p255_l09_free)
abbrev MiddleCoordinateOfOrderTwo := p260_l30_model

theorem p260_l30 {a b c : G} (hb : 2 • b = 0) :
    (![1,3,-2] : Fin 3 → ℤ) ≠ ![1,1,-2] ∧
    Decode ![a,b,c] ![1,3,-2] = a+b-c-c ∧
    Decode ![a,b,c] ![1,3,-2] = Decode ![a,b,c] ![1,1,-2] := by
  have h3 : (3 : ℤ) • b = b := by
    rw [show (3 : ℤ) = 1 + (↑(2 : ℕ) : ℤ) by decide, add_smul, one_smul, natCast_zsmul,
      hb, add_zero]
  have hc : (-2 : ℤ) • c = -(c+c) := by
    rw [neg_smul, show (2 : ℤ) = ↑(2 : ℕ) by rfl, natCast_zsmul, two_nsmul]
  refine ⟨by decide, ?_, ?_⟩ <;>
    simp [Decode, p260_l29, Fin.sum_univ_three, h3, hc, hb] <;> abel
abbrev DistinctCoordinatesForSameElement := @p260_l30

theorem p260_l33 (g : Fin n → G) (r : Fin n → ℤ) (hne : r ≠ 0)
    (hr : Decode g r = 0) (c : Fin n → ℤ) :
    c+r ≠ c ∧ Decode g (c+r) = Decode g c := by
  refine ⟨fun h => hne (add_left_cancel (h.trans (add_zero c).symm)), ?_⟩
  unfold Decode p260_l29 at *
  simp [add_smul, Finset.sum_add_distrib, hr]
abbrev TranslateByARelation := @p260_l33

def p261_l02 (f : G →+ H) (g : Fin n → G) (h : Fin m → H) (M : Matrix (Fin m) (Fin n) ℤ) :=
  ∀ j, Decode h (fun i => M i j) = f (g j)
abbrev Represents := @p261_l02

theorem p260_l35 (f : G →+ H) (g : Fin n → G) (h : Fin m → H)
    (hh : Submodule.span ℤ (Set.range h) = ⊤) :
    ∃ M : Matrix (Fin m) (Fin n) ℤ, Represents f g h M := by
  have imageCoordinates (j : Fin n) : ∃ v, Decode h v = f (g j) :=
    (Submodule.mem_span_range_iff_exists_fun ℤ (v := h) (x := f (g j))).mp (by rw [hh]; trivial)
  choose column representsImage using imageCoordinates
  exact ⟨Matrix.of (fun i j => column j i), representsImage⟩
abbrev ChooseImageColumns := @p260_l35

theorem p261_l05 {f : G →+ H} {g : Fin n → G} {h : Fin m → H}
    {M : Matrix (Fin m) (Fin n) ℤ} (hm : Represents f g h M) (v : Fin n → ℤ) :
    Decode h (M *ᵥ v) = f (Decode g v) := by
  simp only [Represents, p261_l02, Decode, p260_l29] at *
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, map_sum, map_zsmul,
    ← hm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]
abbrev MatrixOnRepresentatives := @p261_l05

abbrev Domain := ℤ × ℤ × ZMod 2 × ℤ × ZMod 2
abbrev Codomain := ℤ × ZMod 6 × ZMod 3 × ZMod 2

theorem p261_l10 :
    Presents (paired integralGenerator (paired integralGenerator (paired (cyclicGenerator 2)
      (paired integralGenerator (cyclicGenerator 2)))))
      (joined noRelation (joined noRelation (joined (orderRelation 2)
        (joined noRelation (orderRelation 2))))) :=
  definition_a_4 p255_l09_free (definition_a_4 p255_l09_free
    (definition_a_4 p255_l07 (definition_a_4 p255_l09_free p255_l07)))
abbrev FiveGeneratorSourcePresentation := p261_l10

theorem p261_l11 :
    Presents (paired integralGenerator (paired (cyclicGenerator 6)
      (paired (cyclicGenerator 3) (cyclicGenerator 2))))
      (joined noRelation (joined (orderRelation 6)
        (joined (orderRelation 3) (orderRelation 2)))) :=
  definition_a_4 p255_l09_free (definition_a_4 (p255_l09 6)
    (definition_a_4 (p255_l09 3) p255_l07))
abbrev FourGeneratorTargetPresentation := p261_l11

def source : Fin 5 → Domain :=
  ![(1,0,0,0,0), (0,1,0,0,0), (0,0,1,0,0), (0,0,0,1,0), (0,0,0,0,1)]
def target : Fin 4 → Codomain :=
  ![(1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)]

def assignment : Domain →+ Codomain where
  toFun u := (u.1 + u.2.1, bitToSix u.2.2.1, 0, u.2.2.2.2)
  map_zero' := by simp
  map_add' := by intros; ext <;> simp [map_add] <;> abel

def columns : Matrix (Fin 4) (Fin 5) ℤ :=
  !![1, 1, 0, 0, 0;
     0, 0, 3, 0, 0;
     0, 0, 0, 0, 0;
     0, 0, 0, 0, 1]

lemma readSource (v : Fin 5 → ℤ) :
    Decode source v = (v 0,v 1,(v 2 : ZMod 2),v 3,(v 4 : ZMod 2)) := by
  ext <;> simp [Decode, p260_l29, source, Fin.sum_univ_succ]

lemma readTarget (v : Fin 4 → ℤ) :
    Decode target v = (v 0,(v 1 : ZMod 6),(v 2 : ZMod 3),(v 3 : ZMod 2)) := by
  ext <;> simp [Decode, p260_l29, target, Fin.sum_univ_succ]

theorem p261_l07 :
    Function.Surjective (Decode source) ∧ Function.Surjective (Decode target) ∧
    assignment ∘ source = ![target 0, target 0, 3 • target 1, 0, target 3] := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a,b,c,d,e⟩
    obtain ⟨u,rfl⟩ := ZMod.intCast_surjective c
    obtain ⟨w,rfl⟩ := ZMod.intCast_surjective e
    exact ⟨![a,b,u,d,w], readSource _⟩
  · rintro ⟨a,b,c,d⟩
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective b
    obtain ⟨u,rfl⟩ := ZMod.intCast_surjective c
    obtain ⟨w,rfl⟩ := ZMod.intCast_surjective d
    exact ⟨![a,t,u,w], readTarget _⟩
  · funext i
    have he := (exercise_a_12_3 0).2.1
    fin_cases i <;> ext <;> simp [assignment, source, target, he] <;> decide
abbrev SpecifiedGeneratorAction := p261_l07

theorem exercise_a_13_1 :
    Represents assignment source target columns ∧
    ∀ v, Decode target (columns *ᵥ v) = assignment (Decode source v) := by
  have hm : Represents assignment source target columns := by
    intro i
    change Decode target _ = (assignment ∘ source) i
    rw [readTarget, p261_l07.2.2]
    fin_cases i <;> ext <;> simp [columns, target] <;> decide
  exact ⟨hm, p261_l05 hm⟩
abbrev FiveInputFourOutputMatrix := exercise_a_13_1

theorem exercise_a_13_2_i :
    columns *ᵥ ![1,1,1,1,1] = ![2,3,0,1] ∧
    assignment (Decode source ![1,1,1,1,1]) = 2 • target 0 + 3 • target 1 + target 3 := by
  have h : columns *ᵥ ![1,1,1,1,1] = ![2,3,0,1] := by
    funext i; fin_cases i <;> norm_num [columns, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  refine ⟨h, ?_⟩
  rw [← exercise_a_13_1.2, h, readTarget]
  ext <;> simp [target] <;> decide
abbrev SumOfFiveImages := exercise_a_13_2_i

theorem exercise_a_13_2_ii :
    columns *ᵥ ![2,3,2,-4,-1] = ![5,6,0,-1] ∧
    assignment (Decode source ![2,3,2,-4,-1]) = 5 • target 0 + target 3 := by
  have h : columns *ᵥ ![2,3,2,-4,-1] = ![5,6,0,-1] := by
    funext i; fin_cases i <;> norm_num [columns, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  refine ⟨h, ?_⟩
  rw [← exercise_a_13_1.2, h, readTarget]
  ext <;> simp [target] <;> decide
abbrev SignedFiveTermImage := exercise_a_13_2_ii

end
end Kinsey.TopologyOfSurfaces.Appendix
