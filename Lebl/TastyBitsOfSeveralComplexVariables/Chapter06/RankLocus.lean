import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Dimension
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Matrix
open scoped Topology

def twoByThree (z : Space 6) : Matrix (Fin 2) (Fin 3) ℂ :=
  !![z 0,z 1,z 2;z 3,z 4,z 5]

def rankLocus : Set (Space 6) := {z | (twoByThree z).rank < 2}

private lemma twoRows (A : Matrix (Fin 2) (Fin 3) ℂ) :
    A.rank < 2 ↔ ∀ i j, A 0 i * A 1 j = A 0 j * A 1 i := by
  constructor
  · intro low i j
    let B := A.submatrix id ![i,j]
    by_contra h
    have unit : IsUnit B.det := isUnit_iff_ne_zero.mpr (by
      rw [Matrix.det_fin_two,sub_ne_zero]
      exact h)
    have full := B.rank_of_isUnit ((Matrix.isUnit_iff_isUnit_det B).mpr unit)
    have bound := A.rank_submatrix_le (id : Fin 2 → Fin 2) ![i,j]
    change B.rank ≤ A.rank at bound
    rw [full,Fintype.card_fin] at bound
    exact low.not_ge bound
  · intro minor
    by_cases zero : ∀ i, A 0 i = 0
    · have prod : A = vecMulVec ![0,1] (A 1) := by
        ext i j
        fin_cases i <;> simp [vecMulVec,zero]
      rw [prod]
      exact Nat.lt_succ_of_le (Matrix.rank_vecMulVec_le _ _)
    push Not at zero
    obtain ⟨i,ne⟩ := zero
    have prod : A = vecMulVec ![1,A 1 i / A 0 i] (A 0) := by
      ext k j
      fin_cases k
      · simp [vecMulVec]
      · simp only [vecMulVec, of_apply]
        change A 1 j = A 1 i / A 0 i * A 0 j
        field_simp
        linear_combination minor i j
    rw [prod]
    exact Nat.lt_succ_of_le (Matrix.rank_vecMulVec_le _ _)

theorem rankLocusMinors (z : Space 6) : z ∈ rankLocus ↔
    z 0 * z 4 = z 1 * z 3 ∧ z 0 * z 5 = z 2 * z 3 ∧ z 1 * z 5 = z 2 * z 4 := by
  rw [rankLocus,mem_setOf_eq,twoRows]
  constructor
  · intro h
    exact ⟨h 0 1,h 0 2,h 1 2⟩
  · rintro ⟨a,b,c⟩ i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm


private lemma firstPivot {p : Space 6} (member : p ∈ rankLocus) (pivot : p 0 ≠ 0) :
    GraphAt rankLocus p 4 := by
  let i : Fin 4 ↪ Fin 6 := ⟨![0,1,2,3],by decide⟩
  let g (z : Space 4) : Space 6 :=
    ![z 0,z 1,z 2,z 3,z 1 * z 3 / z 0,z 2 * z 3 / z 0]
  have row (z : Space 4) : axes i (g z) = z := by
    funext j
    fin_cases j <;> rfl
  refine ⟨member,i,g,?_,?_⟩
  · have near : ∀ᶠ z in 𝓝 (axes i p), z 0 ≠ 0 :=
      (continuous_apply 0).continuousAt.eventually_ne pivot
    filter_upwards [near] with z nz
    refine ⟨differentiableAt_pi.mpr ?_, (rankLocusMinors _).mpr ?_, row z⟩
    · intro j
      fin_cases j <;> simp [g] <;> fun_prop (disch := assumption)
    · simp [g]
      refine ⟨?_,?_,?_⟩ <;> field_simp
  · filter_upwards [(continuous_apply 0).continuousAt.eventually_ne pivot] with z nz
    intro m
    obtain ⟨a,b,_⟩ := (rankLocusMinors z).mp m
    funext j
    fin_cases j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (div_eq_iff nz).mpr (a.symm.trans (mul_comm _ _))
    · exact (div_eq_iff nz).mpr (b.symm.trans (mul_comm _ _))

private lemma movePivot (σ : Fin 6 → Fin 6) (self : ∀ j, σ (σ j) = j)
    (preserve : ∀ z : Space 6, z ∘ σ ∈ rankLocus ↔ z ∈ rankLocus)
    {p : Space 6} (member : p ∈ rankLocus) (nz : p (σ 0) ≠ 0) :
    GraphAt rankLocus p 4 := by
  obtain ⟨_,i,g,chart,left⟩ := firstPivot ((preserve p).mpr member) nz
  let j : Fin 4 ↪ Fin 6 := ⟨σ ∘ i,(Function.LeftInverse.injective self).comp i.injective⟩
  refine ⟨member,j,fun y => g y ∘ σ,?_,?_⟩
  · have same (y : Space 6) : axes j y = axes i (y ∘ σ) := rfl
    rw [same]
    filter_upwards [chart] with y hy
    refine ⟨differentiableAt_pi.mpr fun l => differentiableAt_pi.mp hy.1 (σ l),
      (preserve _).mpr hy.2.1,?_⟩
    rw [same,Function.comp_assoc,show σ ∘ σ = id from funext self,Function.comp_id]
    exact hy.2.2
  · have cont : Continuous (fun z : Space 6 => z ∘ σ) :=
      continuous_pi fun l => continuous_apply (σ l)
    filter_upwards [cont.continuousAt.eventually left] with z hz
    intro m
    change g (axes i (z ∘ σ)) ∘ σ = z
    rw [hz ((preserve _).mpr m),Function.comp_assoc,show σ ∘ σ = id from funext self,
      Function.comp_id]


lemma regularPivot {p : Space 6} (m : p ∈ rankLocus) (nz : p ≠ 0) :
    GraphAt rankLocus p 4 := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  fin_cases i
  · exact firstPivot m hi
  · apply movePivot ![1,0,2,4,3,5] (by decide) _ m hi
    intro z
    simp [rankLocusMinors,eq_comm,and_comm]
  · apply movePivot ![2,1,0,5,4,3] (by decide) _ m hi
    intro z
    simp [rankLocusMinors,eq_comm,and_comm,and_assoc]
  · apply movePivot ![3,4,5,0,1,2] (by decide) _ m hi
    intro z
    simp [rankLocusMinors,mul_comm,eq_comm]
  · apply movePivot ![4,3,5,1,0,2] (by decide) _ m hi
    intro z
    simp [rankLocusMinors,mul_comm,eq_comm,and_comm]
  · apply movePivot ![5,4,3,2,1,0] (by decide) _ m hi
    intro z
    simp [rankLocusMinors,mul_comm,eq_comm,and_comm,and_assoc]

private lemma axisEntry (i : Fin 6) (t : ℂ) :
    (Pi.single i t : Space 6) ∈ rankLocus := by
  rw [rankLocusMinors]
  fin_cases i <;> simp +decide

private lemma nearAxis (i : Fin 6) :
    Tendsto (fun t : ℂ => (Pi.single i t : Space 6)) (𝓝[≠] 0) (𝓝 0) := by
  have c : Continuous (fun t : ℂ => (Pi.single i t : Space 6)) := by
    apply continuous_pi
    intro j
    by_cases e : j = i <;> simp [e,continuous_id',continuous_const]
  simpa using c.continuousWithinAt (x := 0) (s := {0}ᶜ) |>.tendsto

/-- Example 6.6.2. At a nonzero entry use its row and column
as the four free coordinates. -/
theorem example_6_6_2 :
    Subvariety univ rankLocus ∧ p186_l44 rankLocus 4 ∧ p186_l39 rankLocus 4 := by
  have equations : Subvariety univ rankLocus := by
    let F : Fin 3 → Space 6 → ℂ :=
      ![fun z => z 0 * z 4 - z 1 * z 3,fun z => z 0 * z 5 - z 2 * z 3,
        fun z => z 1 * z 5 - z 2 * z 4]
    refine eqns isOpen_univ (subset_univ _) F ?_ ?_
    · intro i
      fin_cases i <;> simp [F] <;> fun_prop
    · intro x _
      simp [rankLocusMinors,F,Fin.forall_fin_succ,sub_eq_zero]
  have pure : p186_l44 rankLocus 4 := by
    rintro p ⟨k,h⟩
    by_cases nz : p = 0
    · subst p
      obtain ⟨t,near,notZero⟩ :=
        (((nearAxis 0).eventually (p185_l17 h)).and self_mem_nhdsWithin).exists
      have ht : t ≠ 0 := notZero
      have pivot := firstPivot (axisEntry 0 t) (by simpa using ht)
      have equal := exercise_6_5_6 (near (axisEntry 0 t)) pivot
      exact equal ▸ h
    exact regularPivot h.1 nz
  refine ⟨equations,pure,⟨_,firstPivot (axisEntry 0 1) (by simp)⟩,?_⟩
  rintro k ⟨p,h⟩
  exact (exercise_6_5_6 h (pure p ⟨k,h⟩)).le
abbrev PureFourDimensionalRankLocus := example_6_6_2


/-- Example 6.6.2, singular point assertion. Each coordinate axis
lies in the locus. A graph over four coordinates misses two axes. -/
theorem example_6_6_2_singular : Sing rankLocus = {0} := by
  ext p
  constructor
  · rintro ⟨m,h⟩
    exact show p = 0 from by
      by_contra nz
      exact h ⟨4,regularPivot m nz⟩
  · rintro (rfl : p = 0)
    have zero : (0 : Space 6) ∈ rankLocus := by simpa using axisEntry 0 0
    refine ⟨zero,?_⟩
    intro regular
    obtain ⟨_,i,g,_,left⟩ := example_6_6_2.2.1 0 regular
    obtain ⟨j,miss⟩ : ∃ j, ∀ l, i l ≠ j := by
      by_contra! h
      have bound := Fintype.card_le_of_surjective i h
      simp at bound
    obtain ⟨t,near,notZero⟩ :=
      (((nearAxis j).eventually left).and self_mem_nhdsWithin).exists
    have same : axes i (Pi.single j t) = axes i 0 := by
      funext l
      change (Pi.single j t : Space 6) (i l) = 0
      exact Pi.single_eq_of_ne (miss l) _
    have e := near (axisEntry j t)
    rw [same,left.self_of_nhds zero] at e
    exact (show t ≠ 0 from notZero) (by simpa using congrFun e.symm j)
abbrev RankLocusSingularPoint := example_6_6_2_singular


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
