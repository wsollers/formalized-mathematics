import Tao.Analysis2.Chapter08.DiophantineBound

/-! Pass from the unit interval to all real numbers by integral
translations and countable subadditivity. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07
open scoped Classical ENNReal

theorem p191_l45 : outer {x ∈ unitLine | ¬ cubicBound (x 0)} = 0 := by
  let A := {x | {k | x ∈ approximationEvent 3 1 k}.Infinite}
  have ha : outer A = 0 := approximationRare (by norm_num) one_pos
  have hs : {x ∈ unitLine | ¬ cubicBound (x 0)} ⊆ onLine rationalPoints ∪ A := by
    rintro x ⟨hx,hn⟩
    by_cases hr : x 0 ∈ rationalPoints
    · exact .inl hr
    exact .inr fun hf => hn (p191_l46 hr (finitePairs hx hf))
  have h := (lemma_7_2_5_vii hs).trans (outer_union _ _)
  have hz : outer (onLine rationalPoints) = 0 := example_7_2_9
  rw [hz,ha,zero_add] at h
  exact le_antisymm h bot_le

abbrev DiophantineUnitInterval := p191_l45

theorem cubicTranslate {x : ℝ} (z : ℤ) (h : cubicBound (x-z)) : cubicBound x := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun q hq a => ?_⟩
  have he : x - z - ((a - z*q:ℤ):ℝ) / q = x - (a:ℝ) / q := by
    have hn : (q:ℝ) ≠ 0 := by exact_mod_cast hq
    push_cast
    field_simp
    ring
  simpa only [he] using h q hq (a-z*q)

theorem p191_l47 : outer {x : Coordinates 1 | ¬ cubicBound (x 0)} = 0 := by
  let A := {x ∈ unitLine | ¬ cubicBound (x 0)}
  let B (z : ℤ) := translate (fun _ => (z:ℝ)) A
  have hz (z) : outer (B z) = 0 := (lemma_7_2_5_xiii _ A).trans p191_l45
  have hs : {x : Coordinates 1 | ¬ cubicBound (x 0)} ⊆ ⋃ z, B z := by
    intro x hx
    let z := ⌊x 0⌋
    let y : Coordinates 1 := fun i => x i - z
    have hy : y ∈ unitLine :=
      ⟨Int.fract_nonneg (x 0),(Int.fract_lt_one (x 0)).le⟩
    refine mem_iUnion.mpr ⟨z,y,⟨hy,fun he => hx (cubicTranslate z he)⟩,?_⟩
    ext i
    simp [y]
  have h := (lemma_7_2_5_vii hs).trans (lemma_7_2_5_x B)
  simp only [hz,tsum_zero] at h
  exact le_antisymm h bot_le

abbrev DiophantineByIntegerTranslates := p191_l47

theorem exercise_8_2_7 : AlmostEvery (univ : Set (Coordinates 1)) (fun x => diophantine (x 0)) :=
  le_antisymm ((lemma_7_2_5_vii (s := {x ∈ (univ : Set (Coordinates 1)) |
    ¬ diophantine (x 0)}) (t := {x | ¬ cubicBound (x 0)})
    (fun _ hx h => hx.2 (cubicImpliesDiophantine h))).trans_eq p191_l47) bot_le

abbrev AlmostEveryRealIsDiophantine := exercise_8_2_7

end

end Tao.Analysis2.Chapter08
