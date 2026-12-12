import Abbott.UnderstandingAnalysis.Chapter04.Limits
import Mathlib.Analysis.Real.Pi.Bounds

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

open Real
def responses (f : ℝ → ℝ) (c L ε : ℝ) : Set ℝ :=
  {d | 0 < d ∧ ∀ x : ℝ, x ≠ c → |x-c| < d → |f x-L| < ε}

theorem exercise_4_2_2_a : IsGreatest (responses (fun x => 5*x-6) 3 9 1) (1/5) := by
  refine ⟨⟨by norm_num,fun x _ hx => ?_⟩,fun d hd => ?_⟩
  · rw [abs_lt] at *; constructor <;> linarith
  · by_contra! h
    have := hd.2 (16/5) (by norm_num) (by norm_num; linarith)
    norm_num at this
abbrev SharpLinearRadius := @exercise_4_2_2_a

theorem exercise_4_2_2_b : IsGreatest (responses Real.sqrt 4 2 1) 3 := by
  refine ⟨⟨by norm_num,fun x _ hx => ?_⟩,fun d hd => ?_⟩
  · rw [abs_lt] at *
    have := Real.sq_sqrt (show 0 ≤ x by linarith)
    constructor <;> nlinarith [Real.sqrt_nonneg x]
  · by_contra! h
    have := hd.2 1 (by norm_num) (by norm_num; linarith)
    norm_num at this
abbrev SharpRootRadius := @exercise_4_2_2_b

noncomputable def floorReal (x : ℝ) : ℝ := ⌊x⌋
theorem floorBoundary {c L ε : ℝ} {z : ℤ} {g : ℝ → ℝ}
    (hz : (z:ℝ) ≤ c) (he : ε ≤ |g ((z:ℝ)-1)-L|) {d : ℝ}
    (hd : d ∈ responses (g ∘ floorReal) c L ε) : d ≤ c-z := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between (show max (c-d) ((z:ℝ)-1) < z by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hx
  have eq : ⌊x⌋ = z-1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
  have bad := hd.2 x (by linarith) (by rw [abs_lt]; constructor <;> linarith)
  simp only [Function.comp_apply,floorReal,eq,Int.cast_sub,Int.cast_one] at bad
  exact he.not_gt bad
theorem sharpFloor {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1) :
    IsGreatest (responses floorReal π 3 ε) (π-3) := by
  refine ⟨⟨sub_pos.mpr pi_gt_three,fun x _ hx => ?_⟩,fun d hd => ?_⟩
  · rw [abs_lt] at hx
    have e : ⌊x⌋ = 3 := Int.floor_eq_iff.mpr (by norm_num; constructor <;> linarith [pi_lt_d2])
    simpa [floorReal,e] using hε
  · simpa using floorBoundary (g := id) (z := 3) (c := π) (L := 3) (ε := ε)
      (by norm_num; exact pi_gt_three.le) (by norm_num; exact he) hd

theorem exercise_4_2_2_c : IsGreatest (responses floorReal π 3 1) (π-3) := sharpFloor one_pos le_rfl
abbrev SharpFloorUnit := @exercise_4_2_2_c

theorem exercise_4_2_2_d : IsGreatest (responses floorReal π 3 0.01) (π-3) := sharpFloor (by norm_num) (by norm_num)
abbrev SharpFloorHundredth := @exercise_4_2_2_d

noncomputable def reciprocalFloor := (fun x : ℝ => 1/x) ∘ floorReal
theorem sharpReciprocal {ε : ℝ} (z : ℤ) (hz : (z:ℝ) < 10)
    (hbad : ε ≤ |1/((z:ℝ)-1)-1/10|)
    (hgood : ∀ y : ℝ, z ≤ y → y < 20-z → |1/y-1/10| < ε) :
    IsGreatest (responses reciprocalFloor 10 (1/10) ε) (10-z) := by
  refine ⟨⟨sub_pos.mpr hz,fun x _ hx => ?_⟩,
    fun _ hd => floorBoundary (g := fun x => 1/x) hz.le hbad hd⟩
  rw [abs_lt] at hx
  apply hgood (⌊x⌋ : ℝ)
  · exact_mod_cast (Int.le_floor.mpr (show (z:ℝ) ≤ x by linarith))
  · linarith [Int.floor_le x]

theorem exercise_4_2_4_a : IsGreatest (responses reciprocalFloor 10 (1/10) (1/2)) 8 := by
  convert sharpReciprocal (ε := 1/2) 2 (by norm_num) (by norm_num) ?_ using 1 <;> norm_num
  intro y hy _
  rw [abs_lt]
  constructor <;> field_simp <;> linarith
abbrev HalfChallenge := @exercise_4_2_4_a

theorem exercise_4_2_4_b : IsGreatest (responses reciprocalFloor 10 (1/10) (1/50)) 1 := by
  convert sharpReciprocal (ε := 1/50) 9 (by norm_num) (by norm_num) ?_ using 1 <;> norm_num
  intro y hy h
  rw [abs_lt]
  constructor <;> field_simp <;> linarith
abbrev FiftiethChallenge := @exercise_4_2_4_b

theorem exercise_4_2_4_c : IsGreatest {ε : ℝ | 0 < ε ∧ ¬ (responses reciprocalFloor 10 (1/10) ε).Nonempty} (1/90) := by
  refine ⟨⟨by norm_num,?_⟩,fun ε he => ?_⟩
  · rintro ⟨d,hd⟩
    have h := floorBoundary (g := fun x => 1/x) (z := 10) (c := 10) (L := 1/10) (ε := 1/90)
      (by norm_num) (by norm_num) hd
    norm_num at h
    exact h.not_gt hd.1
  · by_contra! h
    apply he.2
    refine ⟨1,one_pos,fun x _ hx => ?_⟩
    rw [abs_lt] at hx
    have lo : 9 ≤ ⌊x⌋ := Int.le_floor.mpr (by norm_num; linarith)
    have hi : ⌊x⌋ < 11 := Int.floor_lt.mpr (by norm_num; linarith)
    have h' : ⌊x⌋ = 9 ∨ ⌊x⌋ = 10 := by omega
    rcases h' with e|e <;> norm_num [reciprocalFloor,floorReal,e] <;> linarith
abbrev LargestImpossibleChallenge := @exercise_4_2_4_c

end Abbott.UnderstandingAnalysis.Chapter04
