import Lebl.BasicAnalysis1.Chapter01.Intervals

/-! The block `(2^(-n-1),2^(-n)]` is translated to
`(1-2^(-n),1-2^(-n-1)]`. The endpoint ownership matters in both directions. -/

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter01
open Set Cardinal

def dy (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
private theorem dyPos (n : ℕ) : 0 < dy n := by unfold dy; positivity
private theorem dyAnti : StrictAnti dy := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [dy, pow_succ]
  change dy n * (1 / 2) < dy n
  linarith [dyPos n]

def block (x : ℝ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, dy (n + 1) < x then Nat.find h else 0

def redistribute (x : ℝ) := x + 1 - dy (block x) - dy (block x + 1)

private theorem block_eq {x : ℝ} {n : ℕ} (h : x ∈ Ioc (dy (n+1)) (dy n)) :
    block x = n := by
  classical
  have ex : ∃ k, dy (k+1) < x := ⟨n, h.1⟩
  rw [block, dif_pos ex]
  refine le_antisymm (Nat.find_min' ex h.1) (le_of_not_gt fun hl => ?_)
  exact (Nat.find_spec ex).not_ge (h.2.trans (dyAnti.antitone hl))

theorem p043_l12 (n : ℕ) :
    BijOn redistribute (Ioc (dy (n+1)) (dy n)) (Ioc (1-dy n) (1-dy (n+1))) := by
  constructor
  · intro x hx
    rw [redistribute, block_eq hx]
    constructor <;> linarith [hx.1, hx.2]
  · constructor
    · intro x hx y hy he
      rw [redistribute, redistribute, block_eq hx, block_eq hy] at he
      linarith
    · intro y hy
      let x := y - 1 + dy n + dy (n+1)
      have hx : x ∈ Ioc (dy (n+1)) (dy n) := by
        unfold x; constructor <;> linarith [hy.1, hy.2]
      exact ⟨x, hx, by rw [redistribute, block_eq hx]; unfold x; ring⟩
abbrev TranslateDyadicBlock := p043_l12

private theorem inBlock {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    x ∈ Ioc (dy (block x + 1)) (dy (block x)) := by
  obtain ⟨n, hn⟩ := exists_nat_pow_near_of_lt_one hx.1 hx.2
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
  have h : x ∈ Ioc (dy (n+1)) (dy n) := hn
  rw [block_eq h]
  exact h

private theorem targetBlock {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃ n, y ∈ Ioc (1-dy n) (1-dy (n+1)) := by
  have ex : ∃ k, dy (k+1) ≤ 1 - y := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hy.2) (by norm_num : (1/2:ℝ) < 1)
    exact ⟨k, (dyAnti (Nat.lt_succ_self k)).le.trans hk.le⟩
  have hl : 1 - y < dy (Nat.find ex) := by
    cases he : Nat.find ex with
    | zero => simpa [dy] using hy.1
    | succ k => exact lt_of_not_ge (Nat.find_min ex (show k < Nat.find ex by omega))
  exact ⟨Nat.find ex, by linarith, by linarith [Nat.find_spec ex]⟩

theorem exercise_1_4_4 : BijOn redistribute (Ioc (0 : ℝ) 1) (Ioo 0 1) := by
  have unit (n : ℕ) : dy n ≤ 1 := (dyAnti.antitone (Nat.zero_le n)).trans_eq (by simp [dy])
  have step (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) := (p043_l12 _).mapsTo (inBlock hx)
  refine ⟨fun x hx => ⟨by linarith [(step x hx).1, unit (block x)],
    by linarith [(step x hx).2, dyPos (block x + 1)]⟩, ?_, ?_⟩
  · intro x hx y hy he
    have e : block x = block y := by
      rcases lt_trichotomy (block x) (block y) with h | h | h
      · linarith [(step x hx).2, (step y hy).1, dyAnti.antitone (show block x + 1 ≤ block y from h)]
      · exact h
      · linarith [(step y hy).2, (step x hx).1, dyAnti.antitone (show block y + 1 ≤ block x from h)]
    exact (p043_l12 _).injOn (inBlock hx) (e.symm ▸ inBlock hy) he
  · intro y hy
    obtain ⟨n, hn⟩ := targetBlock hy
    obtain ⟨x, hx, he⟩ := (p043_l12 n).surjOn hn
    exact ⟨x, ⟨(dyPos _).trans hx.1, hx.2.trans (unit _)⟩, he⟩
abbrev HalfOpenToOpenUnit := exercise_1_4_4

private def freeZero (x : ℝ) := if x < 1/2 then redistribute (1-2*x)/2 else x

private theorem freeZeroBij : BijOn freeZero (Icc (0 : ℝ) 1) (Ioc 0 1) := by
  have low (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hl : x < 1/2) : 1-2*x ∈ Ioc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [hx.1]⟩
  have bounds (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hl : x < 1/2) :
      freeZero x ∈ Ioo (0 : ℝ) (1/2) := by
    have ht := exercise_1_4_4.mapsTo (low x hx hl)
    rw [freeZero, if_pos hl]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_cases h : x < 1/2
    · exact ⟨(bounds x hx h).1, by linarith [(bounds x hx h).2]⟩
    · rw [freeZero, if_neg h]; exact ⟨by linarith, hx.2⟩
  · intro x hx y hy he
    by_cases h : x < 1/2 <;> by_cases k : y < 1/2
    · rw [freeZero, if_pos h, freeZero, if_pos k] at he
      have := exercise_1_4_4.injOn (low x hx h) (low y hy k) ((div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp he)
      linarith
    · rw [show freeZero y = y by rw [freeZero, if_neg k]] at he
      linarith [(bounds x hx h).2]
    · rw [show freeZero x = x by rw [freeZero, if_neg h]] at he
      linarith [(bounds y hy k).2]
    · simpa only [freeZero, if_neg h, if_neg k] using he
  · intro y hy
    by_cases h : y < 1/2
    · obtain ⟨u, hu, he⟩ := exercise_1_4_4.surjOn (show 2*y ∈ Ioo (0:ℝ) 1 from
        ⟨by linarith [hy.1], by linarith⟩)
      refine ⟨(1-u)/2, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
      rw [freeZero, if_pos (by linarith [hu.1]), show 1 - 2 * ((1-u)/2) = u by ring, he]
      ring
    · exact ⟨y, ⟨hy.1.le, hy.2⟩, by rw [freeZero, if_neg h]⟩

theorem exercise_1_4_5 : BijOn (redistribute ∘ freeZero) (Icc (0 : ℝ) 1) (Ioo 0 1) :=
  exercise_1_4_4.comp freeZeroBij
abbrev ClosedToOpenUnit := exercise_1_4_5

theorem exercise_1_4_8 :
    #(Icc (0:ℝ) 1) ≤ #(Ioo (0:ℝ) 1) ∧ #(Ioo (0:ℝ) 1) ≤ #(Icc (0:ℝ) 1) ∧
    #(Icc (0:ℝ) 1) = #(Ioo (0:ℝ) 1) := by
  let f : Icc (0:ℝ) 1 → Ioo (0:ℝ) 1 :=
    fun x => ⟨(x+1)/3, by constructor <;> linarith [x.property.1, x.property.2]⟩
  have hf : Function.Injective f := by
    intro x y h
    have he : (x.val + 1)/3 = (y.val + 1)/3 := congrArg Subtype.val h
    exact Subtype.ext (by linarith)
  have h₁ := mk_le_of_injective hf
  have h₂ : #(Ioo (0:ℝ) 1) ≤ #(Icc (0:ℝ) 1) := mk_le_mk_of_subset Ioo_subset_Icc_self
  exact ⟨h₁, h₂, le_antisymm h₁ h₂⟩
abbrev UnitIntervalsByTwoInjections := exercise_1_4_8

end Lebl.BasicAnalysis1.Chapter01
