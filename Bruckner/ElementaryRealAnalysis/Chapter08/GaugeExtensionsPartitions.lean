import Bruckner.ElementaryRealAnalysis.Chapter08.GaugeIntegral
import Mathlib.Tactic.Ring

/-! Finite blocks of successively tagged cells for §8.9. The empty block
is useful for cutting and completing sums, not an extra partition allowed
by Definition 8.30. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08.GaugeBlocks

open Set Chapter04

inductive Block (f δ : ℝ → ℝ) : ℝ → ℝ → ℝ → Prop where
  | nil (a : ℝ) : Block f δ a a 0
  | cons {a b c t S : ℝ} (hab : a < b) (ht : t ∈ Icc a b) (hd : b - a < δ t)
      (rest : Block f δ b c S) : Block f δ a c ((b - a) * f t + S)

variable {f δ γ : ℝ → ℝ} {a b c I S T : ℝ}

theorem Block.le (h : Block f δ a b S) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | cons hab _ _ _ ih => exact hab.le.trans ih

theorem Block.eqZero (h : Block f δ a b S) (he : a = b) : S = 0 := by
  cases h with
  | nil => rfl
  | cons hab _ _ rest => exact ((hab.trans_le rest.le).ne he).elim

theorem Block.first (h : Block f δ a b S) (hab : a < b) :
    ∃ u t R : ℝ, a < u ∧ t ∈ Icc a u ∧ u - a < δ t ∧
      Block f δ u b R ∧ S = (u - a) * f t + R := by
  cases h with
  | nil => exact (lt_irrefl _ hab).elim
  | cons hau ht hd rest => exact ⟨_, _, _, hau, ht, hd, rest, rfl⟩

theorem Block.single {t : ℝ} (ht : t ∈ Icc a b) (hd : b - a < δ t) :
    Block f δ a b ((b - a) * f t) := by
  rcases (ht.1.trans ht.2).eq_or_lt with h | h
  · subst b
    simpa only [sub_self, zero_mul] using (Block.nil (f := f) (δ := δ) a)
  · simpa only [add_zero] using (Block.cons h ht hd (Block.nil (f := f) b))

theorem Block.append (h : Block f δ a b S) (k : Block f δ b c T) :
    Block f δ a c (S + T) := by
  induction h with
  | nil => simpa only [zero_add] using k
  | cons hab ht hd _ ih =>
    rw [add_assoc]
    exact .cons hab ht hd (ih k)

theorem Block.ofSum {n : ℕ} {x t : ℕ → ℝ} (hx : ∀ i < n, x i < x (i + 1))
    (hd : GaugeFine n x t δ) (ht : TagsOn n x t) :
    Block f δ (x 0) (x n) (TaggedSum f n x t) := by
  induction n generalizing x t with
  | zero =>
    rw [TaggedSum, p510_l19, Finset.range_zero, Finset.sum_empty]
    exact .nil _
  | succ n ih =>
    rw [TaggedSum, p510_l19, Finset.sum_range_succ', add_comm (_ : ℝ)]
    exact .cons (hx 0 (Nat.succ_pos _)) (ht 0 (Nat.succ_pos _)) (hd 0 (Nat.succ_pos _))
      (ih (x := fun i => x (i + 1)) (t := fun i => t (i + 1))
        (fun i hi => hx (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => hd (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => ht (i + 1) (Nat.succ_lt_succ hi)))

private def prepend (a : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => a
  | i + 1 => x i

private theorem Block.toSum (h : Block f δ a b S) :
    ∃ (n : ℕ) (x t : ℕ → ℝ), x 0 = a ∧ x n = b ∧ (∀ i < n, x i < x (i + 1)) ∧
      GaugeFine n x t δ ∧ TagsOn n x t ∧ TaggedSum f n x t = S := by
  induction h with
  | nil a =>
    refine ⟨0, fun _ => a, fun _ => a, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · exact fun i hi => (Nat.not_lt_zero i hi).elim
    · exact fun i hi => (Nat.not_lt_zero i hi).elim
    · exact fun i hi => (Nat.not_lt_zero i hi).elim
    · simp [TaggedSum, p510_l19]
  | @cons a b c z R hab hz hd _ ih =>
    obtain ⟨n, x, t, hx, hlast, hlt, hw, ht, he⟩ := ih
    refine ⟨n + 1, prepend a x, prepend z t, rfl, hlast, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · change a < x 0
        rwa [hx]
      · exact hlt i (Nat.lt_of_succ_lt_succ hi)
    · rintro (_ | i) hi
      · change x 0 - a < δ z
        rwa [hx]
      · exact hw i (Nat.lt_of_succ_lt_succ hi)
    · rintro (_ | i) hi
      · change z ∈ Icc a (x 0)
        rwa [hx]
      · exact ht i (Nat.lt_of_succ_lt_succ hi)
    · rw [TaggedSum, p510_l19, Finset.sum_range_succ', add_comm (_ : ℝ)]
      change (x 0 - a) * f z + TaggedSum f n x t = _
      rw [hx, he]

theorem existsBlock (hab : a ≤ b) (hd : ∀ z ∈ Icc a b, 0 < δ z) :
    ∃ S, Block f δ a b S := by
  rcases hab.eq_or_lt with he | hl
  · subst b
    exact ⟨0, .nil _⟩
  · obtain ⟨n, x, t, hp, hw, ht⟩ := p554_l35 hl hd
    have h := Block.ofSum (f := f) hp.2.2.2 hw ht
    rw [hp.2.1, hp.2.2.1] at h
    exact ⟨_, h⟩

theorem blockCriterion : HasGaugeIntegral f a b I ↔
    a < b ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ → ℝ, (∀ z ∈ Icc a b, 0 < δ z) ∧
      ∀ S, Block f δ a b S → |S - I| < ε := by
  constructor
  · intro h
    refine ⟨h.1, fun ε hε => ?_⟩
    obtain ⟨δ, hd, hw⟩ := h.2 ε hε
    refine ⟨δ, hd, fun S hs => ?_⟩
    obtain ⟨n, x, t, h₀, hn, hx, hδ, ht, rfl⟩ := hs.toSum
    have hn' : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · exact (h.1.ne (h₀.symm.trans hn)).elim
      · exact hp
    exact hw n x t ⟨hn', h₀, hn, hx⟩ hδ ht
  · rintro ⟨hab, h⟩
    refine ⟨hab, fun ε hε => ?_⟩
    obtain ⟨δ, hd, hw⟩ := h ε hε
    refine ⟨δ, hd, fun n x t hp hδ ht => hw _ ?_⟩
    have hs := Block.ofSum (f := f) hp.2.2.2 hδ ht
    rwa [hp.2.1, hp.2.2.1] at hs

end Bruckner.ElementaryRealAnalysis.Chapter08.GaugeBlocks
