import Kaplansky.SetTheoryAndMetricSpaces.Section2_3.Cycles

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section2_3
open Set Function Equiv
universe u

theorem bijectiveCore {α : Type u} (f : α → α) (hf : Injective f) :
    let D := ⋂ n : ℕ, range (f^[n])
    IsGreatest {S : Set α | f '' S = S} D ∧
    (∀ x, x ∉ D ↔ ∃ a ∉ range f, ∃ n : ℕ, f^[n] a = x) := by
  classical
  dsimp only
  let D := ⋂ n : ℕ, range (f^[n])
  have hd : f '' D = D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply mem_iInter.mpr
      intro n
      obtain ⟨z, hz⟩ := mem_iInter.mp hy n
      exact ⟨f z, by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hz]⟩
    · intro hx
      obtain ⟨y, hy⟩ := mem_iInter.mp hx 1
      change f y = x at hy
      refine ⟨y, mem_iInter.mpr (fun n => ?_), hy⟩
      obtain ⟨z, hz⟩ := mem_iInter.mp hx (n + 1)
      refine ⟨z, hf ?_⟩
      rw [Function.iterate_succ_apply'] at hz
      exact hz.trans hy.symm
  have hg : IsGreatest {S : Set α | f '' S = S} D := by
    refine ⟨hd, ?_⟩
    intro S hS x hx
    apply mem_iInter.mpr
    intro n
    have hs : (f^[n]) '' S = S := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ', image_comp, ih, hS]
    rw [← hs] at hx
    obtain ⟨y, _, hy⟩ := hx
    exact ⟨y, hy⟩
  refine ⟨hg, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    have hex : ∃ n : ℕ, x ∉ range (f^[n]) := by simpa [D] using hx
    let n := Nat.find hex
    have hn : x ∉ range (f^[n]) := Nat.find_spec hex
    have hn0 : n ≠ 0 := by intro h; simp [h] at hn
    have hxprev : x ∈ range (f^[n - 1]) :=
      not_not.mp (Nat.find_min hex (by omega : n - 1 < n))
    obtain ⟨a, ha⟩ := hxprev
    refine ⟨a, ?_, n - 1, ha⟩
    rintro ⟨b, hb⟩
    apply hn
    refine ⟨b, ?_⟩
    rw [show n = (n - 1) + 1 by omega, Function.iterate_succ_apply, hb, ha]
  · rintro ⟨a, ha, n, rfl⟩ hx
    obtain ⟨b, hb⟩ := mem_iInter.mp hx (n + 1)
    rw [Function.iterate_succ_apply] at hb
    exact ha ⟨b, (hf.iterate n) hb⟩
abbrev BijectiveCore := @bijectiveCore

end Kaplansky.SetTheoryAndMetricSpaces.Section2_3
