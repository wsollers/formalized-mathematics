import Kaplansky.SetTheoryAndMetricSpaces.Appendix2.UlmBasics
import Mathlib.GroupTheory.Torsion
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Tactic.NormNum

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix2
open scoped Ordinal
/-- An uncountable reduced primary product, with zero invariants at infinite heights. -/
theorem uncountableReducedPrimaryProduct :
    let T := AddCommGroup.primaryComponent (∀ n : ℕ, ZMod (2^(n+1))) 2
    primaryGroup 2 T ∧ ¬ Countable T ∧ ulmFiltration 2 T Ordinal.omega0 = ⊥ ∧
      ∀ α : Ordinal, Ordinal.omega0 ≤ α → ulmInvariant 2 T α = 0 := by
  classical
  dsimp only
  let T := AddCommGroup.primaryComponent (∀ n : ℕ, ZMod (2^(n+1))) 2
  have hp : primaryGroup 2 T := by
    intro x
    obtain ⟨k, hk⟩ := (Multiplicative.toAdd x).property
    refine ⟨k, ?_⟩
    apply Multiplicative.toAdd.injective
    exact Subtype.ext hk
  have hn (n : ℕ) : (2^n : ZMod (2^(n+1))) ≠ 0 := by
    have hnat : ¬ 2^(n+1) ∣ 2^n := Nat.not_dvd_of_pos_of_lt (by positivity)
      (by
        rw [pow_succ]
        have h : 0 < (2:ℕ)^n := by positivity
        omega)
    simpa using (ZMod.natCast_eq_zero_iff (2^n) (2^(n+1))).not.mpr hnat
  let f : (ℕ → Bool) → T := fun v => ⟨fun n => if v n then 2^n else 0, by
    refine ⟨1, ?_⟩
    funext n
    simp only [pow_one, Pi.smul_apply, Pi.zero_apply]
    split_ifs
    · rw [nsmul_eq_mul, Nat.cast_ofNat, ← pow_succ']
      norm_cast
      exact ZMod.natCast_self (2^(n+1))
    · simp⟩
  have hi : Function.Injective f := by
    intro v w h
    funext n
    have hh := congrArg (fun t : T => t.val n) h
    change (if v n then (2^n : ZMod (2^(n+1))) else 0) =
      (if w n then (2^n : ZMod (2^(n+1))) else 0) at hh
    cases hv : v n <;> cases hw : w n <;> simp_all [hn n, Ne.symm (hn n)]
  have hu : ¬ Countable T := fun h => by
    letI := h
    haveI : Countable (ℕ → Bool) := hi.countable
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨n, hn⟩ := hg (fun n => !(g n n))
    have hdiag := congrFun hn n
    cases hgn : g n n <;> simp [hgn] at hdiag
  have hm : Antitone (ulmFiltration 2 T) := by
    exact monotone_transfiniteIterate (I := OrderDual (AddSubgroup T))
      (fun H => H.map (2 • AddMonoidHom.id T)) ⊥ (fun H x hx => by
      obtain ⟨y, hy, rfl⟩ := hx
      exact H.nsmul_mem hy 2)
  have hnroot (n : ℕ) (x : T) (hx : x ∈ ulmFiltration 2 T n) :
      ∃ y : T, (2^n) • y = x := by
    induction n generalizing x with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      have hs : ulmFiltration 2 T (Order.succ (n : Ordinal)) =
          (ulmFiltration 2 T n).map (2 • AddMonoidHom.id T) :=
        transfiniteIterate_succ (I := OrderDual (AddSubgroup T))
          (fun H => H.map (2 • AddMonoidHom.id T)) ⊥ _ (not_isMax _)
      rw [show ((n+1 : ℕ) : Ordinal) = Order.succ (n : Ordinal) from by simp [Order.succ_eq_add_one], hs] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      obtain ⟨z, hz⟩ := ih y hy
      refine ⟨z, ?_⟩
      rw [pow_succ', mul_nsmul', hz]
      exact hxy
  have hzero : ulmFiltration 2 T Ordinal.omega0 = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    apply AddSubgroup.mem_bot.mpr
    apply Subtype.ext
    funext n
    obtain ⟨y, hy⟩ := hnroot (n+1) x (hm (Ordinal.natCast_lt_omega0 (n+1)).le hx)
    have hh := congrArg (fun t : T => t.val n) hy
    change (2^(n+1)) • y.val n = x.val n at hh
    simpa only [nsmul_eq_mul, ZMod.natCast_self, zero_mul, ZeroMemClass.coe_zero, Pi.zero_apply] using hh.symm
  refine ⟨hp, hu, hzero, ?_⟩
  intro α hα
  have hfil : ulmFiltration 2 T α = ⊥ := le_antisymm (hzero ▸ hm hα) bot_le
  let A := pTorsionSubgroup 2 T ⊓ ulmFiltration 2 T α
  let B := (pTorsionSubgroup 2 T ⊓ ulmFiltration 2 T (α+1)).comap A.subtype
  haveI : Subsingleton A := by
    dsimp only [A]
    rw [hfil, inf_bot_eq]
    infer_instance
  letI := QuotientAddGroup.zmodModule (n := 2) (H := B) (by
    intro x
    have hx : 2 • x = (0 : A) := Subtype.ext x.property.1
    rw [hx]
    exact B.zero_mem)
  haveI : Subsingleton (A ⧸ B) := (QuotientAddGroup.mk'_surjective B).subsingleton
  exact rank_subsingleton' (ZMod 2) (A ⧸ B)


abbrev UncountableReducedPrimaryProduct := uncountableReducedPrimaryProduct

end Kaplansky.SetTheoryAndMetricSpaces.Appendix2
