import Abbott.UnderstandingAnalysis.Chapter02.GreedyMergeConvergence
import Mathlib.Order.OrderIsoNat
import Mathlib.Logic.Equiv.Set

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem PositivePartSupportInfinite (u : ℕ → ℝ) (h : ¬ Summable (fun n => max (u n) 0)) :
    Set.Infinite {n | 0<u n} := by
  classical
  intro hs
  apply h
  apply summable_of_ne_finset_zero (s := hs.toFinset)
  intro n hn
  have hnonpos : u n≤0 := by simpa using hn
  exact max_eq_right hnonpos

theorem theorem_P095L041 (a : ℕ+ → ℝ) (h : ConditionallyConvergentSeries a) (r : ℝ) :
    ∃ b : ℕ+ → ℝ,IsSeriesRearrangement a b ∧ OrderedSeriesSum b r := by
  classical
  let u := fun n : ℕ => a n.succPNat
  have hp : ¬ Summable (fun n => max (u n) 0) := by
    intro hs
    apply ConditionalPositivePartDivergent a h
    exact SummableConvergentSeries _ ((Equiv.summable_iff
      (f := fun n : ℕ+ => max (a n) 0) Equiv.pnatEquivNat.symm).1 hs)
  have hn : ¬ Summable (fun n => max (-u n) 0) := by
    intro hs
    apply ConditionalPositivePartDivergent _ (NegatedConditionalSeries a h)
    exact SummableConvergentSeries _ ((Equiv.summable_iff
      (f := fun n : ℕ+ => max (-a n) 0) Equiv.pnatEquivNat.symm).1 hs)
  let S : Set ℕ := {n | 0≤u n}
  have hS : S.Infinite := by
    apply (PositivePartSupportInfinite u hp).mono
    intro n hn
    change 0≤u n
    exact le_of_lt hn
  have hSc : Sᶜ.Infinite := (PositivePartSupportInfinite (fun n => -u n) hn).mono (by
    intro n hn
    change ¬ 0≤u n
    change 0< -u n at hn
    linarith)
  letI : Infinite S := hS.to_subtype
  letI : Infinite (Sᶜ : Set ℕ) := hSc.to_subtype
  let ep : ℕ ≃o S := Nat.Subtype.orderIsoOfNat S
  let en : ℕ ≃o (Sᶜ : Set ℕ) := Nat.Subtype.orderIsoOfNat Sᶜ
  let f := fun n : ℕ => u (ep n)
  let g := fun n : ℕ => u (en n)
  have hf : ∀ n,0≤f n := fun n => (ep n).property
  have hg : ∀ n,g n≤0 := fun n => le_of_lt (lt_of_not_ge (en n).property)
  have hu0 : Tendsto u atTop (𝓝 0) := (theorem_2_7_3 a h.1).comp PositiveSuccTendsto
  have hepm : StrictMono (fun n : ℕ => ((ep n):ℕ)) := ep.strictMono
  have henm : StrictMono (fun n : ℕ => ((en n):ℕ)) := en.strictMono
  have hf0 : Tendsto f atTop (𝓝 0) := hu0.comp (tendsto_atTop_mono hepm.id_le tendsto_id)
  have hg0 : Tendsto g atTop (𝓝 0) := hu0.comp (tendsto_atTop_mono henm.id_le tendsto_id)
  have hfn : ¬ Summable f := by
    intro hs
    have hsub := (Equiv.summable_iff (f := fun x : S => u x) ep.toEquiv).1 hs
    have hind : Summable (S.indicator u) := summable_subtype_iff_indicator.1 hsub
    have he : S.indicator u=fun n => max (u n) 0 := by
      funext n
      by_cases hnonneg : 0≤u n
      · simp [S,Set.indicator,hnonneg,max_eq_left hnonneg]
      · simp [S,Set.indicator,hnonneg,max_eq_right (le_of_not_ge hnonneg)]
    exact hp (he ▸ hind)
  have hgn : ¬ Summable (fun n => -g n) := by
    intro hs
    have hsub := (Equiv.summable_iff (f := fun x : (Sᶜ : Set ℕ) => -u x) en.toEquiv).1 hs
    have hind : Summable (Sᶜ.indicator (fun n => -u n)) := summable_subtype_iff_indicator.1 hsub
    have he : Sᶜ.indicator (fun n => -u n)=fun n => max (-u n) 0 := by
      funext n
      by_cases hnonneg : 0≤u n
      · simp [S,Set.indicator,hnonneg,max_eq_right (neg_nonpos.mpr hnonneg)]
      · simp [S,Set.indicator,hnonneg,max_eq_left (neg_nonneg.mpr (le_of_not_ge hnonneg))]
    exact hn (he ▸ hind)
  have hfTop : Tendsto (NatSeriesPartial f) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hf).1 hfn
  have hgBot : Tendsto (NatSeriesPartial g) atTop atBot := by
    have ht := tendsto_neg_atTop_atBot.comp
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => neg_nonneg.mpr (hg n))).1 hgn)
    convert ht using 1
    funext n
    simp only [Function.comp_def,Finset.sum_neg_distrib,neg_neg,NatSeriesPartial]
  obtain ⟨e,he⟩ := GreedyMergeEquivalence f g r hf hg hf0 hg0 hfTop hgBot
  let enum : (ℕ⊕ℕ) ≃ ℕ := (Equiv.sumCongr ep.toEquiv en.toEquiv).trans (Equiv.Set.sumCompl S)
  let π : ℕ ≃ ℕ := e.trans enum
  have heq : (fun k : ℕ => Sum.elim f g (e k))=fun k => u (π k) := by
    funext k
    change Sum.elim f g (e k)=u (enum (e k))
    cases e k <;> rfl
  rw [heq] at he
  let τ : ℕ+ ≃ ℕ+ := (Equiv.pnatEquivNat.trans π).trans Equiv.pnatEquivNat.symm
  let b := fun n : ℕ+ => a (τ n)
  refine ⟨b,⟨τ.symm,fun n => by simp [b]⟩,?_⟩
  apply (PositiveCountTendstoIffNat (fun n : ℕ => ∑ k ∈ Finset.range n,b k.succPNat) r).2
  have hτ (k : ℕ) : b k.succPNat=u (π k) := by simp [b,τ,u,Equiv.pnatEquivNat_apply,Equiv.pnatEquivNat_symm_apply]
  simpa only [hτ] using he
abbrev ConditionalSeriesCanBeRearrangedToAnyReal := theorem_P095L041

end Abbott.UnderstandingAnalysis.Chapter02
