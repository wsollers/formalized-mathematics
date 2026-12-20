import Lebl.BasicAnalysis1.Chapter02.Envelopes
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {x : Sequence}

theorem definition_2_3_9 :
    (Tendsto x atTop atTop ↔ ∀ c, ∃ M, ∀ n ≥ M, c < x n) ∧
    (Tendsto x atTop atBot ↔ ∀ c, ∃ M, ∀ n ≥ M, x n < c) :=
  ⟨⟨fun h c => eventually_atTop.mp (h.eventually (eventually_gt_atTop c)),
    fun h => tendsto_atTop.mpr fun c => (eventually_atTop.mpr (h c)).mono fun _ e => e.le⟩,
   ⟨fun h c => eventually_atTop.mp (h.eventually (eventually_lt_atBot c)),
    fun h => tendsto_atBot.mpr fun c => (eventually_atTop.mpr (h c)).mono fun _ e => e.le⟩⟩
abbrev InfiniteLimitThresholds := @definition_2_3_9

theorem proposition_2_3_10 (h : ¬bounded x) :
    (Monotone x → Tendsto x atTop atTop) ∧ (Antitone x → Tendsto x atTop atBot) :=
  ⟨fun m => (tendsto_atTop_of_monotone m).resolve_right (mt proposition_2_1_7 h),
   fun m => (tendsto_atTop_of_antitone m).resolve_right (mt proposition_2_1_7 h)⟩
abbrev UnboundedMonotoneLimits := @proposition_2_3_10
theorem example_2_3_11 : Tendsto idx atTop atTop ∧ Tendsto (fun i => idx i^2) atTop atTop ∧
    Tendsto (fun i => -idx i) atTop atBot := by
  refine ⟨idxTop,tendsto_atTop_mono ?_ idxTop,tendsto_neg_atTop_atBot.comp idxTop⟩
  intro i; have : 1 ≤ idx i := by simp [idx]
  nlinarith
abbrev DivergingIndices := example_2_3_11

abbrev liftSeq (x : Sequence) (i : ℕ) := (x i : EReal)
abbrev eHigh (x : Sequence) := limsup (liftSeq x) atTop
abbrev eLow (x : Sequence) := liminf (liftSeq x) atTop
abbrev eUpper (x : Sequence) (n : ℕ) := ⨆ i ≥ n, liftSeq x i
abbrev eLower (x : Sequence) (n : ℕ) := ⨅ i ≥ n, liftSeq x i

theorem p079_l31 (m : monoSeq x) : ∃ a : EReal, Tendsto (liftSeq x) atTop (𝓝 a) := by
  rcases m with h|h
  · exact ⟨_,tendsto_atTop_iSup (show Monotone (liftSeq x) from
      fun _ _ u => EReal.coe_le_coe (h u))⟩
  · exact ⟨_,tendsto_atTop_iInf (show Antitone (liftSeq x) from
      fun _ _ u => EReal.coe_le_coe (h u))⟩
abbrev MonotoneExtendedLimit := @p079_l31

theorem definition_2_3_12 (x : Sequence) :
    eHigh x = ⨅ n, eUpper x n ∧ eLow x = ⨆ n, eLower x n :=
  ⟨limsup_eq_iInf_iSup_of_nat,liminf_eq_iSup_iInf_of_nat⟩
abbrev ExtendedEnvelopeDefinitions := definition_2_3_12

theorem proposition_2_3_13 (x : Sequence) :
    Antitone (eUpper x) ∧ Monotone (eLower x) ∧
    Tendsto (eUpper x) atTop (𝓝 (eHigh x)) ∧ Tendsto (eLower x) atTop (𝓝 (eLow x)) := by
  have m : Antitone (eUpper x) := fun i j h => iSup₂_le fun k hk =>
    le_iSup₂_of_le k (h.trans hk) le_rfl
  have n : Monotone (eLower x) := fun i j h => le_iInf₂ fun k hk =>
    iInf₂_le_of_le k (h.trans hk) le_rfl
  rw [(definition_2_3_12 x).1,(definition_2_3_12 x).2]
  exact ⟨m,n,tendsto_atTop_iInf m,tendsto_atTop_iSup n⟩
abbrev ExtendedMonotoneEnvelopes := proposition_2_3_13

theorem p080_l20 (h : bounded x) :
    eHigh x = (high x : EReal) ∧ eLow x = (low x : EReal) := by
  obtain ⟨⟨φ,m,u⟩,⟨ψ,n,v⟩⟩ := theorem_2_3_4 h
  have up : (high x : EReal) ≤ eHigh x :=
    (EReal.tendsto_coe.mpr u).limsup_eq.symm.trans_le (m.tendsto_atTop.limsup_comp_le_limsup (u := liftSeq x))
  have dn : eLow x ≤ (low x : EReal) :=
    n.tendsto_atTop.liminf_le_liminf_comp.trans_eq (EReal.tendsto_coe.mpr v).liminf_eq
  refine ⟨le_antisymm ?_ up,le_antisymm dn ?_⟩
  · by_contra! g
    obtain ⟨c,l,k⟩ := EReal.exists_between_coe_real g
    apply k.not_ge
    apply limsup_le_of_le (by isBoundedDefault)
    exact (eventually_lt_of_limsup_lt (EReal.coe_lt_coe_iff.mp l) (ub h)).mono fun i e =>
      EReal.coe_le_coe e.le
  · by_contra! g
    obtain ⟨c,l,k⟩ := EReal.exists_between_coe_real g
    apply l.not_ge
    apply le_liminf_of_le (by isBoundedDefault)
    exact (eventually_lt_of_lt_liminf (EReal.coe_lt_coe_iff.mp k) (lb h)).mono fun i e =>
      EReal.coe_le_coe e.le
abbrev ExtendedAgreement := @p080_l20

theorem exercise_2_3_14_a : Tendsto x atTop atTop ↔ eLow x = ⊤ := by
  rw [← EReal.tendsto_coe_nhds_top_iff]
  exact ⟨fun h => h.liminf_eq,fun h => tendsto_of_le_liminf_of_limsup_le h.ge le_top⟩
abbrev InfiniteLowerLimit := @exercise_2_3_14_a
theorem exercise_2_3_14_b : Tendsto x atTop atBot ↔ eHigh x = ⊥ := by
  rw [← EReal.tendsto_coe_nhds_bot_iff]
  exact ⟨fun h => h.limsup_eq,fun h => tendsto_of_le_liminf_of_limsup_le bot_le h.le⟩
abbrev NegativeInfiniteUpperLimit := @exercise_2_3_14_b
theorem exercise_2_3_14_c (m : Monotone x) :
    (conv x ∨ Tendsto x atTop atTop) ∧ Tendsto (liftSeq x) atTop (𝓝 (⨆ i, liftSeq x i)) :=
  ⟨(tendsto_atTop_of_monotone m).symm,tendsto_atTop_iSup (fun _ _ h => EReal.coe_le_coe (m h))⟩
abbrev IncreasingExtendedLimit := @exercise_2_3_14_c

theorem finiteUpper (h : eHigh x < ⊤) : BddAbove (range x) := by
  obtain ⟨a,u,_⟩ := EReal.exists_between_coe_real h
  have t : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) x :=
    ⟨a,(eventually_lt_of_limsup_lt u).mono fun i e => (EReal.coe_lt_coe_iff.mp e).le⟩
  exact t.bddAbove_range
theorem finiteLower (h : ⊥ < eLow x) : BddBelow (range x) := by
  obtain ⟨a,_,u⟩ := EReal.exists_between_coe_real h
  have t : (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) x :=
    ⟨a,(eventually_lt_of_lt_liminf u).mono fun i e => (EReal.coe_lt_coe_iff.mp e).le⟩
  exact t.bddBelow_range

theorem exercise_2_3_17_a {i} (u : eUpper x i = ⊤) : eHigh x = ⊤ := by
  by_contra g
  obtain ⟨a,h⟩ := finiteUpper (lt_top_iff_ne_top.mpr g)
  exact (EReal.coe_lt_top a).not_ge (u ▸ (show eUpper x i ≤ ↑a from
    iSup₂_le fun j _ => EReal.coe_le_coe (h (mem_range_self j))))
abbrev InfiniteCeilingPersists := @exercise_2_3_17_a
theorem exercise_2_3_17_b {i} (u : eLower x i = ⊥) : eLow x = ⊥ := by
  by_contra g
  obtain ⟨a,h⟩ := finiteLower (bot_lt_iff_ne_bot.mpr g)
  exact (EReal.bot_lt_coe a).not_ge (u ▸ (show ↑a ≤ eLower x i from
    le_iInf₂ fun j _ => EReal.coe_le_coe (h (mem_range_self j))))
abbrev InfiniteFloorPersists := @exercise_2_3_17_b
theorem exercise_2_3_18 (h : eHigh x < ⊤) (g : ⊥ < eLow x) : bounded x :=
  p051_l14.mpr ⟨finiteUpper h,finiteLower g⟩
abbrev FiniteExtremesBound := @exercise_2_3_18

theorem exercise_2_3_13_a (l : eLow x = ⊥) (u : eHigh x = ⊤) :
    ¬conv x ∧ ¬Tendsto x atTop atTop ∧ ¬Tendsto x atTop atBot := by
  rw [exercise_2_3_14_a,exercise_2_3_14_b,l,u]
  exact ⟨fun ⟨a,t⟩ => EReal.coe_ne_top a ((EReal.tendsto_coe.mpr t).limsup_eq.symm.trans u),
    bot_ne_top,top_ne_bot⟩
abbrev OppositeExtremesDiverge := @exercise_2_3_13_a

theorem exercise_2_3_13_b : ∃ x : Sequence, eLow x = ⊥ ∧ eHigh x = ⊤ := by
  let x : Sequence := fun i => swing i * idx i
  have t : Tendsto (x ∘ odds) atTop atBot := (tendsto_neg_atTop_atBot.comp
    (idxTop.comp oddsStrict.tendsto_atTop)).congr' (Eventually.of_forall fun i => by simp [x])
  have s : Tendsto (x ∘ evens) atTop atTop := (idxTop.comp evensStrict.tendsto_atTop).congr'
    (Eventually.of_forall fun i => by simp [x])
  refine ⟨x,bot_unique ?_,top_unique ?_⟩
  · exact oddsStrict.tendsto_atTop.liminf_le_liminf_comp.trans_eq
      (EReal.tendsto_coe_nhds_bot_iff.mpr t).liminf_eq
  · exact (EReal.tendsto_coe_nhds_top_iff.mpr s).limsup_eq.symm.trans_le
      (evensStrict.tendsto_atTop.limsup_comp_le_limsup (u := liftSeq x))
abbrev SignedIndices := exercise_2_3_13_b

theorem example_2_3_14 :
    let u : Sequence := fun i => if i%2 = 0 then 0 else idx i
    (∀ n, eUpper u n = ⊤ ∧ eLower u n = 0) ∧ eHigh u = ⊤ ∧ eLow u = 0 ∧
    ¬∃ a, Tendsto (liftSeq u) atTop (𝓝 a) := by
  intro u
  have t : Tendsto (u ∘ evens) atTop atTop := (idxTop.comp evensStrict.tendsto_atTop).congr'
    (Eventually.of_forall fun i => by simp [u,evens])
  have g : eHigh u = ⊤ := top_unique ((EReal.tendsto_coe_nhds_top_iff.mpr t).limsup_eq.symm.trans_le
    (evensStrict.tendsto_atTop.limsup_comp_le_limsup (u := liftSeq u)))
  have b (n : ℕ) : eLower u n = 0 := by
    apply le_antisymm
    · exact iInf₂_le_of_le (odds n) (by unfold odds; omega) (by simp [liftSeq,u,odds])
    · apply le_iInf₂; intro i _
      have p : 0 ≤ u i := by unfold u; split; exact le_rfl; exact (idxPos _).le
      simpa using EReal.coe_le_coe p
  have f : eLow u = 0 := by simp only [(definition_2_3_12 u).2,b,iSup_const]
  refine ⟨fun n => ⟨top_unique (g.symm.trans_le
    ((definition_2_3_12 u).1.trans_le (iInf_le _ n))),b n⟩,g,f,?_⟩
  rintro ⟨a,h⟩
  exact EReal.zero_ne_top (f.symm.trans (h.liminf_eq.trans (h.limsup_eq.symm.trans g)))
abbrev InterspersedZeros := example_2_3_14

theorem exercise_2_3_15_a (n : ∀ i, x i ≠ 0) (h : eHigh (ratio x) < 1) : Lim x 0 := by
  obtain ⟨a,u,v⟩ := EReal.exists_between_coe_real h
  exact exercise_2_2_13_a n (by exact_mod_cast v : a < 1)
    ((eventually_lt_of_limsup_lt u).mono fun i e => (EReal.coe_lt_coe_iff.mp e).le)
abbrev UpperRatioDecay := @exercise_2_3_15_a
theorem exercise_2_3_15_b (n : ∀ i, x i ≠ 0) (h : 1 < eLow (ratio x)) : ¬bounded x := by
  obtain ⟨a,u,v⟩ := EReal.exists_between_coe_real h
  exact exercise_2_2_13_b n (by exact_mod_cast u : 1 < a)
    ((eventually_lt_of_lt_liminf v).mono fun i e => (EReal.coe_lt_coe_iff.mp e).le)
abbrev LowerRatioGrowth := @exercise_2_3_15_b

theorem exercise_2_3_20 (x : Sequence) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (liftSeq x ∘ φ) atTop (𝓝 (eHigh x))) ∧
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (liftSeq x ∘ ψ) atTop (𝓝 (eLow x))) :=
  ⟨(MapClusterPt.limsup (u := liftSeq x) (f := atTop)).tendsto_subseq,
   (MapClusterPt.liminf (u := liftSeq x) (f := atTop)).tendsto_subseq⟩
abbrev AllExtendedExtremesAttained := exercise_2_3_20

end Lebl.BasicAnalysis1.Chapter02
