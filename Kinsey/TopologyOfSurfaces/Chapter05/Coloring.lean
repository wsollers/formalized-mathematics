import Kinsey.TopologyOfSurfaces.Chapter05.Regions
import Mathlib.Tactic.Linarith

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Finset
open scoped Classical

variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
  [Fintype V] [Fintype E] [Fintype F]

noncomputable def near (G : SimpleGraph F) (u : Finset F) (x : F) := u.filter (G.Adj x)

theorem p117_l02 (G : SimpleGraph F) (k : ℕ) (u : Finset F)
    (h : ∑ x ∈ u, (near G u x).card < u.card * k) :
    ∃ x ∈ u, (near G u x).card < k := by
  by_contra! hn
  have hb := sum_le_sum (s := u) (f := fun _ => k) (g := fun x => (near G u x).card) hn
  simpa using h.not_ge (by simpa using hb)
abbrev SmallNeighborSetFromMean := @p117_l02

theorem p117_l06 (G : SimpleGraph F) (k : ℕ) (u : Finset F) (x : F)
    (h : (near G u x).card < k) (c : F → Fin k)
    (hc : ∀ a ∈ u.erase x, ∀ b ∈ u.erase x, G.Adj a b → c a ≠ c b) :
    ∃ d : F → Fin k, ∀ a ∈ u, ∀ b ∈ u, G.Adj a b → d a ≠ d b := by
  have lt : ((near G u x).image c).card < (univ : Finset (Fin k)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le h
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card lt
  have avoid (a) (ha : a ∈ u) (had : G.Adj x a) : c a ≠ i :=
    fun e => hi (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,had⟩,e⟩)
  refine ⟨fun a => if a = x then i else c a,fun a ha b hb hab => ?_⟩
  by_cases ax : a = x
  · subst a
    simpa [hab.ne.symm] using (avoid b hb hab).symm
  by_cases bx : b = x
  · subst b
    simpa [ax] using avoid a ha hab.symm
  simpa [ax,bx] using hc a (mem_erase.mpr ⟨ax,ha⟩) b (mem_erase.mpr ⟨bx,hb⟩) hab
abbrev ExtendByUnusedColor := @p117_l06

theorem lemma_5_20_induced (G : SimpleGraph F) (k : ℕ) (hk : 0 < k)
    (h : ∀ u : Finset F, k < u.card →
      ∑ x ∈ u, (near G u x).card < u.card * k) : G.Colorable k := by
  have go (u : Finset F) : ∃ c : F → Fin k, ∀ a ∈ u, ∀ b ∈ u, G.Adj a b → c a ≠ c b := by
    induction u using Finset.strongInductionOn with
    | _ u ih =>
      rcases u.eq_empty_or_nonempty with rfl | hu
      · exact ⟨fun _ => ⟨0,hk⟩,by simp⟩
      have pick : ∃ x ∈ u, (near G u x).card < k := by
        by_cases big : k < u.card
        · exact p117_l02 G k u (h u big)
        obtain ⟨x,hx⟩ := hu
        have sub : near G u x ⊆ u.erase x := by
          intro y hy
          obtain ⟨hy',ha⟩ := mem_filter.mp hy
          exact mem_erase.mpr ⟨ha.ne.symm,hy'⟩
        exact ⟨x,hx,lt_of_le_of_lt (card_le_card sub)
          (lt_of_lt_of_le (card_lt_card (erase_ssubset hx)) (le_of_not_gt big))⟩
      obtain ⟨x,hx,hl⟩ := pick
      obtain ⟨c,hc⟩ := ih _ (erase_ssubset hx)
      exact p117_l06 G k u x hl c hc
  obtain ⟨c,hc⟩ := go univ
  exact ⟨SimpleGraph.Coloring.mk c fun {a b} => hc a (mem_univ _) b (mem_univ _)⟩
abbrev GreedyColoringFromInducedAverages := @lemma_5_20_induced

private lemma reps {A B : Type} [DecidableEq A] (f : A → B) (s : Finset A) :
    ∃ t ⊆ s, Set.InjOn f t ∧ ∀ a ∈ s, ∃ b ∈ t, f b = f a := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨t,ht,hi,hf⟩ := ih
    by_cases he : ∃ b ∈ t, f b = f a
    · refine ⟨t,ht.trans (subset_insert _ _),hi,?_⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact he
      exact hf _ h
    refine ⟨insert a t,insert_subset_insert a ht,?_,?_⟩
    · intro x hx y hy h
      rcases mem_insert.mp hx with rfl | hxt <;> rcases mem_insert.mp hy with rfl | hyt
      · rfl
      · exact (he ⟨y,hyt,h.symm⟩).elim
      · exact (he ⟨x,hxt,h⟩).elim
      · exact hi hxt hyt h
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact ⟨_,mem_insert_self _ _,rfl⟩
    obtain ⟨b,hb,e⟩ := hf x h
    exact ⟨b,mem_insert_of_mem hb,e⟩

namespace RegionData
variable (M : RegionData V E F)

lemma representative_count (u : Finset F) :
    ∃ s : Finset E, M.internal u s ∧
      (∀ e ∈ s, M.country e false ≠ M.country e true) ∧ Set.InjOn (endsOf M.country) s ∧
      (∑ x ∈ u, (near M.p115_l24 u x).card) ≤ s.card * 2 := by
  let q := endsOf M.country
  let t := univ.filter fun e => q e ⊆ u ∧ M.country e false ≠ M.country e true
  obtain ⟨s,hs,hi,hf⟩ := reps q t
  refine ⟨s,fun e he => (mem_filter.mp (hs he)).2.1,
    fun e he => (mem_filter.mp (hs he)).2.2,hi,?_⟩
  let r := fun x e => x ∈ q e
  calc
    _ ≤ ∑ x ∈ u, (s.bipartiteAbove r x).card := by
      apply sum_le_sum
      intro x hx
      have pick (y) (hy : y ∈ near M.p115_l24 u x) :
          ∃ e ∈ s.bipartiteAbove r x, q e = {x,y} := by
        obtain ⟨hy',hne,e,he⟩ := mem_filter.mp hy
        have ne : M.country e false ≠ M.country e true := by
          intro eq
          have := congrArg Finset.card he
          simp [endsOf,eq,hne] at this
        obtain ⟨d,hd,eq⟩ := hf e (mem_filter.mpr
          ⟨mem_univ _,by
            change endsOf M.country e ⊆ u
            rw [he]
            exact insert_subset hx (singleton_subset_iff.mpr hy'),ne⟩)
        have hd' := eq.trans he
        exact ⟨d,(mem_bipartiteAbove r).mpr ⟨hd,by unfold r; simp [hd']⟩,hd'⟩
      choose i hi' eq using pick
      apply card_le_card_of_injective (f := fun y =>
        ⟨i y.val y.property,hi' y.val y.property⟩)
      rintro ⟨a,ha⟩ ⟨b,hb⟩ e
      have he : i a ha = i b hb := congrArg Subtype.val e
      have hab := (eq a ha).symm.trans ((congrArg q he).trans (eq b hb))
      have h : a ∈ ({x,b} : Finset F) := hab ▸ (show a ∈ ({x,a} : Finset F) by simp)
      exact Subtype.ext (mem_singleton.mp
        ((mem_insert.mp h).resolve_left (mem_filter.mp ha).2.1.symm))
    _ = ∑ e ∈ s, (u.bipartiteBelow r e).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
    _ ≤ s.card * 2 := by
      have h (e) : u.bipartiteBelow r e ⊆ q e :=
        fun _ h => ((mem_bipartiteBelow r).mp h).2
      simpa using sum_le_sum (s := s) (f := fun e => (u.bipartiteBelow r e).card)
        (g := fun _ => 2) (fun e _ => (card_le_card (h e)).trans card_le_two)

theorem p120_l10 (k : ℕ) (hk : 6 ≤ k)
    (h : ∀ n : ℕ, k < n → 6 * ((n : ℤ) - M.chi) < (n : ℤ) * k) :
    M.p115_l24.Colorable k := by
  apply lemma_5_20_induced _ _ (by omega)
  intro u hu
  obtain ⟨s,hs,hne,hi,hb⟩ := M.representative_count u
  have h₁ : 6 ≤ u.card * k := by nlinarith
  by_cases h₂ : 3 ≤ s.card
  · have le := M.p117_l16_induced (card_pos.mp (by omega)) hs h₂ hne hi
    have lt := h u.card hu
    rw [← Nat.cast_mul] at lt
    omega
  omega
abbrev ColoringByEulerInequality := @p120_l10

theorem theorem_5_22_incidence (h : M.chi = 0) : M.p115_l24.Colorable 7 := by
  apply M.p120_l10 7 (by decide)
  intro n hn
  omega
abbrev SevenColorsAtZeroCharacteristic := @theorem_5_22_incidence

theorem theorem_5_23_incidence (h : 0 < M.chi) : M.p115_l24.Colorable 6 := by
  apply M.p120_l10 6 (by decide)
  intro n hn
  omega
abbrev SixColorsAtPositiveCharacteristic := @theorem_5_23_incidence

end RegionData
end Kinsey.TopologyOfSurfaces.Chapter05
