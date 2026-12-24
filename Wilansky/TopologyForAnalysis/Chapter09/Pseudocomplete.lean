import Wilansky.TopologyForAnalysis.Chapter09.Nested
import Wilansky.TopologyForAnalysis.Chapter02.ClopenBases
import Wilansky.TopologyForAnalysis.Chapter07.Countable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology TopologicalSpace Chapter02 Function
variable {X : Type*} [TopologicalSpace X]

def problem_9_3_205_def (X : Type*) [TopologicalSpace X] :=
  ∃ B : ℕ → Set (Set X), (∀ n, Pseudobase (B n)) ∧
    ∀ V : ℕ → Set X, (∀ n, V n ∈ B n) → (∀ n, closure (V (n+1)) ⊆ V n) →
      (⋂ n, V n).Nonempty
abbrev Pseudocomplete := problem_9_3_205_def

private theorem shrinkInto [RegularSpace X] {family : Set (Set X)}
    (base : Pseudobase family) {U : Set X} (opened : IsOpen U) (inhabited : U.Nonempty) :
    ∃ V ∈ family, closure V ⊆ U := by
  obtain ⟨point, inside⟩ := inhabited
  obtain ⟨K, near, closed, smaller⟩ := exists_mem_nhds_isClosed_subset (opened.mem_nhds inside)
  obtain ⟨V, member, fits⟩ := base.2 _ isOpen_interior ⟨point, mem_interior_iff_mem_nhds.mpr near⟩
  exact ⟨V, member, (closure_minimal (fits.trans interior_subset) closed).trans smaller⟩

theorem problem_9_3_205_baire [RegularSpace X] (complete : Pseudocomplete X) : BaireSpace X := by
  obtain ⟨B, base, meet⟩ := complete
  constructor
  intro G opened dense
  apply dense_iff_inter_open.mpr
  intro U openU inhabited
  obtain ⟨start, first, inside⟩ := shrinkInto (base 0) openU inhabited
  have step (n : ℕ) (V : B n) : ∃ W : B (n+1), closure W.val ⊆ V.val ∩ G n := by
    obtain ⟨openV, points⟩ := (base n).1 _ V.property
    obtain ⟨W, member, smaller⟩ := shrinkInto (base (n+1)) (openV.inter (opened n))
      (dense_iff_inter_open.mp (dense n) _ openV points)
    exact ⟨⟨W, member⟩, smaller⟩
  choose advance nested using step
  let chain : (n : ℕ) → B n := Nat.rec (motive := fun n => ↥(B n)) ⟨start, first⟩ advance
  obtain ⟨point, belongs⟩ := meet (fun n => (chain n).val) (fun n => (chain n).property)
    (fun n => (nested n (chain n)).trans inter_subset_left)
  exact ⟨point, inside (subset_closure (mem_iInter.mp belongs 0)), mem_iInter.mpr fun n =>
    (nested n (chain n) (subset_closure (mem_iInter.mp belongs (n+1)))).2⟩
abbrev RegularPseudocompleteBaire := @problem_9_3_205_baire

theorem problem_9_3_205_a {M : Type*} [PseudoMetricSpace M] [CompleteSpace M] :
    Pseudocomplete M := by
  let bound (n : ℕ) := 1 / ((n:ℝ) + 1)
  let B (n : ℕ) := {U : Set M | IsOpen U ∧ U.Nonempty ∧ Metric.ediam U ≤ ENNReal.ofReal (bound n)}
  refine ⟨B, fun n => ⟨fun U member => ⟨member.1, member.2.1⟩, ?_⟩, ?_⟩
  · rintro U opened ⟨x, inside⟩
    have pos : 0 < bound n := by unfold bound; positivity
    refine ⟨U ∩ Metric.ball x (bound n / 2),
      ⟨opened.inter Metric.isOpen_ball, ⟨x, inside, Metric.mem_ball_self (half_pos pos)⟩,
        (Metric.ediam_mono inter_subset_right).trans (p187_l23 x pos).2⟩, inter_subset_left⟩
  · intro V selected nested
    have shrink : Tendsto (fun n => Metric.ediam (closure (V n))) atTop (𝓝 0) := by
      have vanishes : Tendsto (fun n => ENNReal.ofReal (bound n)) atTop (𝓝 0) := by
        simpa [bound, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds vanishes
        (fun _ => bot_le) fun n => by rw [Metric.ediam_closure]; exact (selected n).2.2
    obtain ⟨point, all⟩ := theorem_9_3_1 (fun _ => isClosed_closure)
      (fun n => (selected n).2.1.closure)
      (antitone_nat_of_succ_le fun n => (nested n).trans subset_closure) shrink
    exact ⟨point, mem_iInter.mpr fun n => nested n (mem_iInter.mp all (n+1))⟩
abbrev CompleteSemimetricPseudocomplete := @problem_9_3_205_a

theorem problem_9_3_205_b [RegularSpace X] [LocallyCompactSpace X] : Pseudocomplete X := by
  let B := {U : Set X | IsOpen U ∧ U.Nonempty ∧ IsCompact (closure U)}
  refine ⟨fun _ => B, fun _ => ⟨fun U member => ⟨member.1, member.2.1⟩, ?_⟩, ?_⟩
  · rintro U opened ⟨x, member⟩
    obtain ⟨V, openV, inside, smaller, compact⟩ := exists_open_between_and_isCompact_closure
      isCompact_singleton opened (singleton_subset_iff.mpr member)
    exact ⟨V, ⟨openV, ⟨x, inside rfl⟩, compact⟩, subset_closure.trans smaller⟩
  · intro V selected nested
    obtain ⟨point, all⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => closure (V n)) (fun n => (nested n).trans subset_closure)
      (fun n => (selected n).2.1.closure) (selected 0).2.2 (fun _ => isClosed_closure)
    exact ⟨point, mem_iInter.mpr fun n => nested n (mem_iInter.mp all (n+1))⟩
abbrev LocallyCompactRegularPseudocomplete := @problem_9_3_205_b

theorem problem_9_3_3 [RegularSpace X]
    (locality : ∀ x : X, ∃ K ∈ 𝓝 x, IsCountablyCompact K) : BaireSpace X := by
  apply problem_9_3_205_baire
  let B := {U : Set X | IsOpen U ∧ U.Nonempty ∧ ∃ K, U ⊆ K ∧ IsCountablyCompact K}
  refine ⟨fun _ => B, fun _ => ⟨fun U member => ⟨member.1, member.2.1⟩, ?_⟩, ?_⟩
  · rintro U opened ⟨x, member⟩
    obtain ⟨K, near, compact⟩ := locality x
    exact ⟨U ∩ interior K, ⟨opened.inter isOpen_interior,
      ⟨x, member, mem_interior_iff_mem_nhds.mpr near⟩,
      K, inter_subset_right.trans interior_subset, compact⟩, inter_subset_left⟩
  · intro V selected nested
    obtain ⟨K, contains, compact⟩ := (selected 0).2.2
    have decreasing : Antitone V := antitone_nat_of_succ_le fun n => subset_closure.trans (nested n)
    choose point belongs using fun n => (selected n).2.1
    obtain ⟨x, _, cluster⟩ := Chapter07.p143_l37.mp compact point
      (fun n => contains (decreasing (Nat.zero_le n) (belongs n)))
    refine ⟨x, mem_iInter.mpr fun n => nested n (isClosed_closure.mem_of_mapClusterPt cluster ?_)⟩
    exact eventually_atTop.mpr ⟨n+1, fun k after => subset_closure (decreasing after (belongs k))⟩
abbrev RegularLocallyCountablyCompactBaire := @problem_9_3_3

-- A coordinate first restricted at stage n needs witnesses for the missed stages.
private def padded (B : ℕ → Set (Set X)) (n : ℕ) (U : Set X) :=
  ∃ V : ℕ → Set X, V n = U ∧ (∀ k ≤ n, V k ∈ B k) ∧
    ∀ k < n, closure (V (k+1)) ⊆ V k

private theorem refinePadded [RegularSpace X] {B : ℕ → Set (Set X)} (base : ∀ n, Pseudobase (B n))
    (n : ℕ) (U : Set X) (opened : IsOpen U) (inhabited : U.Nonempty) :
    ∃ W, padded B n W ∧ W ⊆ U := by
  induction n with
  | zero =>
    obtain ⟨W, member, inside⟩ := (base 0).2 U opened inhabited
    exact ⟨W, ⟨fun _ => W, rfl, fun k hk => by obtain rfl := Nat.eq_zero_of_le_zero hk; exact member,
      fun k hk => by omega⟩, inside⟩
  | succ n previous =>
    obtain ⟨_, ⟨V, rfl, selected, nested⟩, inside⟩ := previous
    obtain ⟨openV, points⟩ := (base n).1 _ (selected n le_rfl)
    obtain ⟨W, member, smaller⟩ := shrinkInto (base (n+1)) openV points
    refine ⟨W, ⟨fun k => if k = n+1 then W else V k, by simp, ?_, ?_⟩,
      subset_closure.trans (smaller.trans inside)⟩
    · intro k hk
      by_cases last : k = n+1
      · subst k; simpa using member
      · simpa only [if_neg last] using selected k (by omega)
    · intro k hk
      by_cases last : k = n
      · subst k; simpa using smaller
      · simp only [if_neg (show k + 1 ≠ n + 1 by omega), if_neg (show k ≠ n + 1 by omega)]
        exact nested k (by omega)

private theorem delayedMeet {B : ℕ → Set (Set X)}
    (meet : ∀ V : ℕ → Set X, (∀ n, V n ∈ B n) → (∀ n, closure (V (n+1)) ⊆ V n) →
      (⋂ n, V n).Nonempty) (U : ℕ → Set X) (first : (U 0).Nonempty)
    (choices : ∀ n, U n = univ ∨ padded B n (U n))
    (nested : ∀ n, closure (U (n+1)) ⊆ U n) : (⋂ n, U n).Nonempty := by
  classical
  have decreasing : Antitone U := antitone_nat_of_succ_le fun n => subset_closure.trans (nested n)
  by_cases active : ∃ n, U n ≠ univ
  · obtain ⟨k, proper⟩ := active
    obtain ⟨V, endAt, selected, inner⟩ := (choices k).resolve_left proper
    let W (n : ℕ) := if n ≤ k then V n else U n
    have agrees (n : ℕ) (after : k ≤ n) : W n = U n := by
      rcases after.eq_or_lt with rfl | before
      · simp [W, endAt]
      · simp [W, before.not_ge]
    have valid (n : ℕ) : W n ∈ B n := by
      by_cases early : n ≤ k
      · simpa [W, early] using selected n early
      · have after : k ≤ n := by omega
        have properN : U n ≠ univ := fun full => proper
          (eq_univ_of_univ_subset (full ▸ decreasing after))
        obtain ⟨P, equality, members, _⟩ := (choices n).resolve_left properN
        rw [agrees n after, ← equality]
        exact members n le_rfl
    have steps (n : ℕ) : closure (W (n+1)) ⊆ W n := by
      by_cases early : n < k
      · simpa [W, early.le, Nat.succ_le_of_lt early] using inner n early
      · rw [agrees n (by omega), agrees (n+1) (by omega)]
        exact nested n
    obtain ⟨x, all⟩ := meet W valid steps
    refine ⟨x, mem_iInter.mpr fun n => decreasing (le_max_left n k) ?_⟩
    rw [← agrees _ (le_max_right n k)]
    exact mem_iInter.mp all _
  · push Not at active
    obtain ⟨x, _⟩ := first
    exact ⟨x, mem_iInter.mpr fun n => (active n).symm ▸ mem_univ x⟩

theorem problem_9_3_205_c {I : Type*} {A : I → Type*} [∀ i, TopologicalSpace (A i)]
    [∀ i, RegularSpace (A i)] (complete : ∀ i, Pseudocomplete (A i)) :
    Pseudocomplete (∀ i, A i) := by
  classical
  choose B base meet using complete
  let boxes (n : ℕ) := {V : Set (∀ i, A i) | IsOpen V ∧ V.Nonempty ∧
    ∃ U : ∀ i, Set (A i), V = univ.pi U ∧ ∀ i, U i = univ ∨ padded (B i) n (U i)}
  refine ⟨boxes, fun n => ⟨fun V member => ⟨member.1, member.2.1⟩, ?_⟩, ?_⟩
  · rintro U opened ⟨point, belongs⟩
    obtain ⟨I₀, sides, near, fits⟩ := isOpen_pi_iff.mp opened point belongs
    have refineSide (i : I) : ∃ W : Set (A i), IsOpen W ∧ W.Nonempty ∧
        (W = univ ∨ padded (B i) n W) ∧ (i ∈ I₀ → W ⊆ sides i) ∧ (i ∉ I₀ → W = univ) := by
      by_cases restricted : i ∈ I₀
      · obtain ⟨W, valid, inside⟩ := refinePadded (base i) n _ (near i restricted).1
          ⟨_, (near i restricted).2⟩
        obtain ⟨V, equality, members, nested⟩ := valid
        have good := (base i n).1 _ (members n le_rfl)
        rw [equality] at good
        exact ⟨W, good.1, good.2, .inr ⟨V, equality, members, nested⟩,
          fun _ => inside, fun absent => (absent restricted).elim⟩
      · exact ⟨univ, isOpen_univ, ⟨point i, trivial⟩, .inl rfl,
          fun included => (restricted included).elim, fun _ => rfl⟩
    choose W openW points allowed smaller free using refineSide
    choose pick member using points
    have box : univ.pi W = (I₀ : Set I).pi W := by
      ext x
      exact ⟨fun h i _ => h i trivial, fun h i _ => by
        by_cases restricted : i ∈ I₀
        · exact h i restricted
        · rw [free i restricted]; trivial⟩
    refine ⟨univ.pi W, ⟨by rw [box]; exact isOpen_set_pi I₀.finite_toSet fun i _ => openW i,
      ⟨pick, fun i _ => member i⟩, W, rfl, allowed⟩, fun x belongs => fits ?_⟩
    exact fun i restricted => smaller i restricted (belongs i trivial)
  · intro V selected nested
    choose U box allowed using fun n => (selected n).2.2
    choose point member using fun n => (selected n).2.1
    have each (n : ℕ) (i : I) : point n i ∈ U n i := (box n ▸ member n : point n ∈ univ.pi (U n)) i trivial
    have steps (i : I) (n : ℕ) : closure (U (n+1) i) ⊆ U n i := by
      intro y belongs
      have inside : update (point (n+1)) i y ∈ closure (V (n+1)) := by
        rw [box, mem_closure_pi]
        intro j _
        by_cases same : j = i
        · subst j; simpa using belongs
        · rw [update_of_ne same]; exact subset_closure (each _ _)
      have previousBox := nested n inside
      rw [box] at previousBox
      simpa using previousBox i trivial
    choose x all using fun i => delayedMeet (meet i) (fun n => U n i)
      ⟨_, each 0 i⟩ (fun n => allowed n i) (steps i)
    exact ⟨x, mem_iInter.mpr fun n => by rw [box]; exact fun i _ => mem_iInter.mp (all i) n⟩
abbrev ArbitraryRegularPseudocompleteProduct := @problem_9_3_205_c

theorem problem_9_3_206 {I : Type*} {A : I → Type*} [∀ i, PseudoMetricSpace (A i)]
    [∀ i, CompleteSpace (A i)] : BaireSpace (∀ i, A i) :=
  problem_9_3_205_baire (problem_9_3_205_c fun _ => problem_9_3_205_a)
abbrev ArbitraryCompleteSemimetricProductBaire := @problem_9_3_206

end Wilansky.TopologyForAnalysis.Chapter09
