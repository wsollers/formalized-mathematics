import Bruckner.ElementaryRealAnalysis.Chapter04.ComponentsExamples
import Bruckner.ElementaryRealAnalysis.Chapter04.CantorGaps
import Bruckner.ElementaryRealAnalysis.Chapter11.Connected
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Path
import Mathlib.Topology.Perfect

/-! §11.10, PDF 705. The questions here ask only for disjoint open sets,
not connected regions. Group the deleted middle thirds into countably many
colours and use each colour as the radii of open square annuli. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set Metric

abbrev p705_l05 := @Chapter04.theorem_4_15

abbrev LineOpenSetComponentDecomposition := @p705_l05

/-- A precise form of the informal description: split off the interval
interior, then apply Cantor–Bendixson to the boundary. -/
theorem p705_l07 {F : Set ℝ} (hf : IsClosed F) :
    ∃ (S : Set (Set ℝ)) (C P : Set ℝ), S.Countable ∧
      (∀ I ∈ S, I.Nonempty ∧ IsOpen I ∧ I.OrdConnected) ∧ S.Pairwise Disjoint ∧
      ⋃₀ S = interior F ∧ C.Countable ∧ Perfect P ∧ interior P = ∅ ∧ F = ⋃₀ S ∪ (C ∪ P) := by
  obtain ⟨S, hs, ho, hd, he⟩ := (Chapter04.p252_l23 (interior F)).mp isOpen_interior
  obtain ⟨C, P, hC, hP, hb⟩ := exists_countable_union_perfect_of_isClosed
    (isClosed_frontier : IsClosed (frontier F))
  refine ⟨S, C, P, hs, ho, hd, he, hC, hP, ?_, ?_⟩
  · have hp : P ⊆ frontier F := by rw [hb]; exact subset_union_right
    have hi := interior_mono hp
    rw [interior_frontier hf] at hi
    exact eq_empty_of_subset_empty hi
  · rw [he, ← hb, ← closure_eq_interior_union_frontier, hf.closure_eq]

abbrev ClosedRealSetIntervalsAndBoundaryParts := @p705_l07

theorem p705_l09 (x : Rn 2) {r : ℝ} (hr : 0 < r) :
    IsClosed (sphere x r) ∧ IsOpen (ball x r) ∧ IsOpen (closedBall x r)ᶜ ∧
    (ball x r).Nonempty ∧ ((closedBall x r)ᶜ).Nonempty ∧
    Disjoint (ball x r) (closedBall x r)ᶜ ∧
    frontier (ball x r) = sphere x r ∧ frontier (closedBall x r)ᶜ = sphere x r := by
  refine ⟨isClosed_sphere, isOpen_ball, isClosed_closedBall.isOpen_compl,
    ⟨x, mem_ball_self hr⟩, ?_,
    Set.disjoint_left.mpr (fun _ h h' => h' (ball_subset_closedBall h)),
    frontier_ball x hr.ne', ?_⟩
  · obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (x := x) (r := r + 1)).mpr (by linarith)
    exact ⟨p, fun h => (by linarith [mem_sphere.mp hp, mem_closedBall.mp h] : False)⟩
  · rw [frontier_compl, frontier_closedBall x hr.ne']

abbrev CircleSeparatesInsideAndOutside := @p705_l09

private def loss (n : ℕ) := preCantorSet n \ preCantorSet (n + 1)

private theorem lossOpen (n : ℕ) : IsOpen (loss n) := by
  unfold loss
  rw [← (Chapter04.p257_l15 n).2.2.2.2]
  apply isOpen_sUnion
  rintro _ ⟨w, rfl⟩
  exact isOpen_Ioo

private theorem lossUnique {x : ℝ} {m n : ℕ} (hm : x ∈ loss m) (hn : x ∈ loss n) :
    m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact (hm.2 (preCantorSet_antitone (Nat.succ_le_of_lt h) hn.1)).elim
  · exact h
  · exact (hn.2 (preCantorSet_antitone (Nat.succ_le_of_lt h) hm.1)).elim

private theorem nearLoss (n : ℕ) {x : ℝ} (hx : x ∈ preCantorSet n) :
    ∃ y ∈ loss n, dist x y ≤ (1 / 3 : ℝ) ^ n := by
  have aux (k : ℕ) (z : ℝ) (hz : z ∈ preCantorSet k) :
      ∃ w : List Bool, w.length = k ∧ ∃ y ∈ Chapter04.CantorGapInterval w,
        dist z y ≤ (1 / 3 : ℝ) ^ k := by
    induction k generalizing z with
    | zero =>
      refine ⟨[], rfl, 1 / 2, ?_, ?_⟩
      · change (1 / 3 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 2 / 3
        constructor <;> norm_num
      · obtain ⟨hl, hr⟩ := (show z ∈ Icc (0 : ℝ) 1 from hz)
        rw [Real.dist_eq, abs_le, pow_zero]
        constructor <;> linarith
    | succ k ih =>
      obtain ⟨b, t, ht, rfl⟩ : ∃ (b : Bool) (t : ℝ), t ∈ preCantorSet k ∧
          ((if b then 2 else 0) + t) / 3 = z := by
        rw [preCantorSet_succ] at hz
        rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
        · exact ⟨false, t, ht, by simp⟩
        · exact ⟨true, t, ht, rfl⟩
      obtain ⟨w, hw, y, hy, hd⟩ := ih t ht
      refine ⟨b :: w, by simp [hw], ((if b then 2 else 0) + y) / 3, ?_, ?_⟩
      · simp only [Chapter04.CantorGapInterval, Chapter04.cantorGapInterval,
          Chapter04.cantorGapPoint, mem_Ioo] at hy ⊢
        constructor <;> linarith [hy.1, hy.2]
      · rw [Real.dist_eq, abs_le] at hd
        rw [Real.dist_eq, abs_le, pow_succ]
        constructor <;> linarith [hd.1, hd.2]
  obtain ⟨w, hw, y, hy, hd⟩ := aux n x hx
  refine ⟨y, ?_, hd⟩
  unfold loss
  rw [← (Chapter04.p257_l15 n).2.2.2.2]
  exact mem_sUnion.mpr ⟨Chapter04.CantorGapInterval w, ⟨⟨w, hw⟩, rfl⟩, hy⟩

private def colour (i : ℕ) : Set ℝ := ⋃ k, loss (Nat.pair i k)

private theorem colourOpen (i : ℕ) : IsOpen (colour i) := isOpen_iUnion fun _ => lossOpen _

private theorem colourBound (i : ℕ) : colour i ⊆ Icc 0 1 := by
  intro x hx
  obtain ⟨_, hy⟩ := mem_iUnion.mp hx
  exact preCantorSet_subset_unitInterval hy.1

private theorem colourDisjoint {i j : ℕ} (h : i ≠ j) : Disjoint (colour i) (colour j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨_, ha⟩ := mem_iUnion.mp hx
  obtain ⟨_, hb⟩ := mem_iUnion.mp hy
  exact h (Nat.pair_eq_pair.mp (lossUnique ha hb)).1

private theorem colourBoundary (i : ℕ) : frontier (colour i) = cantorSet := by
  rw [(colourOpen i).frontier_eq]
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    apply mem_iInter.mpr
    intro n
    induction n with
    | zero => exact closure_minimal (colourBound i) isClosed_Icc hx
    | succ n ih =>
      by_contra hout
      have hm : x ∈ loss n := ⟨ih, hout⟩
      obtain ⟨z, hz, hzi⟩ := _root_.mem_closure_iff.mp hx _ (lossOpen n) hm
      obtain ⟨k, hk⟩ := mem_iUnion.mp hzi
      exact hn (mem_iUnion.mpr ⟨k, (lossUnique hz hk) ▸ hm⟩)
  · intro hx
    constructor
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
      obtain ⟨y, hy, hd⟩ := nearLoss (Nat.pair i k) (mem_iInter.mp hx _)
      exact ⟨y, mem_iUnion.mpr ⟨k, hy⟩, hd.trans_lt
        ((pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
          (by norm_num) (Nat.right_le_pair i k)).trans_lt hk)⟩
    · intro hy
      obtain ⟨k, hk⟩ := mem_iUnion.mp hy
      exact hk.2 (mem_iInter.mp hx _)

private def squareLevel (p : Rn 2) : ℝ := max |p 0| |p 1| - 1

private theorem levelCont : Continuous squareLevel :=
  ((ConnectedAux.coord 0).abs.max (ConnectedAux.coord 1).abs).sub continuous_const

private def shells (i : ℕ) : Set (Rn 2) := squareLevel ⁻¹' colour i

private def banks := squareLevel ⁻¹' cantorSet

private theorem shellBoundary (i : ℕ) : frontier (shells i) = banks := by
  apply Subset.antisymm
  · have h := levelCont.frontier_preimage_subset (colour i)
    rw [colourBoundary] at h
    exact h
  have ho : IsOpen (shells i) := (colourOpen i).preimage levelCont
  rw [ho.frontier_eq]
  intro p hp
  change squareLevel p ∈ cantorSet at hp
  have h : squareLevel p ∈ closure (colour i) \ colour i := by
    rw [← (colourOpen i).frontier_eq, colourBoundary]
    exact hp
  have h₀ : 0 < squareLevel p + 1 := by linarith [(cantorSet_subset_unitInterval hp).1]
  let γ := fun t : ℝ => ((t + 1) / (squareLevel p + 1)) • p
  have hγ : Continuous γ :=
    ((continuous_id.add (continuous_const (y := (1 : ℝ)))).div_const
      (squareLevel p + 1)).smul (continuous_const (y := p))
  have hm : MapsTo γ (colour i) (shells i) := by
    intro t ht
    have ht₀ := (colourBound i ht).1
    have hq : 0 ≤ (t + 1) / (squareLevel p + 1) := div_nonneg (by linarith) h₀.le
    change squareLevel (γ t) ∈ colour i
    have he : squareLevel (γ t) = t := by
      let q := (t + 1) / (squareLevel p + 1)
      change max |q * p 0| |q * p 1| - 1 = t
      rw [abs_mul, abs_mul, abs_of_nonneg hq, ← mul_max_of_nonneg _ _ hq]
      rw [show max |p 0| |p 1| = squareLevel p + 1 by unfold squareLevel; ring]
      exact (congrArg (fun x : ℝ => x - 1) (div_mul_cancel₀ (t + 1) h₀.ne')).trans
        (add_sub_cancel_right t 1)
    rwa [he]
  have hc := hm.closure hγ h.1
  rw [show γ (squareLevel p) = p by simp [γ, h₀.ne']] at hc
  exact ⟨hc, h.2⟩

private theorem bankArc :
    ∃ g : ℝ → Rn 2, Continuous g ∧ Function.Injective g ∧ MapsTo g (Icc 0 1) banks := by
  refine ⟨fun x => !₂[1, x], ConnectedAux.pair.comp (continuous_const.prodMk continuous_id),
    fun _ _ h => congrArg (fun p : Rn 2 => p 1) h, ?_⟩
  intro x hx
  change max |(1 : ℝ)| |x| - 1 ∈ cantorSet
  rw [abs_one, abs_of_nonneg hx.1, max_eq_left hx.2, sub_self]
  exact zero_mem_cantorSet

private theorem bankNontrivial : banks.Nontrivial := by
  obtain ⟨g, _, hi, hm⟩ := bankArc
  exact ⟨g 0, hm (left_mem_Icc.mpr zero_le_one), g 1, hm (right_mem_Icc.mpr zero_le_one),
    fun h => zero_ne_one (hi h)⟩

private theorem shellsProperties (i : ℕ) :
    IsOpen (shells i) ∧ (shells i).Nonempty ∧ Bornology.IsBounded (shells i) ∧
    frontier (shells i) = banks := by
  refine ⟨(colourOpen i).preimage levelCont, ?_, ?_, shellBoundary i⟩
  · obtain ⟨p, hp, _⟩ := bankNontrivial
    rw [← shellBoundary i] at hp
    exact closure_nonempty_iff.mp ⟨p, frontier_subset_closure hp⟩
  · have hk : IsCompact ((Icc (-2 : ℝ) 2) ×ˢ (Icc (-2 : ℝ) 2)) :=
      isCompact_Icc.prod isCompact_Icc
    apply (hk.image ConnectedAux.pair).isBounded.subset
    intro p hp
    change squareLevel p ∈ colour i at hp
    have h : max |p 0| |p 1| - 1 ≤ 1 := (colourBound i hp).2
    have hm : max |p 0| |p 1| ≤ 2 := by linarith
    exact ⟨(p 0, p 1), ⟨abs_le.mp (max_le_iff.mp hm).1, abs_le.mp (max_le_iff.mp hm).2⟩,
      ConnectedAux.eta p⟩

private theorem shellsDisjoint {i j : ℕ} (h : i ≠ j) : Disjoint (shells i) (shells j) :=
  Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (colourDisjoint h) hx hy

theorem p705_l11 :
    ∃ (B : Set (Rn 2)) (U : ℕ → Set (Rn 2)), IsClosed B ∧ B.Nontrivial ∧
      (∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Bornology.IsBounded (U i) ∧ frontier (U i) = B) ∧
      ∀ i j, i ≠ j → Disjoint (U i) (U j) :=
  ⟨banks, shells, isClosed_cantorSet.preimage levelCont, bankNontrivial, shellsProperties,
    fun _ _ h => shellsDisjoint h⟩

abbrev InfinitelyManyBoundedOpenSetsWithOneBoundary := p705_l11

theorem p705_l12 (n : ℕ) :
    ∃ (B : Set (Rn 2)) (U : Fin n → Set (Rn 2)), IsClosed B ∧ B.Nontrivial ∧
      (∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Bornology.IsBounded (U i) ∧ frontier (U i) = B) ∧
      ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
  obtain ⟨B, U, hc, hn, ho, hd⟩ := p705_l11
  exact ⟨B, fun i => U i.val, hc, hn, fun i => ho i.val,
    fun i j hij => hd _ _ (fun h => hij (Fin.ext h))⟩

abbrev FinitelyManyBoundedOpenSetsWithOneBoundary := p705_l12

abbrev p705_l12_three := p705_l12 3

abbrev ThreeOpenSetsWithOneBoundary := p705_l12_three

abbrev p705_l12_five := p705_l12 5

abbrev FiveOpenSetsWithOneBoundary := p705_l12_five

theorem p705_l14_counterexample :
    ∃ (B : Set (Rn 2)) (U : ℕ → Set (Rn 2)), IsClosed B ∧
      (∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Bornology.IsBounded (U i) ∧ frontier (U i) = B) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧ ¬ IsPreconnected B ∧
      ∃ g : ℝ → Rn 2, Continuous g ∧ Function.Injective g ∧ MapsTo g (Icc 0 1) B := by
  refine ⟨banks, shells, isClosed_cantorSet.preimage levelCont, shellsProperties,
    fun _ _ h => shellsDisjoint h, ?_, bankArc⟩
  intro hc
  have h₀ : squareLevel !₂[1, 0] = 0 := by
    change max |(1 : ℝ)| |(0 : ℝ)| - 1 = 0
    norm_num
  have h₁ : squareLevel !₂[2, 0] = 1 := by
    change max |(2 : ℝ)| |(0 : ℝ)| - 1 = 1
    norm_num
  have hmem₀ : (!₂[1, 0] : Rn 2) ∈ banks := by
    change squareLevel !₂[1, 0] ∈ cantorSet
    rw [h₀]
    exact zero_mem_cantorSet
  have hmem₁ : (!₂[2, 0] : Rn 2) ∈ banks := by
    change squareLevel !₂[2, 0] ∈ cantorSet
    rw [h₁]
    apply mem_iInter.mpr
    intro n
    induction n with
    | zero => exact ⟨zero_le_one, le_rfl⟩
    | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩
  obtain ⟨p, hp, he⟩ := hc.intermediate_value hmem₀ hmem₁ levelCont.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc (squareLevel !₂[1, 0]) (squareLevel !₂[2, 0]) by
      rw [h₀, h₁]
      norm_num)
  have h : (1 / 2 : ℝ) ∈ cantorSet := he ▸ (show squareLevel p ∈ cantorSet from hp)
  have hgap := mem_iInter.mp h 1
  rw [preCantorSet_succ 0, preCantorSet_zero] at hgap
  rcases hgap with ⟨x, ⟨hl, hr⟩, hx⟩ | ⟨x, ⟨hl, hr⟩, hx⟩ <;> linarith

abbrev CommonBoundaryCanBeDisconnectedAndContainAnArc := p705_l14_counterexample

/-- Open statement, not a proof. The book does not specify admissible maps.
Use a finite graph drawn in the plane, indexing each edge once by its
increasing pair of endpoints. Simple arcs may meet only at shared vertices. -/
def p705_l17 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Fin n → Rn 2), Function.Injective p →
    let E := {ij : Fin n × Fin n // ij.1 < ij.2 ∧ G.Adj ij.1 ij.2}
    ∀ γ : (e : E) → Path (p e.val.1) (p e.val.2),
      let arc := fun e : E => (γ e) '' Ioo (0 : unitInterval) 1
      (∀ e, Function.Injective (γ e)) →
      (∀ e, Disjoint (arc e) (range p)) →
      Pairwise (fun e f => Disjoint (arc e) (arc f)) →
      G.Colorable 4

abbrev PlanarFourColorStatement := p705_l17

theorem p705_l25 {B : Set (Rn 2)} {U : Fin 5 → Set (Rn 2)}
    (hb : B.Nontrivial) (hf : ∀ i, frontier (U i) = B) (k : ℕ) :
    (∃ c : Fin 5 → Fin k, ∀ i j, i ≠ j →
      (frontier (U i) ∩ frontier (U j)).Nontrivial → c i ≠ c j) ↔ 5 ≤ k := by
  constructor
  · rintro ⟨c, hc⟩
    have hi : Function.Injective c := by
      intro i j h
      by_contra hne
      exact hc i j hne (by rw [hf, hf, inter_self]; exact hb) h
    simpa using Fintype.card_le_of_injective c hi
  · intro h
    exact ⟨fun i => ⟨i.val, i.isLt.trans_le h⟩,
      fun _ _ hne _ he => hne (Fin.ext (congrArg (fun z : Fin k => z.val) he))⟩

abbrev FiveCommonBoundariesRequireExactlyFiveColors := @p705_l25

theorem p705_l19_counterexample :
    ∃ U : Fin 5 → Set (Rn 2),
      (∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Bornology.IsBounded (U i)) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
      ¬ ∃ c : Fin 5 → Fin 4, ∀ i j, i ≠ j →
        (frontier (U i) ∩ frontier (U j)).Nontrivial → c i ≠ c j := by
  obtain ⟨B, U, _, hb, ho, hd⟩ := p705_l12_five
  refine ⟨U, fun i => ⟨(ho i).1, (ho i).2.1, (ho i).2.2.1⟩, hd, ?_⟩
  rw [p705_l25 (U := U) hb (fun i => (ho i).2.2.2)]
  norm_num

abbrev LooseFourColorAssertionFailsForArbitraryOpenRegions := p705_l19_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter11
