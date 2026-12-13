import Bruckner.ElementaryRealAnalysis.Chapter11.Coordinates
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.Separation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §11.10. Separation in the ambient Euclidean space, graphs and nested sets.
The empty set satisfies the book's definition of connectedness. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set Metric

variable {n m : ℕ}

def definition_11_50_separation (S U V : Set (Rn n)) : Prop :=
  IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ S ⊆ U ∪ V ∧
    (S ∩ U).Nonempty ∧ (S ∩ V).Nonempty

abbrev SeparateInEuclideanSpace := @definition_11_50_separation

/-- Mathlib permits overlap outside `S`. Complete normality separates the two traces
by open sets which are disjoint even outside `S`. -/
theorem definition_11_50 (S : Set (Rn n)) :
    IsPreconnected S ↔ ¬ ∃ U V, SeparateInEuclideanSpace S U V := by
  constructor
  · rintro h ⟨U, V, hu, hv, hd, hc, ha, hb⟩
    obtain ⟨x, _, hx, hy⟩ := h U V hu hv hc ha hb
    exact Set.disjoint_left.mp hd hx hy
  intro h U V hu hv hc ha hb
  by_contra he
  have d₁ : Disjoint (S ∩ U) V :=
    Set.disjoint_left.mpr fun x hx hy => he ⟨x, hx.1, hx.2, hy⟩
  have d₂ : Disjoint U (S ∩ V) :=
    Set.disjoint_left.mpr fun x hx hy => he ⟨x, hy.1, hx, hy.2⟩
  obtain ⟨A, B, hA, hB, h₁, h₂, hd⟩ : SeparatedNhds (S ∩ U) (S ∩ V) :=
    separatedNhds_iff_disjoint.mpr (completely_normal
      ((d₁.closure_left hv).mono_right inter_subset_right)
      ((d₂.closure_right hu).mono_left inter_subset_right))
  refine h ⟨A, B, hA, hB, hd, ?_, ?_, ?_⟩
  · intro x hx
    exact (hc hx).imp (fun hxu => h₁ ⟨hx, hxu⟩) (fun hxv => h₂ ⟨hx, hxv⟩)
  · exact ha.mono fun _ hx => ⟨hx.1, h₁ hx⟩
  · exact hb.mono fun _ hx => ⟨hx.1, h₂ hx⟩

abbrev ConnectedIffNoAmbientOpenSeparation := @definition_11_50

namespace ConnectedAux

theorem coord (i : Fin 2) : Continuous (fun p : Rn 2 => p i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i

theorem pair : Continuous (fun p : ℝ × ℝ => (!₂[p.1, p.2] : Rn 2)) := by
  have h : Continuous (fun p : ℝ × ℝ => ![p.1, p.2]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  exact (CartesianCoordinateEquivalence 2).symm.continuous.comp h

theorem eta (p : Rn 2) : (!₂[p 0, p 1] : Rn 2) = p := by
  apply (CartesianCoordinateEquivalence 2).injective
  funext i
  fin_cases i <;> rfl

/-- An open cut cannot disconnect what remains if its entire contact with the
remainder is connected. Used both for vertical cuts and for digging ponds. -/
theorem cut {S U : Set (Rn n)} (hs : IsPreconnected S) (hu : IsOpen U)
    (hc : IsPreconnected (S ∩ frontier U)) : IsPreconnected (S \ U) := by
  rw [hu.frontier_eq] at hc
  rw [isPreconnected_closed_iff]
  intro A B ha hb hcov hx hy
  have attach : ∀ C D : Set (Rn n), IsClosed C → IsClosed D →
      S \ U ⊆ C ∪ D → ((S \ U) ∩ C).Nonempty → ((S \ U) ∩ D).Nonempty →
      (((S \ U) ∩ D) ∩ closure U).Nonempty ∨ ((S \ U) ∩ (C ∩ D)).Nonempty := by
    rintro C D hC hD h ⟨x, hxs, hxc⟩ ⟨y, hys, hyd⟩
    have cover : S ⊆ (C ∪ closure U) ∪ (D ∩ Uᶜ) := by
      intro p hp
      by_cases hpu : p ∈ U
      · exact Or.inl (Or.inr (subset_closure hpu))
      exact (h ⟨hp, hpu⟩).imp Or.inl (fun hpd => ⟨hpd, hpu⟩)
    obtain ⟨z, hz, hzc, hzd, hzu⟩ := isPreconnected_closed_iff.mp hs _ _
      (hC.union isClosed_closure) (hD.inter hu.isClosed_compl) cover
      ⟨x, hxs.1, Or.inl hxc⟩ ⟨y, hys.1, hyd, hys.2⟩
    rcases hzc with hzc | hzc
    · exact Or.inr ⟨z, ⟨hz, hzu⟩, hzc, hzd⟩
    · exact Or.inl ⟨z, ⟨⟨hz, hzu⟩, hzd⟩, hzc⟩
  rcases attach A B ha hb hcov hx hy with ⟨y, ⟨hyu, hyb⟩, hyc⟩ | doneAB
  · rcases attach B A hb ha (by rwa [union_comm]) hy hx with
      ⟨x, ⟨hxu, hxa⟩, hxc⟩ | doneBA
    · obtain ⟨z, hz, h⟩ := isPreconnected_closed_iff.mp hc A B ha hb
        (fun _ hp => hcov ⟨hp.1, hp.2.2⟩)
        ⟨x, ⟨hxu.1, hxc, hxu.2⟩, hxa⟩ ⟨y, ⟨hyu.1, hyc, hyu.2⟩, hyb⟩
      exact ⟨z, ⟨hz.1, hz.2.2⟩, h⟩
    · exact (inter_comm B A) ▸ doneBA
  · exact doneAB

end ConnectedAux

open ConnectedAux

def p706_l21 : Set (Rn 2) := {p | p 0 ^ 2 ≤ p 1 ∧ p 1 ≤ 2 * p 0 ^ 2}

abbrev ParabolicBand := p706_l21

theorem exercise_11_10_2_i (x : Rn 2) (r : ℝ) :
    IsPreconnected (closedBall x r) :=
  (convex_closedBall x r).isPreconnected

abbrev ClosedDisksAreConnected := exercise_11_10_2_i

theorem exercise_11_10_2_ii {f : ℝ → ℝ} (hf : Continuous f) :
    IsPreconnected (range (fun x => (!₂[x, f x] : Rn 2))) :=
  isPreconnected_range (ConnectedAux.pair.comp (continuous_id.prodMk hf))

abbrev ContinuousGraphsAreConnected := @exercise_11_10_2_ii

theorem exercise_11_10_2_iii : IsPreconnected ParabolicBand := by
  apply isPreconnected_of_forall (0 : Rn 2)
  intro p hp
  let γ := fun t : ℝ => (!₂[t * p 0, t ^ 2 * p 1] : Rn 2)
  have hγ : Continuous γ := ConnectedAux.pair.comp
    ((continuous_id.mul (continuous_const (y := p 0))).prodMk
      ((continuous_id.pow 2).mul (continuous_const (y := p 1))))
  refine ⟨range γ, ?_, ⟨0, ?_⟩, ⟨1, ?_⟩, isPreconnected_range hγ⟩
  · rintro _ ⟨t, rfl⟩
    change (t * p 0) ^ 2 ≤ t ^ 2 * p 1 ∧ t ^ 2 * p 1 ≤ 2 * (t * p 0) ^ 2
    rw [mul_pow]
    exact ⟨mul_le_mul_of_nonneg_left hp.1 (sq_nonneg t),
      (mul_le_mul_of_nonneg_left hp.2 (sq_nonneg t)).trans_eq (by ring)⟩
  · simpa only [γ, zero_mul, zero_pow (by decide : 2 ≠ 0)] using eta (0 : Rn 2)
  · simpa only [γ, one_mul, one_pow] using eta p

abbrev ParabolicBandIsConnected := exercise_11_10_2_iii

theorem p706_l29 (x : Rn 2) (r : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IsPreconnected (closedBall x r) ∧
    IsPreconnected (range (fun t => (!₂[t, f t] : Rn 2))) ∧
    IsPreconnected ParabolicBand :=
  ⟨exercise_11_10_2_i x r, exercise_11_10_2_ii hf, exercise_11_10_2_iii⟩

abbrev AllThreeExamplesAreConnected := @p706_l29

theorem exercise_11_10_3 {E : Set (Rn n)} {f : Rn n → Rn m} (hc : IsPreconnected E)
    (hf : ContinuousOn f E) : IsPreconnected (f '' E) :=
  hc.image f hf

abbrev EuclideanContinuousImagesPreserveConnectedness := @exercise_11_10_3

theorem exercise_11_10_4 {E : Set (Rn n)} {f : Rn n → ℝ} (hc : IsPreconnected E)
    (hf : ContinuousOn f E) {x y : Rn n} (hx : x ∈ E) (hy : y ∈ E) :
    uIcc (f x) (f y) ⊆ f '' E := by
  rcases le_total (f x) (f y) with h | h
  · rw [uIcc_of_le h]
    exact hc.intermediate_value hx hy hf
  · rw [uIcc_of_ge h]
    exact hc.intermediate_value hy hx hf

abbrev IntermediateValuesOnConnectedEuclideanSets := @exercise_11_10_4

private theorem clipGraph {G : Set (Rn 2)} (hc : IsPreconnected G)
    (hi : InjOn (fun p : Rn 2 => p 0) G) (a b : ℝ) :
    IsPreconnected (G ∩ {p | p 0 ∈ Icc a b}) := by
  let L : Set (Rn 2) := {p | p 0 < a}
  let R : Set (Rn 2) := {p | b < p 0}
  have hl : frontier L ⊆ {p | p 0 = a} := frontier_lt_subset_eq (coord 0) continuous_const
  have hr : frontier R ⊆ {p | b = p 0} := frontier_lt_subset_eq continuous_const (coord 0)
  have cl : (G ∩ frontier L).Subsingleton := by
    intro x hx y hy
    exact hi hx.1 hy.1 ((show x 0 = a from hl hx.2).trans (show y 0 = a from hl hy.2).symm)
  have cr : ((G \ L) ∩ frontier R).Subsingleton := by
    intro x hx y hy
    exact hi hx.1.1 hy.1.1 ((show b = x 0 from hr hx.2).symm.trans (hr hy.2))
  have h₁ := cut (U := L) hc (isOpen_lt (coord 0) continuous_const) cl.isPreconnected
  have h₂ := cut (U := R) h₁ (isOpen_lt continuous_const (coord 0)) cr.isPreconnected
  have he : (G \ L) \ R = G ∩ {p | p 0 ∈ Icc a b} := by
    ext p
    simp only [L, R, mem_sdiff, mem_setOf_eq, mem_inter_iff, mem_Icc, not_lt, and_assoc]
  exact he ▸ h₂

theorem exercise_11_10_5 (f : ℝ → ℝ) (a b : ℝ) :
    ContinuousOn f (Icc a b) ↔
      IsClosed ((fun x => (!₂[x, f x] : Rn 2)) '' Icc a b) ∧
      IsPreconnected ((fun x => (!₂[x, f x] : Rn 2)) '' Icc a b) := by
  let g := fun x => (!₂[x, f x] : Rn 2)
  let G := g '' Icc a b
  constructor
  · intro hf
    have hg : ContinuousOn g (Icc a b) :=
      ConnectedAux.pair.comp_continuousOn (continuousOn_id.prodMk hf)
    exact ⟨(isCompact_Icc.image_of_continuousOn hg).isClosed, isPreconnected_Icc.image g hg⟩
  rintro ⟨hclosed, hc⟩
  have hi : InjOn (fun p : Rn 2 => p 0) G := by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ h
    exact congrArg g (show x = y from h)
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have avoid (t : ℝ) (ht : t ≠ f x) :
      ∃ δ > 0, ∀ z : ℝ, dist z x < δ → (!₂[z, t] : Rn 2) ∉ G := by
    have ho : IsOpen {z : ℝ | (!₂[z, t] : Rn 2) ∉ G} :=
      hclosed.isOpen_compl.preimage (ConnectedAux.pair.comp (continuous_id.prodMk continuous_const))
    have hn : (!₂[x, t] : Rn 2) ∉ G := by
      intro hx'
      have eq := hi hx' (show g x ∈ G from mem_image_of_mem g hx) rfl
      exact ht (congrArg (fun p : Rn 2 => p 1) eq)
    obtain ⟨δ, hδ, hd⟩ := Metric.isOpen_iff.mp ho x hn
    exact ⟨δ, hδ, fun _ hz => hd hz⟩
  obtain ⟨d, hd, hlo⟩ := avoid (f x - ε) (by linarith)
  obtain ⟨e, he, hhi⟩ := avoid (f x + ε) (by linarith)
  refine ⟨min d e, lt_min hd he, ?_⟩
  intro y hy hxy
  apply lt_of_not_ge
  intro hfar
  let H := G ∩ {p | p 0 ∈ uIcc y x}
  have hH : IsPreconnected H := clipGraph hc hi (y ⊓ x) (y ⊔ x)
  have hX : g x ∈ H := ⟨mem_image_of_mem g hx, right_mem_uIcc⟩
  have hY : g y ∈ H := ⟨mem_image_of_mem g hy, left_mem_uIcc⟩
  obtain ⟨p, hp, hdist⟩ := hH.intermediate_value hX hY
    ((coord 1).dist (continuous_const (y := f x))).continuousOn
    (show ε ∈ Icc (dist (f x) (f x)) (dist (f y) (f x)) from
      ⟨by simpa using hε.le, hfar⟩)
  have hnear := (Real.dist_right_le_of_mem_uIcc (show p 0 ∈ uIcc y x from hp.2)).trans_lt hxy
  change dist (p 1) (f x) = ε at hdist
  rw [Real.dist_eq] at hdist
  rcases le_total 0 (p 1 - f x) with h | h
  · rw [abs_of_nonneg h] at hdist
    apply hhi (p 0) (lt_min_iff.mp hnear).2
    rw [show f x + ε = p 1 by linarith, eta]
    exact hp.1
  · rw [abs_of_nonpos h] at hdist
    apply hlo (p 0) (lt_min_iff.mp hnear).1
    rw [show f x - ε = p 1 by linarith, eta]
    exact hp.1

abbrev ContinuousIffClosedConnectedIntervalGraph := exercise_11_10_5

theorem exercise_11_10_6 {K : ℕ → Set (Rn n)} (hd : Antitone K)
    (hk : ∀ i, IsCompact (K i)) (hc : ∀ i, IsPreconnected (K i)) :
    IsPreconnected (⋂ i, K i) := by
  rw [definition_11_50]
  rintro ⟨U, V, hu, hv, hdis, cover, ⟨x, hx, hxu⟩, ⟨y, hy, hyv⟩⟩
  let F := fun i => K i \ (U ∪ V)
  have hne : ∀ i, (F i).Nonempty := by
    intro i
    by_contra hn
    exact (definition_11_50 (K i)).mp (hc i)
      ⟨U, V, hu, hv, hdis, fun z hz => Classical.byContradiction fun h => hn ⟨z, hz, h⟩,
        ⟨x, mem_iInter.mp hx i, hxu⟩, ⟨y, mem_iInter.mp hy i, hyv⟩⟩
  have hcl : ∀ i, IsClosed (F i) := fun i => (hk i).isClosed.sdiff (hu.union hv)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun i _ h => ⟨hd (Nat.le_succ i) h.1, h.2⟩) hne
    ((hk 0).of_isClosed_subset (hcl 0) sdiff_subset) hcl
  exact (mem_iInter.mp hz 0).2 (cover (mem_iInter.mpr fun i => (mem_iInter.mp hz i).1))

abbrev DescendingCompactConnectedIntersection := @exercise_11_10_6

def note_274 (k : ℕ) : Set (Rn 2) :=
  {(!₂[0, 0] : Rn 2), !₂[1, 0]} ∪ {p | 0 < p 1 ∧ p 1 < 1 / ((k : ℝ) + 1)}

abbrev TwoPointsWithShrinkingOpenStrip := note_274

private theorem stripClosure (k : ℕ) (x : ℝ) :
    (!₂[x, 0] : Rn 2) ∈ closure {p : Rn 2 | 0 < p 1 ∧ p 1 < 1 / ((k : ℝ) + 1)} := by
  let c := 1 / ((k : ℝ) + 1)
  have h : 0 < c := by unfold c; positivity
  have h₀ : (0 : ℝ) ∈ closure (Ioo 0 c) := by
    rw [closure_Ioo h.ne]
    exact ⟨le_rfl, h.le⟩
  have hm : MapsTo (fun y : ℝ => (!₂[x, y] : Rn 2)) (Ioo 0 c)
      {p | 0 < p 1 ∧ p 1 < c} := fun _ hy => hy
  exact hm.closure (ConnectedAux.pair.comp (continuous_const.prodMk continuous_id)) h₀

theorem exercise_11_10_6_counterexample :
    Antitone TwoPointsWithShrinkingOpenStrip ∧
    (∀ k, IsPreconnected (note_274 k) ∧ ¬ IsCompact (note_274 k)) ∧
    (⋂ k, note_274 k) = {(!₂[0, 0] : Rn 2), !₂[1, 0]} ∧
    ¬ IsPreconnected (⋂ k, note_274 k) := by
  have heq : (⋂ k, note_274 k) = {(!₂[0, 0] : Rn 2), !₂[1, 0]} := by
    refine Subset.antisymm ?_ (fun p hp => mem_iInter.mpr fun _ => Or.inl hp)
    intro p hp
    by_contra h
    have hstrip : ∀ k : ℕ, 0 < p 1 ∧ p 1 < 1 / ((k : ℝ) + 1) :=
      fun k => (mem_iInter.mp hp k).resolve_left h
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (hstrip 0).1
    exact hk.asymm (hstrip k).2
  refine ⟨?_, ?_, heq, ?_⟩
  · intro i j hij p hp
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr ⟨hp.1, hp.2.trans_le (one_div_le_one_div_of_le
        (by positivity : 0 < (i : ℝ) + 1) (add_le_add (Nat.cast_le.mpr hij) le_rfl))⟩
  · intro k
    let c := 1 / ((k : ℝ) + 1)
    let S := {p : Rn 2 | 0 < p 1 ∧ p 1 < c}
    have hS : IsPreconnected S := by
      have he : (fun q : ℝ × ℝ => (!₂[q.1, q.2] : Rn 2)) '' (univ ×ˢ Ioo 0 c) = S := by
        apply Subset.antisymm
        · rintro _ ⟨q, hq, rfl⟩
          exact hq.2
        · exact fun p hp => ⟨(p 0, p 1), ⟨mem_univ _, hp⟩, eta p⟩
      rw [← he]
      exact (isPreconnected_univ.prod isPreconnected_Ioo).image _ ConnectedAux.pair.continuousOn
    have hin : S ⊆ note_274 k := fun _ h => Or.inr h
    constructor
    · apply hS.subset_closure hin
      rintro p (hp | hp)
      · rcases hp with h | h
        · rw [show p = !₂[0, 0] from h]
          exact stripClosure k 0
        · rw [show p = !₂[1, 0] from h]
          exact stripClosure k 1
      · exact subset_closure hp
    · intro hk
      have h := closure_minimal hin hk.isClosed (stripClosure k 2)
      rcases h with (h | h) | h
      · have he : (2 : ℝ) = 0 := congrArg (fun p : Rn 2 => p 0) h
        norm_num at he
      · have he : (2 : ℝ) = 1 := congrArg (fun p : Rn 2 => p 0) h
        norm_num at he
      · exact lt_irrefl (0 : ℝ) h.1
  · rw [heq]
    intro hc
    obtain ⟨p, hp, hv⟩ := hc.intermediate_value (show (!₂[0, 0] : Rn 2) ∈ _ from Or.inl rfl)
      (show (!₂[1, 0] : Rn 2) ∈ _ from Or.inr rfl) (coord 0).continuousOn
      (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
    rcases hp with h | h
    · have he : p 0 = 0 := congrArg (fun q : Rn 2 => q 0) h
      change p 0 = 1 / 2 at hv
      linarith
    · have he : p 0 = 1 := congrArg (fun q : Rn 2 => q 0) h
      change p 0 = 1 / 2 at hv
      linarith

abbrev NoncompactNestedSetsCanLoseConnectedness := exercise_11_10_6_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter11
