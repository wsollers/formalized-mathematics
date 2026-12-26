import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Envelopes
import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Families
import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Punctures
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Bornology InnerProductSpace
open scoped Topology

namespace Perron
variable {U : Set ℂ} {f u v : ℂ → ℝ} {p : ℂ} {r : ℝ}

/-- The continuous members suffice to construct the solution. The comparison
principle then recovers the supremum over all upper semicontinuous members. -/
structure Minorant (U : Set ℂ) (f u : ℂ → ℝ) : Prop where
  continuous : ContinuousOn u (closure U)
  subharmonic : Subharmonic (fun z => ↑(u z)) U
  boundary : ∀ z ∈ frontier U, u z ≤ f z

def values (U : Set ℂ) (f : ℂ → ℝ) (p : ℂ) : Set ℝ :=
  {x | ∃ u, Minorant U f u ∧ x = u p}

def envelope (U : Set ℂ) (f : ℂ → ℝ) (p : ℂ) : ℝ := sSup (values U f p)

lemma Minorant.maximum (hu : Minorant U f u) (hv : Minorant U f v) :
    Minorant U f (fun z => max (u z) (v z)) := by
  have cont := hu.continuous.sup hv.continuous
  refine ⟨cont, ⟨finiteUSC (cont.mono subset_closure).upperSemicontinuousOn, ?_⟩,
    fun z hz => max_le (hu.boundary z hz) (hv.boundary z hz)⟩
  intro q t ht inside g c h major z hz
  simp only [WithBot.coe_le_coe, max_le_iff] at major ⊢
  exact ⟨WithBot.coe_le_coe.mp (hu.subharmonic.2 q t ht inside g c h
    (fun w hw => WithBot.coe_le_coe.mpr (major w hw).1) z hz),
    WithBot.coe_le_coe.mp (hv.subharmonic.2 q t ht inside g c h
    (fun w hw => WithBot.coe_le_coe.mpr (major w hw).2) z hz)⟩

/-- Lift a minorant in a closed disc strictly inside the domain. At a point
on the seam the old submean estimate survives since the lift only raises values. -/
lemma Minorant.lift (hu : Minorant U f u) (o : IsOpen U) (a : 0 < r)
    (s : closedBall p r ⊆ U) :
    ∃ w, Minorant U f w ∧ Harmonic w (ball p r) ∧ ∀ z, u z ≤ w z := by
  classical
  obtain ⟨harm, cont, matchCircle⟩ := corollary_7_2_4 a
    (hu.continuous.mono (sphere_subset_closedBall.trans (s.trans subset_closure)))
  let w := (ball p r).piecewise (extension p r u) u
  have inside (z) (hz : z ∈ ball p r) : w z = extension p r u z :=
    piecewise_eq_of_mem _ _ _ hz
  have outside (z) (hz : z ∉ ball p r) : w z = u z :=
    piecewise_eq_of_notMem _ _ _ hz
  have higher (z) : u z ≤ w z := by
    by_cases hz : z ∈ ball p r
    · rw [inside z hz]
      exact WithBot.coe_le_coe.mp (hu.subharmonic.2 p r a s _ cont harm
        (fun y hy => by rw [matchCircle hy]) z (ball_subset_closedBall hz))
    exact (outside z hz).ge
  have regular : ContinuousOn w (closure U) := by
    apply ContinuousOn.piecewise
    · rw [frontier_ball p a.ne']
      exact fun _ hz => matchCircle hz.2
    · rw [closure_ball p a.ne']
      exact cont.mono inter_subset_right
    · exact hu.continuous.mono inter_subset_left
  have localHarmonic : Harmonic w (ball p r) := by
    intro z hz
    have agree : w =ᶠ[𝓝 z] extension p r u :=
      (isOpen_ball.eventually_mem hz).mono inside
    exact (harmonicAt_congr_nhds agree).mpr (harm z hz)
  refine ⟨w, ⟨regular, ?_, ?_⟩, localHarmonic, higher⟩
  · have usc := finiteUSC (regular.mono subset_closure).upperSemicontinuousOn
    apply (theorem_7_4_3 o usc).mpr
    intro z hz
    by_cases inner : z ∈ ball p r
    · obtain ⟨R, pos, sub, bound⟩ := smallUpper isOpen_ball
        (p190_l79 isOpen_ball localHarmonic) z inner
      exact ⟨R, pos, sub.trans (ball_subset_closedBall.trans s), bound⟩
    obtain ⟨R, pos, sub, bound⟩ := smallUpper o hu.subharmonic z hz
    refine ⟨R, pos, sub, fun t ht small => ?_⟩
    change (↑(w z) : Value) ≤ _
    rw [outside z inner]
    apply le_csInf (majorantExists ht (usc.mono
      (sphere_subset_closedBall.trans ((closedBall_subset_ball small).trans sub))))
    rintro _ ⟨g, c, major, rfl⟩
    exact averageDominates (bound t ht small) c (fun y hy =>
      (WithBot.coe_le_coe.mpr (higher y)).trans (major y hy))
  · intro z hz
    rw [o.frontier_eq] at hz
    rw [outside z (fun h => hz.2 (s (ball_subset_closedBall h)))]
    exact hu.boundary z (by rwa [o.frontier_eq])

lemma bounds (o : IsOpen U) (bounded : IsBounded U) (data : ContinuousOn f (frontier U)) :
    ∀ z ∈ closure U, (values U f z).Nonempty ∧ BddAbove (values U f z) := by
  have compact := bounded.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  obtain ⟨m, lower⟩ := compact.bddBelow_image data
  obtain ⟨M, upper⟩ := compact.bddAbove_image data
  intro z hz
  refine ⟨⟨m, fun _ => m, ⟨continuousOn_const, p190_l79 o (hc m),
    fun y hy => lower (mem_image_of_mem f hy)⟩, rfl⟩, M, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact WithBot.coe_le_coe.mp (exercise_7_4_7 o bounded
    (finiteUSC hu.continuous.upperSemicontinuousOn) hu.subharmonic
    continuousOn_const (hc M) (fun y hy =>
      WithBot.coe_le_coe.mpr ((hu.boundary y hy).trans (upper (mem_image_of_mem f hy)))) z hz)

lemma harmonic (o : IsOpen U) (bounded : IsBounded U)
    (data : ContinuousOn f (frontier U)) : Harmonic (envelope U f) U := by
  intro p hp
  obtain ⟨r, a, s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hp)
  have point : p ∈ ball p r := mem_ball_self a
  have lower (u) (hu : Minorant U f u) (z) (hz : z ∈ U) : u z ≤ envelope U f z :=
    le_csSup (bounds o bounded data z (subset_closure hz)).2 ⟨u, hu, rfl⟩
  obtain ⟨nonempty, upper⟩ := bounds o bounded data p (subset_closure hp)
  obtain ⟨x, _, limit, members⟩ := exists_seq_tendsto_sSup nonempty upper
  have liftSequence (n : ℕ) :
      ∃ w, Minorant U f w ∧ Harmonic w (ball p r) ∧ x n ≤ w p := by
    obtain ⟨u, hu, h⟩ := members n
    obtain ⟨w, hw, harm, higher⟩ := hu.lift o a s
    exact ⟨w, hw, harm, h.trans_le (higher p)⟩
  choose w hw harmonicW atCenter using liftSequence
  have convergence : compactConvergence w (envelope U f) (ball p r) := by
    intro K sub compact
    obtain ⟨C, pos, compare⟩ := corollary_7_2_8 isOpen_ball (isConnected_ball a)
      (insert_subset point sub) (compact.insert p)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε e
    have small : Tendsto (fun n => C * (envelope U f p - x n)) atTop (𝓝 0) := by
      simpa only [envelope, sub_self, mul_zero] using
        ((tendsto_const_nhds (x := sSup (values U f p))).sub limit).const_mul C
    filter_upwards [small.eventually (gt_mem_nhds e)] with n hn
    intro z hz
    have inside := s (ball_subset_closedBall (sub hz))
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (lower _ (hw n) z inside))]
    refine lt_of_le_of_lt (sub_le_iff_le_add.mpr ?_) hn
    apply csSup_le (bounds o bounded data z (subset_closure inside)).1
    rintro _ ⟨v, hv, rfl⟩
    -- Lift the maximum with an arbitrary competitor. The nonnegative harmonic
    -- difference is small on the compact set if it is small at the centre.
    obtain ⟨g, hg, harmonicG, dominates⟩ := ((hw n).maximum hv).lift o a s
    have estimate : g z - w n z ≤ C * (g p - w n p) :=
      compare (g - w n) ⟨harmonicG.sub (harmonicW n), fun y _ =>
        sub_nonneg.mpr ((le_max_left _ _).trans (dominates y))⟩
        z (mem_insert_of_mem _ hz) p (mem_insert _ _)
    exact ((le_max_right _ _).trans (dominates z)).trans (sub_le_iff_le_add.mp
      (estimate.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub (lower _ hg p hp) (atCenter n)) pos.le)))
  exact theorem_7_2_6 isOpen_ball harmonicW convergence p point

/-- Compare a lower barrier and an upper barrier by testing their sum against
a harmonic function. Split that test using the Poisson integral of the first
summand on its boundary circle. -/
lemma compare (o : IsOpen U) (bounded : IsBounded U) (hu : Minorant U f u)
    (hv : Minorant U (-f) v) : ∀ z ∈ closure U, u z ≤ -v z := by
  have cont := hu.continuous.add hv.continuous
  have sub : Subharmonic (fun z => ↑(u z + v z)) U := by
    refine ⟨finiteUSC (cont.mono subset_closure).upperSemicontinuousOn, ?_⟩
    intro q t ht s g c h major z hz
    obtain ⟨harm, regular, eq⟩ := corollary_7_2_4 ht (hu.continuous.mono
      (sphere_subset_closedBall.trans (s.trans subset_closure)))
    have first := WithBot.coe_le_coe.mp (hu.subharmonic.2 q t ht s _ regular harm
      (fun y hy => by rw [eq hy]) z hz)
    have second := WithBot.coe_le_coe.mp (hv.subharmonic.2 q t ht s (g - extension q t u)
      (c.sub regular) (h.sub harm) (fun y hy => by
        rw [Pi.sub_apply, eq hy, WithBot.coe_le_coe]
        exact le_sub_iff_add_le'.mpr (WithBot.coe_le_coe.mp (major y hy))) z hz)
    rw [Pi.sub_apply] at second
    apply WithBot.coe_le_coe.mpr
    linarith
  intro z hz
  have bound := WithBot.coe_le_coe.mp (exercise_7_4_7 o bounded
    (finiteUSC cont.upperSemicontinuousOn) sub continuousOn_const (hc 0)
    (fun y hy => by
      have below : v y ≤ -f y := hv.boundary y hy
      apply WithBot.coe_le_coe.mpr
      rw [Pi.add_apply]
      linarith [hu.boundary y hy]) z hz)
  rw [Pi.add_apply] at bound
  linarith

/-- The given boundary data admit continuous subharmonic minorants
arbitrarily close to the datum at the chosen point. -/
def Barriers (U : Set ℂ) (f : ℂ → ℝ) : Prop :=
  ∀ p ∈ frontier U, ∀ a < f p, ∃ u, Minorant U f u ∧ a < u p

/-- A closed exterior disc meets the closure only at its point of contact. -/
def ExteriorDiscs (U : Set ℂ) : Prop :=
  ∀ p ∈ frontier U, ∃ q : ℂ, q ∉ closure U ∧
    ∀ z ∈ frontier U, z ≠ p → dist p q < dist z q

/-- A logarithmic barrier works even for a domain with holes. -/
lemma logarithmicBarrier (o : IsOpen U) (bounded : IsBounded U)
    (discs : ExteriorDiscs U) (data : ContinuousOn f (frontier U)) : Barriers U f := by
  intro p hp a ha
  obtain ⟨q, away, contact⟩ := discs p hp
  obtain ⟨b, ab, bp⟩ := exists_between ha
  let gap := poleLog q - fun _ => poleLog q p
  have regular : Harmonic gap (closure U) := by
    apply HarmonicOnNhd.sub _ (hc _)
    intro z hz
    exact logH q z (show z ≠ q from fun e => away (e ▸ hz))
  have zero : gap p = 0 := sub_self _
  have positive (z) (hz : z ∈ frontier U) (ne : z ≠ p) : 0 < gap z := by
    have different : p ≠ q := by
      rintro rfl
      exact away (frontier_subset_closure hp)
    simp only [gap, Pi.sub_apply, poleLog, ← dist_eq_norm]
    exact sub_pos.mpr (Real.log_lt_log (dist_pos.mpr different) (contact z hz ne))
  let K := frontier U ∩ f ⁻¹' Iic b
  have compact : IsCompact K := bounded.isCompact_closure.of_isClosed_subset
    (isClosed_frontier.isClosed_le data continuousOn_const)
    (inter_subset_left.trans frontier_subset_closure)
  have nonzero (z) (hz : z ∈ K) : 0 < gap z :=
    positive z hz.1 (fun e => bp.not_ge (e ▸ (show f z ≤ b from hz.2)))
  have ratio : ContinuousOn (fun z => (b - f z) / gap z) K :=
    (continuousOn_const.sub (data.mono inter_subset_left)).div
      (regular.contDiffOn.continuousOn.mono (inter_subset_left.trans frontier_subset_closure))
      (fun z hz => (nonzero z hz).ne')
  obtain ⟨M, bound⟩ := compact.bddAbove_image ratio
  let C := max 0 M
  let v := (fun _ => b) - C • gap
  have harm : Harmonic v (closure U) := (hc b).sub regular.const_smul
  refine ⟨v, ⟨harm.contDiffOn.continuousOn,
    p190_l79 o (fun z hz => harm z (subset_closure hz)), ?_⟩, ?_⟩
  · intro z hz
    change b - C * gap z ≤ f z
    by_cases h : f z ≤ b
    · have member : z ∈ K := ⟨hz, h⟩
      have upper : (b - f z) / gap z ≤ C :=
        (bound (mem_image_of_mem _ member)).trans (le_max_right _ _)
      linarith [(div_le_iff₀ (nonzero z member)).mp upper]
    have weak : 0 ≤ gap z := by
      rcases eq_or_ne z p with rfl | ne
      · exact zero.ge
      exact (positive z hz ne).le
    exact (sub_le_self _ (mul_nonneg (le_max_left 0 M) weak)).trans (le_of_not_ge h)
  · change a < b - C * gap p
    rwa [zero, mul_zero, sub_zero]

end Perron
open Perron

/-- Lebl's Perron argument on a bounded open set admitting barriers for
both signs of the prescribed continuous data. -/
theorem p194_l14 {U : Set ℂ} {f : ℂ → ℝ} (o : IsOpen U) (bounded : IsBounded U)
    (data : ContinuousOn f (frontier U)) (low : Barriers U f) (high : Barriers U (-f)) :
    Dirichlet U f (envelope U f) ∧
      ∀ p ∈ U, sSup (candidates U f p) = ↑(envelope U f p) := by
  have solution := harmonic o bounded data
  have edge : EqOn (envelope U f) f (frontier U) := by
    intro p hp
    obtain ⟨nonempty, boundedValues⟩ := bounds o bounded data p (frontier_subset_closure hp)
    refine le_antisymm (csSup_le nonempty ?_) (le_of_forall_lt_imp_le_of_dense ?_)
    · rintro _ ⟨u, hu, rfl⟩
      exact hu.boundary p hp
    · intro a ha
      obtain ⟨u, hu, above⟩ := low p hp a ha
      exact above.le.trans (le_csSup boundedValues ⟨u, hu, rfl⟩)
  have regular : ContinuousOn (envelope U f) (closure U) := by
    intro p hp
    by_cases inner : p ∈ U
    · exact (solution.contDiffOn.continuousOn.continuousAt
        (o.mem_nhds inner)).continuousWithinAt
    have boundary : p ∈ frontier U := by rw [o.frontier_eq]; exact ⟨hp, inner⟩
    change Tendsto _ _ _
    rw [edge boundary, tendsto_order]
    constructor
    · intro a ha
      obtain ⟨u, hu, above⟩ := low p boundary a ha
      filter_upwards [hu.continuous p hp |>.eventually (lt_mem_nhds above),
        eventually_mem_nhdsWithin] with z hz hzU
      exact lt_of_lt_of_le hz (le_csSup (bounds o bounded data z hzU).2 ⟨u, hu, rfl⟩)
    · intro b hb
      obtain ⟨v, hv, above⟩ := high p boundary (-b) (neg_lt_neg hb)
      filter_upwards [hv.continuous p hp |>.eventually (lt_mem_nhds above),
        eventually_mem_nhdsWithin] with z hz hzU
      have upper : envelope U f z ≤ -v z := by
        apply csSup_le (bounds o bounded data z hzU).1
        rintro _ ⟨u, hu, rfl⟩
        exact Perron.compare o bounded hu hv z hzU
      have near : -b < v z := hz
      linarith
  refine ⟨⟨data, regular, solution, edge⟩, fun p hp => ?_⟩
  have same : candidates U f p = candidates U (envelope U f) p := by
    unfold candidates
    simp_rw [show ∀ v : ℂ → Value, (∀ z ∈ frontier U, v z ≤ ↑(f z)) ↔
        (∀ z ∈ frontier U, v z ≤ ↑(envelope U f z)) from fun v => by
      apply forall_congr'
      intro z
      apply forall_congr'
      intro hz
      rw [edge hz]]
  rw [same]
  exact exercise_7_4_15 o bounded regular solution hp

abbrev PerronSolutionWithBarriers := @p194_l14

theorem perronUnderExteriorDiscCondition {U : Set ℂ} {f : ℂ → ℝ} (o : IsOpen U)
    (bounded : IsBounded U) (discs : ExteriorDiscs U) (data : ContinuousOn f (frontier U)) :
    Dirichlet U f (envelope U f) ∧
      ∀ p ∈ U, sSup (candidates U f p) = ↑(envelope U f p) :=
  p194_l14 o bounded data (logarithmicBarrier o bounded discs data)
    (logarithmicBarrier o bounded discs data.neg)

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
