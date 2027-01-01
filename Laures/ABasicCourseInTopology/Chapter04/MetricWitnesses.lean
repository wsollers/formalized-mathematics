import Laures.ABasicCourseInTopology.Chapter04.MetricCompactness

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Filter Metric Topology
open scoped Classical
variable {X J : Type*} [MetricSpace X]

private def clearance (U : Set X) (x : X) :=
  if Uᶜ.Nonempty then min 1 (infDist x Uᶜ) else 1

def p066_l26 (U : J → Set X) (x : X) := sSup (range (fun j => clearance (U j) x))
abbrev CoverClearance := @p066_l26

private theorem belowClearance (U : J → Set X) (x : X) (j : J) :
    clearance (U j) x ≤ p066_l26 U x := by
  apply le_csSup _ (mem_range_self j)
  refine ⟨1, ?_⟩
  rintro _ ⟨i,rfl⟩
  change clearance (U i) x ≤ 1
  unfold clearance
  split <;> simp

theorem p067_l04 {U : J → Set X} (h : definition_4_1_1_cover U) :
    (∀ x, 0 < p066_l26 U x) ∧ LipschitzWith 1 (p066_l26 U) := by
  constructor
  · intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h.2 (mem_univ x))
    apply lt_of_lt_of_le _ (belowClearance U x i)
    unfold clearance
    split
    · next he => exact lt_min zero_lt_one (((h.1 i).isClosed_compl.notMem_iff_infDist_pos he).mp
        (not_not.mpr hi))
    · exact zero_lt_one
  · apply LipschitzWith.of_le_add
    intro x y
    obtain ⟨i,_⟩ := mem_iUnion.mp (h.2 (mem_univ x))
    haveI : Nonempty J := ⟨i⟩
    apply csSup_le (range_nonempty _)
    rintro _ ⟨j,rfl⟩
    change clearance (U j) x ≤ p066_l26 U y + dist x y
    have hb := belowClearance U y j
    unfold clearance at hb ⊢
    split
    · next hs =>
        rw [if_pos hs] at hb
        rcases le_total 1 (infDist y (U j)ᶜ) with hl | hl
        · rw [min_eq_left hl] at hb
          exact (min_le_left _ _).trans (by linarith [dist_nonneg (x := x) (y := y)])
        · rw [min_eq_right hl] at hb
          exact (min_le_right _ _).trans (infDist_le_infDist_add_dist.trans
            (add_le_add hb le_rfl))
    · next hs =>
        rw [if_neg hs] at hb
        exact hb.trans (le_add_of_nonneg_right dist_nonneg)
abbrev PositiveContractingClearance := @p067_l04

theorem p067_l10 {U : J → Set X} (h : definition_4_1_1_cover U) (hp : Pseudocompact X) :
    ∃ δ > 0, ∀ x, δ ≤ p066_l26 U x := by
  obtain ⟨hpos,hl⟩ := p067_l04 h
  obtain ⟨b,hb⟩ := (hp (fun x => 1 / p066_l26 U x)
    (continuous_const.div hl.continuous fun x => (hpos x).ne')).bddAbove
  refine ⟨1 / (|b|+1),by positivity, fun x => ?_⟩
  have hu : 1 / p066_l26 U x ≤ b := hb ⟨x,rfl⟩
  rw [div_le_iff₀ (by positivity : 0 < |b|+1), mul_comm]
  exact (div_le_iff₀ (hpos x)).mp (hu.trans ((le_abs_self b).trans (by linarith)))
abbrev PositiveUniformClearance := @p067_l10

-- The radius is `δ/2` because of Errata Laures-007.
theorem p067_l13_corrected {U : J → Set X} (h : definition_4_1_1_cover U) {δ : ℝ}
    (hd : 0 < δ) (hb : ∀ x, δ ≤ p066_l26 U x) : definition_4_1_8 U (δ/2) := by
  refine ⟨h, by positivity, fun x => ?_⟩
  obtain ⟨i,_⟩ := mem_iUnion.mp (h.2 (mem_univ x))
  letI : Nonempty J := ⟨i⟩
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_lt_csSup
    (range_nonempty (fun i => clearance (U i) x)) ((half_lt_self hd).trans_le (hb x))
  refine ⟨j,fun y hy => ?_⟩
  by_contra hn
  change δ / 2 < clearance (U j) x at hj
  rw [clearance, if_pos (show (U j)ᶜ.Nonempty from ⟨y,hn⟩)] at hj
  exact ((lt_min_iff.mp hj).2.trans_le (infDist_le_dist_of_mem
    (show y ∈ (U j)ᶜ from hn))).not_ge (mem_ball'.mp hy).le
abbrev ClearanceGivesLebesgueNumber := @p067_l13_corrected

open scoped unitInterval
private abbrev Center := {x : I // (x : ℝ) ≠ 1/2}

-- Omit just the central ball. The supremum there is not attained.
theorem p067_l13_counterexample :
    ∃ U : Center → Set I, definition_4_1_1_cover U ∧
      (∀ x, 1/2 ≤ p066_l26 U x) ∧ ¬ definition_4_1_8 U (1/2) := by
  let U (i : Center) := ball i.val (1/2)
  have approx (x : I) {r : ℝ} (hr : 0 < r) : ∃ i : Center, dist x i.val < r := by
    by_cases hx : x.val = 1/2
    · obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hr (by norm_num : (0 : ℝ) < 1/2))
      obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd'
      refine ⟨⟨⟨1/2+d,by constructor <;> linarith⟩,by dsimp; linarith⟩,?_⟩
      rw [Subtype.dist_eq,Real.dist_eq,hx,abs_lt]
      dsimp
      constructor <;> linarith
    exact ⟨⟨x,hx⟩,by simpa using hr⟩
  refine ⟨U,⟨fun _ => isOpen_ball,fun x _ => ?_⟩,fun x => ?_,?_⟩
  · obtain ⟨i,hi⟩ := approx x (by norm_num : (0 : ℝ) < 1/2)
    exact mem_iUnion.mpr ⟨i,hi⟩
  · by_contra! h
    obtain ⟨i,hi⟩ := approx x (sub_pos.mpr h)
    have hb := belowClearance U x i
    unfold clearance at hb
    split at hb
    · next hs =>
        have hl : 1/2 - dist x i.val ≤ infDist x (U i)ᶜ := by
          apply (le_infDist hs).mpr
          intro y hy
          have he : 1/2 ≤ dist y i.val := le_of_not_gt hy
          linarith [dist_triangle y x i.val, dist_comm y x]
        have hd : 0 ≤ dist x i.val := dist_nonneg
        linarith [le_trans (le_min (by linarith) hl) hb]
    · linarith
  · intro h
    obtain ⟨i,hi⟩ := h.2.2 ⟨1/2,by norm_num⟩
    have miss (y : ℝ) (h₁ : 0 < y) (h₂ : y < 1) : |y - i.val.val| < 1/2 := by
      have hy := hi (show (⟨y,h₁.le,h₂.le⟩ : I) ∈ ball (⟨1/2,by norm_num⟩ : I) (1/2) by
        rw [mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt]
        dsimp
        constructor <;> linarith)
      simpa only [U,mem_ball,Subtype.dist_eq,Real.dist_eq] using hy
    rcases lt_or_gt_of_ne i.property with h | h
    · linarith [(abs_lt.mp (miss (i.val.val + 1/2)
        (by linarith [i.val.property.1]) (by linarith))).2]
    · linarith [(abs_lt.mp (miss (i.val.val - 1/2)
        (by linarith) (by linarith [i.val.property.2]))).1]
abbrev UnattainedClearance := p067_l13_counterexample

theorem p067_l15 (h : ¬ TotallyBounded (univ : Set X)) :
    ∃ ε > (0 : ℝ), ∃ a : ℕ → X, ∀ m n, m ≠ n → ε ≤ dist (a m) (a n) := by
  rw [Metric.totallyBounded_iff] at h
  obtain ⟨ε, hε⟩ := not_forall.mp h
  obtain ⟨he,h⟩ := _root_.not_imp.mp hε
  have aux : ∀ s : Set X, s.Finite → ∃ x : X, ∀ y ∈ s, ε ≤ dist x y := by
    intro s hs
    have hmiss : ¬ univ ⊆ ⋃ y ∈ s, ball y ε := fun hcov => h ⟨s, hs, hcov⟩
    obtain ⟨x, _, hx⟩ := Set.not_subset.mp hmiss
    exact ⟨x,fun y hy => le_of_not_gt fun hd => hx (mem_iUnion₂.mpr ⟨y,hy,hd⟩)⟩
  obtain ⟨a,ha⟩ := seq_of_forall_finite_exists aux
  refine ⟨ε,he,a,fun m n hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · rw [dist_comm]
    exact ha n _ ⟨m,hmn,rfl⟩
  · exact ha m _ ⟨n,hnm,rfl⟩
abbrev SeparatedSequence := @p067_l15

private def tent (a : ℕ → X) (ε : ℝ) (n : ℕ) (x : X) :=
  (3*n : ℝ) / ε * max (ε/3 - dist x (a n)) 0

def p067_l17 (a : ℕ → X) (ε : ℝ) (x : X) :=
  if h : ∃ n, dist x (a n) < ε/3 then tent a ε h.choose x else 0
abbrev SeparatedTents := @p067_l17

theorem p067_l25 {a : ℕ → X} {ε : ℝ} (he : 0 < ε)
    (h : ∀ m n, m ≠ n → ε ≤ dist (a m) (a n)) :
    Continuous (p067_l17 a ε) ∧ (∀ n, p067_l17 a ε (a n) = n) ∧
      ¬ BddAbove (range (p067_l17 a ε)) := by
  have localEq (x : X) (n : ℕ) (hx : dist x (a n) < ε/2) :
      p067_l17 a ε x = tent a ε n x := by
    unfold p067_l17
    split
    · next hp =>
        have heq : hp.choose = n := by
          by_contra hn
          have ht := dist_triangle (a hp.choose) x (a n)
          rw [dist_comm (a hp.choose) x] at ht
          linarith [h _ _ hn,hp.choose_spec]
        rw [heq]
    · next hp =>
        have hd : ε/3 ≤ dist x (a n) := le_of_not_gt fun hn => hp ⟨n,hn⟩
        simp [tent,max_eq_right (sub_nonpos.mpr hd)]
  have values (n : ℕ) : p067_l17 a ε (a n) = n := by
    rw [localEq _ n (by rw [dist_self]; positivity),tent,dist_self,sub_zero,
      max_eq_left (by positivity : 0 ≤ ε/3)]
    field_simp
  refine ⟨continuous_iff_continuousAt.mpr ?_, values, ?_⟩
  · intro x
    by_cases hx : ∃ n, dist x (a n) < ε/2
    · obtain ⟨n,hn⟩ := hx
      have hc : Continuous (tent a ε n) := by unfold tent; fun_prop
      apply hc.continuousAt.congr
      filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hn)] with y hy
      exact (localEq y n hy).symm
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [ball_mem_nhds x (by positivity : 0 < ε/6)] with y hy
      apply Eq.symm
      apply dif_neg
      rintro ⟨n,hn⟩
      exact hx ⟨n,by linarith [mem_ball'.mp hy,dist_triangle x y (a n)]⟩
  · rintro ⟨b,hb⟩
    obtain ⟨n,hn⟩ := exists_nat_gt b
    exact hn.not_ge (hb ⟨a n,values n⟩)
abbrev ContinuousUnboundedTents := @p067_l25

end Laures.ABasicCourseInTopology.Chapter04
