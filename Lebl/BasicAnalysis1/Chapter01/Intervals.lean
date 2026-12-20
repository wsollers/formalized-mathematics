import Lebl.BasicAnalysis1.Chapter01.Completeness
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.UnitInterval

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter01
open Set Cardinal

def p041_l08 (I : Set ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧ (I = Icc a b ∨ I = Ioo a b ∨ I = Ioc a b ∨ I = Ico a b)
abbrev BoundedInterval := p041_l08

def p041_l17 (I : Set ℝ) : Prop :=
  (∃ a, I = Ici a ∨ I = Ioi a) ∨ (∃ b, I = Iic b ∨ I = Iio b) ∨ I = Set.univ
abbrev UnboundedInterval := p041_l17

def p041_l24 (I : Set ℝ) := BoundedInterval I ∨ UnboundedInterval I
abbrev BookInterval := p041_l24

theorem p041_l14 (I : Set ℝ) :
    (BoundedInterval I → p024_l10 I) ∧ (UnboundedInterval I → ¬ p024_l10 I) := by
  constructor
  · rintro ⟨a, b, _, h⟩
    have hs : I ⊆ Icc a b := by
      rcases h with rfl | rfl | rfl | rfl
      · exact Subset.rfl
      · exact Ioo_subset_Icc_self
      · exact Ioc_subset_Icc_self
      · exact Ico_subset_Icc_self
    exact ⟨⟨b, fun _ hx => (hs hx).2⟩, ⟨a, fun _ hx => (hs hx).1⟩⟩
  · rintro h ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
    rcases h with ⟨c, rfl | rfl⟩ | ⟨c, rfl | rfl⟩ | rfl
    · exact (lt_add_one (max b c)).not_ge ((hb (show max b c + 1 ∈ Ici c from
        (le_max_right b c).trans (lt_add_one _).le)).trans (le_max_left _ _))
    · exact (lt_add_one (max b c)).not_ge ((hb (show max b c + 1 ∈ Ioi c from
        (le_max_right b c).trans_lt (lt_add_one _))).trans (le_max_left _ _))
    · have := ha (show min a c - 1 ∈ Iic c by change min a c - 1 ≤ c; linarith [min_le_right a c])
      linarith [min_le_left a c]
    · have := ha (show min a c - 1 ∈ Iio c by change min a c - 1 < c; linarith [min_le_right a c])
      linarith [min_le_left a c]
    · exact (lt_add_one b).not_ge (hb (mem_univ _))
abbrev BoundedVersusUnboundedIntervals := p041_l14

theorem p041_l21 (a b : ℝ) :
    IsClosed (Icc a b) ∧ IsOpen (Ioo a b) ∧ IsClosed (Ici a) ∧ IsClosed (Iic b) ∧
    IsOpen (Ioi a) ∧ IsOpen (Iio b) ∧ IsOpen (univ : Set ℝ) ∧ IsClosed (univ : Set ℝ) :=
  ⟨isClosed_Icc, isOpen_Ioo, isClosed_Ici, isClosed_Iic, isOpen_Ioi, isOpen_Iio,
    isOpen_univ, isClosed_univ⟩
abbrev OpenAndClosedIntervals := p041_l21

private def upHull {T : Type*} [LE T] (I : Set T) := {x | ∃ y ∈ I, y ≤ x}

private theorem upHull_cases {T : Type*} [ConditionallyCompleteLinearOrder T]
    {I : Set T} (hn : I.Nonempty) :
    upHull I = Set.univ ∨ ∃ a ∈ lowerBounds I, upHull I = Ici a ∨ upHull I = Ioi a := by
  by_cases h : BddBelow I
  · refine .inr ⟨sInf I, (isGLB_csInf hn h).1, ?_⟩
    by_cases hi : sInf I ∈ I
    · left
      exact Subset.antisymm (by rintro _ ⟨y, hy, hxy⟩; exact (csInf_le h hy).trans hxy)
        (fun _ hx => ⟨_, hi, hx⟩)
    · right
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact (lt_of_le_of_ne (csInf_le h hy) (by rintro e; exact hi (e.symm ▸ hy))).trans_le hyx
      · intro hx
        obtain ⟨y, hy, hxy⟩ := exists_lt_of_csInf_lt hn hx
        exact ⟨y, hy, hxy.le⟩
  · left
    apply eq_univ_of_forall
    intro x
    by_contra hx
    exact h ⟨x, fun y hy => le_of_not_ge fun hxy => hx ⟨y, hy, hxy⟩⟩

theorem proposition_1_4_1 (I : Set ℝ) :
    BookInterval I ↔ I.Nontrivial ∧ ∀ a ∈ I, ∀ c ∈ I, ∀ b : ℝ, a < b → b < c → b ∈ I := by
  constructor
  · intro h
    have hp : I.Infinite ∧ I.OrdConnected := by
      rcases h with ⟨a,b,hab,rfl | rfl | rfl | rfl⟩ | ⟨a,rfl | rfl⟩ | ⟨b,rfl | rfl⟩ | rfl
      · exact ⟨Icc_infinite hab, ordConnected_Icc⟩
      · exact ⟨Ioo_infinite hab, ordConnected_Ioo⟩
      · exact ⟨Ioc_infinite hab, ordConnected_Ioc⟩
      · exact ⟨Ico_infinite hab, ordConnected_Ico⟩
      · exact ⟨Ici_infinite _, ordConnected_Ici⟩
      · exact ⟨Ioi_infinite _, ordConnected_Ioi⟩
      · exact ⟨Iic_infinite _, ordConnected_Iic⟩
      · exact ⟨Iio_infinite _, ordConnected_Iio⟩
      · exact ⟨infinite_univ, ordConnected_univ⟩
    exact ⟨hp.1.nontrivial, fun _ ha _ hc _ h₁ h₂ => hp.2.out ha hc ⟨h₁.le, h₂.le⟩⟩
  · rintro ⟨hn, hi⟩
    have hc : I.OrdConnected := ordConnected_of_Ioo (fun a ha c hc _ b hb => hi a ha c hc b hb.1 hb.2)
    let L := upHull I
    let R : Set ℝ := upHull (T := ℝᵒᵈ) I
    have he : I = L ∩ R := by
      ext t
      exact ⟨fun ht => ⟨⟨t, ht, le_rfl⟩, ⟨t, ht, le_rfl⟩⟩,
        fun ⟨⟨_, ha, h₁⟩, ⟨_, hb, h₂⟩⟩ => hc.out ha hb ⟨h₁, h₂⟩⟩
    have hr : R = Set.univ ∨ ∃ b ∈ upperBounds I, R = Iic b ∨ R = Iio b :=
      upHull_cases (T := ℝᵒᵈ) (I := I) hn.nonempty
    have hl : L = Set.univ ∨ ∃ a ∈ lowerBounds I, L = Ici a ∨ L = Ioi a := upHull_cases hn.nonempty
    rcases hl with l | ⟨a, ha, l⟩ <;> rcases hr with r | ⟨b, hb, r⟩
    · exact .inr (.inr (.inr (by rw [he, l, r, inter_univ])))
    · exact .inr (.inr (.inl ⟨b, by rw [he, l, univ_inter]; exact r⟩))
    · exact .inr (.inl ⟨a, by rw [he, r, inter_univ]; exact l⟩)
    · obtain ⟨x, hx, y, hy, hxy⟩ := hn.exists_lt
      refine .inl ⟨a, b, (ha hx).trans_lt (hxy.trans_le (hb hy)), ?_⟩
      rcases l with l | l <;> rcases r with r | r <;> rw [he, l, r] <;>
        simp [Ici_inter_Iic, Ici_inter_Iio, Ioi_inter_Iic, Ioi_inter_Iio]
abbrev IntervalClassification := proposition_1_4_1

theorem p041_l29 {a b : ℝ} (h : a < b) : (Ioo a b).Nonempty ∧ (a+b)/2 ∈ Ioo a b :=
  ⟨nonempty_Ioo.mpr h, (p029_l29 h).1⟩
abbrev MidpointInOpenInterval := @p041_l29

theorem p041_l32 {I : Set ℝ} (hi : BookInterval I) : #I = #ℝ := by
  rw [mk_real]
  rcases hi with ⟨a,b,h,rfl | rfl | rfl | rfl⟩ | ⟨a,rfl | rfl⟩ | ⟨b,rfl | rfl⟩ | rfl
  exacts [mk_Icc_real h, mk_Ioo_real h, mk_Ioc_real h, mk_Ico_real h, mk_Ici_real _,
    mk_Ioi_real _, mk_Iic_real _, mk_Iio_real _, mk_univ_real]
abbrev AllIntervalsHaveContinuumSize := @p041_l32

theorem p041_l33 : BijOn (fun x : ℝ => 2*x) (Icc 0 1) (Icc 0 2) := by
  refine ⟨fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun x _ y _ h => by dsimp at h; linarith, ?_⟩
  intro y hy
  exact ⟨y/2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩
abbrev IntervalDoubling := p041_l33

abbrev p041_l34 := Real.tanOrderIso
abbrev TangentBijection := p041_l34

theorem p041_l36 : Nonempty (Icc (0 : ℝ) 1 ≃ Ioo (0 : ℝ) 1) :=
  Cardinal.eq.mp ((mk_Icc_real zero_lt_one).trans (mk_Ioo_real zero_lt_one).symm)
abbrev OpenAndClosedUnitSameSize := p041_l36

theorem p041_l37 :
    MeasureTheory.volume.real (Icc (0 : ℝ) 1) < MeasureTheory.volume.real (Icc (0 : ℝ) 2) := by
  norm_num [Real.volume_real_Icc]
abbrev LengthDistinguishesIntervals := p041_l37

theorem exercise_1_4_1 {a b : ℝ} (h : a < b) :
    BijOn (fun x => (x-a)/(b-a)) (Ioc a b) (Ioc 0 1) := by
  have hp := sub_pos.mpr h
  refine ⟨fun x hx => ⟨div_pos (sub_pos.mpr hx.1) hp,
    (div_le_iff₀ hp).mpr (by linarith [hx.2])⟩, ?_, ?_⟩
  · intro x _ y _ he
    have : x - a = y - a := (div_left_inj' hp.ne').mp he
    linarith
  · intro y hy
    exact ⟨a + y*(b-a), ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩,
      by dsimp; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hp.ne']⟩
abbrev NormalizeHalfOpenInterval := @exercise_1_4_1

def openToAngle : Ioo (0 : ℝ) 1 ≃ Ioo (-(Real.pi / 2)) (Real.pi / 2) where
  toFun x := ⟨Real.pi * x - Real.pi / 2,
    by constructor <;> nlinarith [Real.pi_pos, x.property.1, x.property.2]⟩
  invFun y := ⟨(y + Real.pi / 2) / Real.pi, by
    exact ⟨div_pos (by linarith [y.property.1]) Real.pi_pos,
      (div_lt_iff₀ Real.pi_pos).mpr (by linarith [y.property.2])⟩⟩
  left_inv x := by ext; dsimp; field_simp [Real.pi_ne_zero]; ring
  right_inv y := by ext; dsimp; field_simp [Real.pi_ne_zero]; ring

def exercise_1_4_2 (f : Icc (0 : ℝ) 1 ≃ Ioo (0 : ℝ) 1) : Icc (-1 : ℝ) 1 ≃ ℝ :=
  ((iccHomeoI (-1 : ℝ) 1 (by norm_num)).toEquiv.trans f).trans
    (openToAngle.trans Real.tanOrderIso.toEquiv)
abbrev SymmetricIntervalToReal := exercise_1_4_2

theorem exercise_1_4_3 (I : Set ℝ) :
    (BoundedInterval I ∨ UnboundedInterval I) ↔
    I.Nontrivial ∧ ∀ a ∈ I, ∀ c ∈ I, ∀ b : ℝ, a < b → b < c → b ∈ I :=
  proposition_1_4_1 I
abbrev NineShapesIffBetween := exercise_1_4_3

theorem exercise_1_4_6_a {a b : ℝ} (h : a < b) :
    ∃ u v : ℕ → ℝ, (∀ n, u n < v n) ∧ Icc a b = ⋂ n, Ioo (u n) (v n) := by
  refine ⟨fun n => a - 1 / (n + 1 : ℝ), fun n => b + 1 / (n + 1 : ℝ), fun n => ?_, ?_⟩
  · have hp : 0 < 1 / (n + 1 : ℝ) := by positivity
    linarith
  ext x
  simp only [mem_Icc, mem_iInter, mem_Ioo]
  constructor
  · rintro ⟨hl, hu⟩ n
    have hp : 0 < 1 / (n + 1 : ℝ) := by positivity
    constructor <;> linarith
  · intro hx
    constructor
    · by_contra! h'
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h')
      linarith [(hx n).1]
    · by_contra! h'
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h')
      linarith [(hx n).2]
abbrev ClosedIntervalAsOpenIntersection := @exercise_1_4_6_a

theorem exercise_1_4_6_b {a b : ℝ} (h : a < b) :
    ∃ u v : ℕ → ℝ, (∀ n, u n < v n) ∧ Ioo a b = ⋃ n, Icc (u n) (v n) := by
  let d (n : ℕ) := min ((b-a)/3) (1 / (n + 1 : ℝ))
  have hd (n : ℕ) : 0 < d n := lt_min (by linarith) (by positivity)
  refine ⟨fun n => a + d n, fun n => b - d n, fun n => ?_, ?_⟩
  · have : d n ≤ (b-a)/3 := min_le_left _ _
    linarith
  ext x
  simp only [mem_Ioo, mem_iUnion, mem_Icc]
  constructor
  · rintro ⟨hl, hu⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hl) (sub_pos.mpr hu))
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hn
    have : d n ≤ 1 / (n + 1 : ℝ) := min_le_right _ _
    exact ⟨n, by linarith, by linarith⟩
  · rintro ⟨n, hl, hu⟩
    constructor <;> linarith [hd n]
abbrev OpenIntervalAsClosedUnion := @exercise_1_4_6_b

theorem exercise_1_4_6_c {ι : Type*} [Nonempty ι] (a b : ι → ℝ) :
    let I := ⋂ i, Icc (a i) (b i)
    I = ∅ ∨ (∃ x, I = {x}) ∨ ∃ x y, x < y ∧ I = Icc x y := by
  intro I
  rcases I.eq_empty_or_nonempty with h | ⟨t, ht⟩
  · exact .inl h
  have hu : BddAbove (range a) := ⟨t, by rintro _ ⟨i, rfl⟩; exact (mem_iInter.mp ht i).1⟩
  have hl : BddBelow (range b) := ⟨t, by rintro _ ⟨i, rfl⟩; exact (mem_iInter.mp ht i).2⟩
  have he : I = Icc (iSup a) (iInf b) := by
    ext x
    simp only [I, mem_iInter, mem_Icc, ciSup_le_iff hu, le_ciInf_iff hl, forall_and]
  have hle : iSup a ≤ iInf b := by rw [he] at ht; exact ht.1.trans ht.2
  rcases hle.eq_or_lt with h | h
  · exact .inr (.inl ⟨_, by rw [he, h, Icc_self]⟩)
  · exact .inr (.inr ⟨_, _, h, he⟩)
abbrev ClosedIntersectionTrichotomy := @exercise_1_4_6_c

theorem exercise_1_4_7 (S : Set (Set ℝ)) (ho : ∀ I ∈ S, ∃ a b, a < b ∧ I = Ioo a b)
    (hd : S.PairwiseDisjoint id) : S.Countable := by
  apply hd.countable_of_isOpen
  · intro I hi
    obtain ⟨a, b, _, rfl⟩ := ho I hi
    exact isOpen_Ioo
  · intro I hi
    obtain ⟨a, b, h, rfl⟩ := ho I hi
    exact nonempty_Ioo.mpr h
abbrev CountableDisjointOpenIntervals := exercise_1_4_7

end Lebl.BasicAnalysis1.Chapter01
