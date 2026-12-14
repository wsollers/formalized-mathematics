import Bridger.RealAnalysisConstructive.Chapter02.Euler

namespace Bridger.RealAnalysisConstructive.Chapter02
noncomputable section
open Set Chapter01

def overlapTwo :=
  ∀ (n : ℕ) (x : ℝ), 0 < x →
    ((panel 1 n).fst:ℝ) ≤ secant 2 x ∧ secant 2 (-x) ≤ ((panel 1 n).snd:ℝ)

theorem exercise_2_4_1_a :
    logTwoR ≈ definition_2_4_3 2 (by norm_num) ↔ overlapTwo := by
  have p : (0:ℝ) < 2 := by norm_num
  rw [realEq]
  change val logTwoR = L 2 p ↔ _
  constructor
  · intro h n x u
    have b := inside (A := logTwoR) (I := panel 1 n) ⟨n,rfl⟩
    rw [h] at b
    have t := remark_2_4_4 p u
    exact ⟨b.1.trans t.2,t.1.trans b.2⟩
  · intro h
    apply represented
    rintro _ ⟨n,rfl⟩
    have k : ∀ ε : ℝ, 0 < ε →
        ((panel 1 n).fst:ℝ) < L 2 p + ε ∧ L 2 p - ε < ((panel 1 n).snd:ℝ) := by
      intro ε e
      obtain ⟨_,⟨x,u,rfl⟩,w⟩ := (proposition_2_4_2 p).2 ε e
      change secant 2 x - secant 2 (-x) < ε at w
      obtain ⟨l,r⟩ := h n x u
      obtain ⟨a,b⟩ := remark_2_4_4 p u
      constructor <;> linarith
    constructor
    · by_contra! c
      linarith [(k _ (sub_pos.mpr c)).1]
    · by_contra! c
      linarith [(k _ (sub_pos.mpr c)).2]

theorem exercise_2_4_1_b :
    ((panel 1 2).fst:ℝ) ≤ 0.69 ∧ (0.69:ℝ) ≤ (panel 1 2).snd ∧
    secant 2 (-(1:ℝ)) ≤ 0.69 ∧ (0.69:ℝ) ≤ secant 2 1 := by
  have i : (panel 1 2).fst = 7/12 := congrArg Prod.fst exercise_1_4_2_a.2.2.1
  have j : (panel 1 2).snd = 47/60 := congrArg Prod.snd exercise_1_4_2_a.2.2.1
  rw [i,j,p111_l36 (by norm_num : (0:ℝ) < 2)]
  norm_num [secant]

theorem exercise_2_4_1_c :
    overlapTwo ∧ logTwoR ≈ definition_2_4_3 2 (by norm_num) ∧
      val logTwoR = notation_2_4_13 2 := by
  have p : (0:ℝ) < 2 := by norm_num
  have t := p059_l63.trans (logBridge p).symm
  have h : logTwoR ≈ definition_2_4_3 2 p := realEq.mpr t
  exact ⟨exercise_2_4_1_a.mp h,h,t.trans (proposition_2_4_10 p)⟩

theorem exercise_2_4_1_d (X Y : Number) :
    (X < Y ∧ ¬ X ≈ Y ∧ ¬ Y < X) ∨
    (X ≈ Y ∧ ¬ X < Y ∧ ¬ Y < X) ∨
    (Y < X ∧ ¬ X < Y ∧ ¬ X ≈ Y) := by
  simp only [realLt,realEq]
  rcases lt_trichotomy (val X) (val Y) with h|h|h
  · exact .inl ⟨h,h.ne,not_lt.mpr h.le⟩
  · exact .inr (.inl ⟨h,not_lt.mpr h.ge,not_lt.mpr h.le⟩)
  · exact .inr (.inr ⟨h,not_lt.mpr h.le,h.ne'⟩)

theorem p114_l25 (X : Number) {ε : ℝ} (p : 0 < ε) :
    ∃ Y Z : Number, Y < X ∧ X < Z ∧
      |val Y-val X| < ε ∧ |val Z-val X| < ε ∧
      ∀ W ∈ ({Y,X,Z} : Set Number), val W ∈ Icc (val X-ε/2) (val X+ε/2) := by
  refine ⟨name (val X-ε/2),name (val X+ε/2),?_,?_,?_,?_,?_⟩
  · rw [realLt,name_val]; linarith
  · rw [realLt,name_val]; linarith
  · rw [name_val,abs_lt]; constructor <;> linarith
  · rw [name_val,abs_lt]; constructor <;> linarith
  · rintro W (rfl|rfl|rfl) <;> simp only [name_val,mem_Icc] <;> constructor <;> linarith

variable {A C D X Y x : ℝ}

theorem exercise_2_4_2_a (p : 0 < A) (a : A ≠ 1) (c : 0 < C)
    (l : C ≤ X) (o : X ≤ Y) (r : Y ≤ D) :
    (1 < A → Real.logb A Y - Real.logb A X ∈
      Icc ((Y-X)/(D*(A-1))) ((Y-X)/(C*(1-A⁻¹)))) ∧
    (A < 1 → Real.logb A Y - Real.logb A X ∈
      Icc ((Y-X)/(C*(A-1))) ((Y-X)/(D*(1-A⁻¹)))) := by
  obtain ⟨u,v⟩ := exercise_2_3_7 p a c (l.trans (o.trans r))
  simp only [div_eq_inv_mul,mem_Icc]
  exact ⟨fun t => ⟨(u t).lo l o r,(u t).hi l o r⟩,
    fun t => ⟨(v t).1 l o r,(v t).2 l o r⟩⟩

theorem p114_l52 (h : 0 ≤ x) : notation_2_4_13 (1+x) ≤ x := by
  rcases h.eq_or_lt with e|t
  · rw [← e,add_zero,notation_2_4_13,Real.logb_one]
  · have p := zero_lt_one.trans e_gt_one
    have q : 0 < 1+x := by positivity
    exact (Real.logb_le_logb_of_le e_gt_one q (corollary_2_4_12 t).2.2).trans_eq
      (Real.logb_rpow p e_gt_one.ne')

theorem p114_l53 (p : 0 < X) (o : X ≤ Y) :
    Y/X = 1+(Y-X)/X ∧ notation_2_4_13 Y - notation_2_4_13 X = notation_2_4_13 (Y/X) ∧
      notation_2_4_13 (Y/X) ≤ (Y-X)/X := by
  have e : Y/X = 1+(Y-X)/X := by field_simp <;> ring
  exact ⟨e,(exercise_2_3_8_c (zero_lt_one.trans e_gt_one) e_gt_one.ne' (p.trans_le o) p).symm,
    by rw [e]; exact p114_l52 (div_nonneg (sub_nonneg.mpr o) p.le)⟩

theorem p114_l59 (p : 0 < X) (o : X < Y) :
    (Y-X)/Y ≤ notation_2_4_13 Y - notation_2_4_13 X := by
  have q := p.trans o
  have u := div_pos p q
  have t : 0 < notation_2_4_13 Y - notation_2_4_13 X :=
    sub_pos.mpr (Real.logb_lt_logb e_gt_one p o)
  have k := (corollary_2_4_12 t).1
  have e : -(notation_2_4_13 Y - notation_2_4_13 X) = notation_2_4_13 (X/Y) := by
    rw [neg_sub]
    exact (exercise_2_3_8_c (zero_lt_one.trans e_gt_one) e_gt_one.ne' p q).symm
  unfold secant at k
  rw [div_le_iff_of_neg (neg_neg_of_pos t),one_mul] at k
  rw [e,p113_l39 u] at k
  rw [sub_div,div_self q.ne']
  linarith [e]

theorem exercise_2_4_2_b (c : 0 < C) (l : C ≤ X) (o : X ≤ Y) (r : Y ≤ D) :
    notation_2_4_13 Y - notation_2_4_13 X ∈ Icc ((Y-X)/D) ((Y-X)/C) := by
  have p := c.trans_le l
  obtain ⟨_,e,t⟩ := p114_l53 p o
  refine ⟨?_,e.le.trans (t.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr o) c l))⟩
  rcases o.eq_or_lt with h|h
  · simp [h]
  · exact (div_le_div_of_nonneg_left (sub_nonneg.mpr o) (p.trans h) r).trans (p114_l59 p h)

theorem p115_l03 (p : 0 < A) (a : A ≠ 1) (u : 0 < X) :
    Real.logb A X = (notation_2_4_13 A)⁻¹ * notation_2_4_13 X := by
  rw [exercise_2_3_8_d (zero_lt_one.trans e_gt_one) e_gt_one.ne' p a u,div_eq_inv_mul]

theorem exercise_2_4_2_c (p : 0 < A) (a : A ≠ 1) (c : 0 < C)
    (l : C ≤ X) (o : X ≤ Y) (r : Y ≤ D) :
    let k := (notation_2_4_13 A)⁻¹
    (1 < A → Real.logb A Y - Real.logb A X ∈ Icc (k*((Y-X)/D)) (k*((Y-X)/C))) ∧
    (A < 1 → Real.logb A Y - Real.logb A X ∈ Icc (k*((Y-X)/C)) (k*((Y-X)/D))) := by
  have u := c.trans_le l
  obtain ⟨i,j⟩ := exercise_2_4_2_b c l o r
  dsimp only
  rw [p115_l03 p a (u.trans_le o),p115_l03 p a u,← mul_sub]
  constructor
  · intro h
    have s := (inv_pos.mpr (Real.logb_pos e_gt_one h)).le
    exact ⟨mul_le_mul_of_nonneg_left i s,mul_le_mul_of_nonneg_left j s⟩
  · intro h
    have s := (inv_lt_zero'.mpr (Real.logb_neg e_gt_one p h)).le
    exact ⟨mul_le_mul_of_nonpos_left j s,mul_le_mul_of_nonpos_left i s⟩

abbrev LogTwoCriterion := @exercise_2_4_1_a
abbrev LogTwoEvidence := @exercise_2_4_1_b
abbrev IdentifyLogTwo := @exercise_2_4_1_c
abbrev ExternalTrichotomy := @exercise_2_4_1_d
abbrev FiniteAmbiguity := @p114_l25
abbrev CoarseLogBounds := @exercise_2_4_2_a
abbrev SharpLogBounds := @exercise_2_4_2_b
abbrev LogBelowLine := @p114_l52
abbrev PositiveRatioStep := @p114_l53
abbrev NegativeRatioStep := @p114_l59
abbrev ScaleByBaseLog := @p115_l03
abbrev GeneralLogBounds := @exercise_2_4_2_c

end
end Bridger.RealAnalysisConstructive.Chapter02
