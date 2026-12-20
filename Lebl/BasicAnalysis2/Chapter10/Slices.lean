import Lebl.BasicAnalysis2.Chapter10.Exceptional
import Lebl.BasicAnalysis1.Chapter05.Steps

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open MeasureTheory Set Filter Lebl.BasicAnalysis1.Chapter05
open Lebl.BasicAnalysis1.Chapter03 (rationals popcorn popcorn_rat)
open scoped Classical Topology Matrix

local notation "Lo" => Lebl.BasicAnalysis1.Chapter05.lower
local notation "Hi" => Lebl.BasicAnalysis1.Chapter05.upper

def p103_l31 (x y : ℝ) : ℝ := if x = 1/2 ∧ y ∈ rationals then 1 else 0
abbrev BadMiddle := p103_l31 -- 103:30-37 Put the rational indicator on the middle vertical segment.

theorem example_10_2_1 :
    let F : X (Fin 2) → ℝ := fun x => BadMiddle (x 0) (x 1)
    (Riemann (cube (Fin 2)) F ∧ RInt (cube (Fin 2)) F = 0) ∧
    (∀ y, Has (fun x => BadMiddle x y) 0 1 0) ∧
    Has (fun y => area (fun x => BadMiddle x y) 0 1) 0 1 0 ∧
    ¬RI (BadMiddle (1/2)) 0 1 ∧ ∀ x : ℝ, x ≠ 1/2 → Has (BadMiddle x) 0 1 0 := by
  intro F
  have z : Has (fun _ => 0) 0 1 0 := by simpa using example_5_1_11 zero_le_one 0
  have row (y : ℝ) : Has (fun x => BadMiddle x y) 0 1 0 := by
    have h := proposition_5_2_10 (g := fun x => BadMiddle x y) z.1 (finite_singleton (1/2:ℝ))
      (fun x hx => by symm; unfold BadMiddle p103_l31; exact if_neg fun u => hx.2 u.1)
    rwa [z.2] at h
  refine ⟨exercise_10_4_3 isCompact_Icc ?_ (isClosed_eq (continuous_apply 0) continuous_const)
    (Measure.pi_hyperplane (fun _ : Fin 2 => volume) 0 (1/2)) ?_,row,?_,?_,?_⟩
  · exact ⟨1,zero_le_one,fun x _ => by unfold F BadMiddle p103_l31; split <;> norm_num⟩
  · exact fun x hx => if_neg fun u => hx.2 u.1
  · simp_rw [(row _).2]; exact z
  · have e : BadMiddle (1/2) = dirichlet := by
      funext y; by_cases h : y ∈ rationals <;> simp [BadMiddle,p103_l31,dirichlet,Irrational,rationals] at h ⊢ <;> grind
    rw [e]; exact example_5_1_4.2.2.2
  intro x hx
  unfold BadMiddle p103_l31; simpa only [hx,false_and,if_false] using z
abbrev OneBadSection := example_10_2_1 -- 103:30-104:22 The surface and row-first integral vanish; only the middle column lacks a proper integral.

theorem p103_l62 {ε : ℝ} (p : 0 < ε) (q : ε < 1/2) :
    let P : Grid (Fin 2) := {(0,1/2-ε),(0,1/2+ε)}
    let F : X (Fin 2) → ℝ := fun x => BadMiddle (x 0) (x 1)
    L (cube (Fin 2)) F P = 0 ∧ U (cube (Fin 2)) F P = 2*ε := by
  intro P F
  let S := cube (Fin 2)
  let D := Icc (![1/2-ε,0] : X (Fin 2)) ![1/2+ε,1]
  have b (x : X (Fin 2)) : 0 ≤ F x ∧ F x ≤ 1 := by
    unfold F BadMiddle p103_l31; split <;> simp
  have bd := boundedRange (s := S) (fun x _ => b x)
  have r : RInt S F = 0 := example_10_2_1.1.2
  have l := (proposition_10_1_2 (s := S) isCompact_Icc (fun x _ => b x) P).1
  rw [zero_mul] at l
  refine ⟨((bracket isCompact_Icc bd P).1.trans_eq r).antisymm l,?_⟩
  let a : ↥P := ⟨(0,1/2-ε),by simp [P]⟩
  let d : ↥P := ⟨(0,1/2+ε),by simp [P]⟩
  have sub : D ⊆ S := by
    apply Icc_subset_Icc
    · intro i; fin_cases i <;> simp <;> linarith
    intro i; fin_cases i <;> simp <;> linarith
  have eq : S.indicator (step S P F sSup) =ᵐ[volume] Chi D := by
    filter_upwards [walls P] with x w
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have n := inCell P hx
      change sSup (F '' cell S P x) = _
      by_cases m : x ∈ D
      · rw [Chi,p123_l08,indicator_of_mem m]
        have u : 1/2-ε < x 0 := lt_of_le_of_ne (m.1 0) (w a).symm
        have v : x 0 ≤ 1/2+ε := m.2 0
        let z : X (Fin 2) := ![1/2,0]
        have hz : z ∈ cell S P x := by
          refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
          · fin_cases i <;> norm_num [z]
          · fin_cases i <;> norm_num [z]
          rintro ⟨t,ht⟩
          simp only [P,Finset.mem_insert,Finset.mem_singleton] at ht
          rcases ht with rfl|rfl <;> simp only [half,code,left,z,decide_eq_true_eq,u.not_ge,v,if_true,if_false] <;> norm_num <;> linarith
        have e : F z = 1 := by
          have h : (0:ℝ) ∈ rationals := ⟨0,by simp⟩
          simp [F,z,BadMiddle,p103_l31,h]
        exact (csSup_le ⟨_,mem_image_of_mem _ n⟩
          (by rintro _ ⟨y,_,rfl⟩; exact (b y).2)).antisymm
          (le_csSup (bounds bd (show cell S P x ⊆ S from fun _ hy => hy.1)).2 ⟨z,hz,e⟩)
      rw [Chi,p123_l08,indicator_of_notMem m]
      have zero (y) (hy : y ∈ cell S P x) : F y = 0 := by
        apply if_neg
        rintro ⟨e,_⟩
        have j := hy.2 a
        have k := hy.2 d
        simp [a,d,half,code,left,e] at j k
        apply m
        refine ⟨fun i => ?_,fun i => ?_⟩
        · fin_cases i
          · change 1/2-ε ≤ x 0; split_ifs at j <;> linarith
          exact hx.1 1
        fin_cases i
        · change x 0 ≤ 1/2+ε; split_ifs at k <;> linarith
        exact hx.2 1
      have e : F '' cell S P x = {0} := Subset.antisymm
        (by rintro _ ⟨y,hy,rfl⟩; exact zero y hy) (singleton_subset_iff.mpr ⟨x,n,zero x n⟩)
      rw [e,csSup_singleton]
    exact (indicator_of_notMem hx _).trans (indicator_of_notMem (mt (@sub x) hx) _).symm
  have vol : volume.real D = 2*ε := by
    have h : (![1/2-ε,0] : X (Fin 2)) ≤ ![1/2+ε,1] := by
      intro i; fin_cases i <;> simp <;> linarith
    rw [(volumes h).1]
    simp [BoxVolume,p091_l17,Fin.prod_univ_two]; ring
  rw [U,← (sumStep (show IsCompact S from isCompact_Icc) P F sSup).2,
    ← integral_indicator measurableSet_Icc,integral_congr_ae eq,Chi,p123_l08,
    integral_indicator_const _ measurableSet_Icc,smul_eq_mul,mul_one,vol]
abbrev MiddleBandSums := @p103_l62 -- 103:62-104:10 Two cuts isolate the exceptional column. The lower sum vanishes and the upper step is the middle band indicator away from the cutting lines.

def p107_l65 (x y : ℝ) : ℝ := if y ∈ rationals then x else 0
abbrev SwitchingSlope := p107_l65 -- 107:65-71 Alternate between the identity and zero according to the second coordinate.

lemma twoLevels (x : ℝ) :
    Lo (SwitchingSlope x) 0 1 = min x 0 ∧ Hi (SwitchingSlope x) 0 1 = max x 0 := by
  have b : Bounds (SwitchingSlope x) 0 1 (min x 0) (max x 0) := by
    intro y _; unfold SwitchingSlope p107_l65; split <;> simp
  have k := allSums zero_le_one (denseSums b (by
    intro a b _ h _
    obtain ⟨q,l,u⟩ := exists_rat_btwn h
    obtain ⟨t,z,v,w⟩ := exists_irrational_btwn h
    have m : x ∈ SwitchingSlope x '' Icc a b :=
      ⟨q,⟨l.le,u.le⟩,if_pos (mem_range_self q)⟩
    have n : (0:ℝ) ∈ SwitchingSlope x '' Icc a b := ⟨t,⟨v.le,w.le⟩,if_neg z⟩
    rcases le_total x 0 with p|p
    · rwa [min_eq_left p,max_eq_right p,and_iff_right m]
    rwa [min_eq_right p,max_eq_left p,and_iff_right n]))
  simpa using k

theorem exercise_10_2_8_a :
    (∀ y, Has (fun x => SwitchingSlope x y) (-1) 1 0) ∧
    Has (fun y => area (fun x => SwitchingSlope x y) (-1) 1) 0 1 0 ∧
    ¬(∀ x ∈ Icc (-1:ℝ) 1, RI (SwitchingSlope x) 0 1) := by
  have h (y : ℝ) : Has (fun x => SwitchingSlope x y) (-1) 1 0 := by
    by_cases k : y ∈ rationals
    · simp only [SwitchingSlope,p107_l65,k,if_true]
      exact ⟨lemma_5_2_7 (by norm_num) continuousOn_id,by
        change area id (-1) 1 = 0; rw [continuousBridge (by norm_num) continuousOn_id]; simp only [id_eq]; rw [integral_id]; norm_num⟩
    simpa [SwitchingSlope,p107_l65,k] using example_5_1_11 (show (-1:ℝ) ≤ 1 by norm_num) 0
  refine ⟨h,?_,fun p => ?_⟩
  · simp_rw [(h _).2]; simpa using example_5_1_11 zero_le_one 0
  have e := (p 1 (by norm_num)).2.2
  norm_num [(twoLevels 1).1,(twoLevels 1).2] at e
abbrev SlopeOrderFailure := exercise_10_2_8_a -- 107:65-80 Symmetric integration gives zero on every row; the last column has a Darboux gap.

theorem exercise_10_2_8_b :
    Has (fun x => Hi (SwitchingSlope x) 0 1) (-1) 1 (1/2) ∧
    Has (fun x => Lo (SwitchingSlope x) 0 1) (-1) 1 (-(1/2)) := by
  simp_rw [(twoLevels _).1,(twoLevels _).2]
  have h (f : ℝ → ℝ) (c : Continuous f) :
      area f (-1) 1 = (∫ x in (-1:ℝ)..0, f x) + ∫ x in (0:ℝ)..1, f x := by
    rw [continuousBridge (by norm_num) c.continuousOn,
      intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)]
  have l : ∀ x ∈ uIcc (-1:ℝ) 0, x ≤ 0 := by
    rw [uIcc_of_le (by norm_num)]; exact fun _ hx => hx.2
  have r : ∀ x ∈ uIcc (0:ℝ) 1, 0 ≤ x := by
    rw [uIcc_of_le zero_le_one]; exact fun _ hx => hx.1
  constructor
  · refine ⟨lemma_5_2_7 (by norm_num) (by fun_prop),?_⟩
    rw [h _ (by fun_prop),intervalIntegral.integral_congr (g := fun _ => 0)
      (fun x hx => max_eq_right (l x hx)),intervalIntegral.integral_congr
      (f := fun x => max x 0) (g := fun x => x) (fun x hx => max_eq_left (r x hx))]
    norm_num [integral_id]
  refine ⟨lemma_5_2_7 (by norm_num) (by fun_prop),?_⟩
  rw [h _ (by fun_prop),intervalIntegral.integral_congr (g := fun x => x)
    (fun x hx => min_eq_left (l x hx)),intervalIntegral.integral_congr
    (f := fun x => min x 0) (g := fun _ => 0) (fun x hx => min_eq_right (r x hx))]
  norm_num [integral_id]
abbrev OppositeSlopeEnvelopes := exercise_10_2_8_b -- 107:81-89 The upper and lower sections are the two signed half ramps, integrating to plus and minus one half.

theorem exercise_10_2_8_c (v : ℝ) :
    ¬Joint (Icc (-1:X (Fin 1)) 1) (cube (Fin 1))
      (fun x y => SwitchingSlope (x 0) (y 0)) v := by
  intro h
  obtain ⟨⟨a,x⟩,⟨b,y⟩⟩ := theorem_10_2_2 h
  obtain ⟨c,e⟩ := (proposition_10_1_10 a a (-1)).1
  obtain ⟨p,w⟩ := (proposition_10_1_10 b c 1).2
  obtain ⟨t,_,n,k⟩ := exercise_10_4_13 p (fun _ hx => by
    have z := (bracket h.2.1 (sliceBd h.2.2.1 hx) ∅).2.1; linarith)
    (by rw [w,y,e,x]; ring)
  have sub : cube (Fin 1) ⊆ t ∪ {x | x 0 = 0} := by
    intro x hx
    by_cases d : x 0 = 0
    · exact Or.inr d
    left
    by_contra m
    have u : x ∈ Icc (-1:X (Fin 1)) 1 := ⟨(neg_nonpos.mpr zero_le_one).trans hx.1,hx.2⟩
    have r : Riemann (cube (Fin 1)) (fun y => SwitchingSlope (x 0) (y 0)) :=
      ⟨h.2.1,sliceBd h.2.2.1 u,by linarith [k x ⟨u,m⟩]⟩
    have q := (proposition_10_1_10 r r (x 0)⁻¹).1.1
    apply denseFailure (denseRational (0 : Fin 1)) (ratWall 0)
    convert q using 1
    funext y; by_cases z : y 0 ∈ rationals <;> simp [Chi,p123_l08,SwitchingSlope,p107_l65,z,d] <;> simpa [rationals] using z
  exact one_ne_zero (cubeVolume.symm.trans (measure_mono_null sub
    (measure_union_null n (Measure.pi_hyperplane (fun _ : Fin 1 => volume) 0 0))))
abbrev FubiniRulesOutSlope := exercise_10_2_8_c -- 107:90-90 Fubini would force almost every column to be integrable, contradicting the rational oscillation after scaling.

def p107_l91 (x y : ℝ) : ℝ := if x ∈ rationals then popcorn y else 0
abbrev GatedHeight := p107_l91 -- 107:91-97 Gate the popcorn height by rationality of the first coordinate.
theorem exercise_10_2_9_b (y : ℝ) :
    Hi (fun x => GatedHeight x y) 0 1 = popcorn y ∧
    Lo (fun x => GatedHeight x y) 0 1 = 0 ∧ (y ∈ rationals → 0 < popcorn y) := by
  have p := (heightRange y).1
  obtain ⟨l,u⟩ := twoLevels (popcorn y)
  refine ⟨u.trans (max_eq_left p),l.trans (min_eq_right p),?_⟩
  rintro ⟨q,rfl⟩; rw [popcorn_rat]; exact one_div_pos.mpr (by exact_mod_cast q.den_pos)
abbrev GatedHeightColumns := exercise_10_2_9_b -- 107:99-103 The upper value is the height and the lower is zero, unequal precisely at rational ordinates.

theorem exercise_10_2_9_c :
    (∀ x, Has (GatedHeight x) 0 1 0) ∧ Has (fun x => area (GatedHeight x) 0 1) 0 1 0 ∧
      ¬(∀ y ∈ Icc (0:ℝ) 1, RI (fun x => GatedHeight x y) 0 1) := by
  have z : Has (fun _ => 0) 0 1 0 := by simpa using example_5_1_11 zero_le_one 0
  have h (x : ℝ) : Has (GatedHeight x) 0 1 0 := by
    unfold GatedHeight p107_l91
    by_cases u : x ∈ rationals
    · simpa [GatedHeight,p107_l91,u] using exercise_5_2_11.1
    simpa [GatedHeight,p107_l91,u] using z
  refine ⟨h,?_,fun k => ?_⟩
  · simp_rw [(h _).2]; exact z
  obtain ⟨a,b,c⟩ := exercise_10_2_9_b 0
  exact (c (by simp [rationals])).ne (b.symm.trans ((k 0 (by simp)).2.2.trans a))
abbrev OnlyHeightFirst := exercise_10_2_9_c -- 107:104-112 Every vertical integral vanishes; the horizontal section at zero already fails.

theorem p107_l113 :
    Has (fun y => Hi (fun x => GatedHeight x y) 0 1) 0 1 0 ∧
    Has (fun y => Lo (fun x => GatedHeight x y) 0 1) 0 1 0 ∧
    RInt (cube (Fin 2)) (fun x => GatedHeight (x 0) (x 1)) = 0 := by
  simp_rw [(exercise_10_2_9_b _).1,(exercise_10_2_9_b _).2.1]
  refine ⟨exercise_5_2_11.1,by simpa using example_5_1_11 zero_le_one 0,?_⟩
  rw [bridge (show Riemann (cube (Fin 2)) (fun x => GatedHeight (x 0) (x 1)) from exercise_10_2_9_a)]
  rw [integral_congr_ae (g := fun _ => 0),integral_zero]
  filter_upwards [ae_restrict_of_ae (avoids (ratWall (0 : Fin 2)))] with x hx using if_neg hx
abbrev BothHeightEnvelopes := p107_l113 -- 107:113-123 The two envelope iterates and the surface all have value zero.

end Lebl.BasicAnalysis2.Chapter10
