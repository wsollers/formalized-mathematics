import Bridger.RealAnalysisConstructive.Chapter01.Numbers
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace Bridger.RealAnalysisConstructive.Chapter01
open Filter Finset
open scoped Topology

def tube (r : ℚ) := indexed (fun n => r-1/n) (fun n => r+1/n)
lemma tubeFacts (r : ℚ) : good (tube r) ∧ common (tube r) r := by
  have c : common (tube r) r := by
    rintro I ⟨n,p,u,v⟩; rw [NonemptyInterval.mem_def,u,v]
    exact ⟨sub_le_self _ (by positivity),le_add_of_nonneg_right (by positivity)⟩
  refine ⟨⟨?_,common_cons c⟩,c⟩
  intro e h; obtain ⟨n,p,t⟩ := bigNat (2/e)
  have u : (0:ℚ) < 1/n := by positivity
  refine ⟨box (r-1/n) (r+1/n) (by linarith),⟨n,p,rfl,rfl⟩,?_⟩
  have v := (div_lt_iff₀ h).mp t
  change r+1/(n:ℚ)-(r-1/n) < e; field_simp; linarith
def tubeR (r : ℚ) : Number := ⟨tube r,(tubeFacts r).1⟩

theorem exercise_1_4_1_a : embed 2 < embed 3 ∧ embed 2 ≤ embed 3 :=
  ⟨singleStrong.mpr (by unfold sep; decide +kernel),singleWeak.mpr (by decide +kernel)⟩
theorem exercise_1_4_1_b : tubeR 2 ≈ embed 2 ∧ tubeR 3 ≈ embed 3 ∧ tubeR 2 < tubeR 3 :=
  ⟨sameRational.mpr (tubeFacts _).2,sameRational.mpr (tubeFacts _).2,
    box (5/3) (7/3) (by norm_num),⟨3,by decide +kernel,by norm_num [box]⟩,
    box (8/3) (10/3) (by norm_num),⟨3,by decide +kernel,by norm_num [box]⟩,by unfold sep; decide +kernel⟩
lemma tubeThree : apart (tubeR 3) := .inr
  ⟨pt 0,rfl,box 2 4 (by norm_num),⟨1,by decide +kernel,by norm_num [box]⟩,by unfold sep; decide +kernel⟩
theorem exercise_1_4_1_c : let X := divR (tubeR 2) (tubeR 3) tubeThree;
    box (1/4) (3/2) (by norm_num) ∈ X.boxes ∧ box (3/7) 1 (by norm_num) ∈ X.boxes ∧ X ≈ embed (2/3) := by
  refine ⟨⟨box 1 3 (by norm_num),⟨1,by decide +kernel,by norm_num [box]⟩,_,⟨box 2 4 (by norm_num),
    ⟨1,by decide +kernel,by norm_num [box]⟩,.inl (by decide +kernel),rfl⟩,by decide +kernel⟩,?_,sameRational.mpr ?_⟩
  · exact ⟨box (3/2) (5/2) (by norm_num),⟨2,by decide +kernel,by norm_num [box]⟩,_,
      ⟨box (5/2) (7/2) (by norm_num),⟨2,by decide +kernel,by norm_num [box]⟩,.inl (by decide +kernel),rfl⟩,by decide +kernel⟩
  · rintro _ ⟨I,i,_,⟨J,j,a,rfl⟩,rfl⟩
    rw [show (2:ℚ)/3 = 2*(1/3) by norm_num]
    exact prodMem ((tubeFacts 2).2 I i) ((proposition_1_1_21 J a).1 3 ((tubeFacts 3).2 J j))

def partialAlt (a : ℕ → ℚ) (n : ℕ) := ∑ i ∈ range n, (-1:ℚ)^i * a i
theorem p059_l24 (a : ℕ → ℚ) (n : ℕ) :
    partialAlt a (2*n+1) = partialAlt a (2*n)+a (2*n) ∧
    partialAlt a (2*(n+1)) = partialAlt a (2*n+1)-a (2*n+1) := by
  unfold partialAlt; constructor
  · rw [sum_range_succ]; simp
  · rw [show 2*(n+1) = 2*n+1+1 by omega,sum_range_succ]; simp [pow_succ,sub_eq_add_neg]
def alt (a : ℕ → ℚ) (p : ∀ n, 0 < a n) (n : ℕ) :=
  box (partialAlt a (2*n)) (partialAlt a (2*n+1)) (by rw [(p059_l24 _ _).1]; exact le_add_of_nonneg_right (p _).le)
lemma altWidth (a : ℕ → ℚ) (p : ∀ n, 0 < a n) (n : ℕ) : width (alt a p n) = a (2*n) :=
  by change partialAlt a (2*n+1) - partialAlt a (2*n) = _; rw [(p059_l24 _ _).1]; ring

theorem exercise_1_4_2_h (a : ℕ → ℚ) (p : ∀ n, 0 < a n) (d : Antitone a) :
    Antitone (alt a p) ∧ consistent (Set.range (alt a p)) ∧
    (fine (Set.range (alt a p)) ↔ ∀ e : ℚ, 0 < e → ∃ n, a (2*n) < e) := by
  have k : Antitone (alt a p) := by
    apply antitone_nat_of_succ_le; intro n
    change partialAlt a (2*n) ≤ partialAlt a (2*(n+1)) ∧ partialAlt a (2*(n+1)+1) ≤ partialAlt a (2*n+1)
    rw [(p059_l24 a (n+1)).1,(p059_l24 a n).2]
    constructor <;> linarith [(p059_l24 a n).1,d (show 2*n ≤ 2*n+1 by omega),d (show 2*n+1 ≤ 2*(n+1) by omega)]
  refine ⟨k,?_,by simp [fine,altWidth]⟩
  rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩
  exact ⟨_,memUp (k (le_max_left n m)) (left _),memUp (k (le_max_right n m)) (left _)⟩

def reciprocalTerm (d : ℕ) (n : ℕ) := 1 / ((d:ℚ)*n+1)
lemma termPos (d n : ℕ) : 0 < reciprocalTerm d n := by unfold reciprocalTerm; positivity
def panel (d : ℕ) := alt (reciprocalTerm d) (termPos d)
def panelAnti (d : ℕ) := exercise_1_4_2_h _ (termPos d) (by
  intro i j h; unfold reciprocalTerm; apply one_div_le_one_div_of_le (by positivity); gcongr)
lemma panelFine {d : ℕ} (p : 0 < d) : good (Set.range (panel d)) := by
  refine ⟨(panelAnti d).2.2.mpr ?_,(panelAnti d).2.1⟩
  intro e h; obtain ⟨n,k⟩ := exists_nat_one_div_lt h
  refine ⟨n,lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) ?_) k⟩
  push_cast; nlinarith [natAtLeast p]
def logTwoR : Number := ⟨Set.range (panel 1),panelFine (by decide +kernel)⟩
def quarterR : Number := ⟨Set.range (panel 2),panelFine (by decide +kernel)⟩

theorem exercise_1_4_2_a : (panel 1 0).toProd = (0,1) ∧ (panel 1 1).toProd = (1/2,5/6) ∧
    (panel 1 2).toProd = (7/12,47/60) ∧ panel 1 2 ≤ panel 1 1 ∧ panel 1 1 ≤ panel 1 0 := by decide +kernel
theorem exercise_1_4_2_b (n : ℕ) : panel 1 (n+1) ≤ panel 1 n ∧ width (panel 1 n) = 1/(2*(n:ℚ)+1) :=
  ⟨(panelAnti 1).1 (Nat.le_succ n),by simp [panel,altWidth,reciprocalTerm]⟩
theorem exercise_1_4_2_c (n m : ℕ) : good logTwoR.boxes ∧
    ∀ x : ℚ, x ∈ panel 1 (max n m) ↔ x ∈ panel 1 n ∧ x ∈ panel 1 m := by
  refine ⟨logTwoR.valid,fun x => ⟨fun a => ⟨memUp ((panelAnti 1).1 (le_max_left _ _)) a,
    memUp ((panelAnti 1).1 (le_max_right _ _)) a⟩,?_⟩⟩
  intro p; rcases le_total n m with h|h
  · rw [max_eq_right h]; exact p.2
  · rw [max_eq_left h]; exact p.1
theorem exercise_1_4_2_d (n : ℕ) : good quarterR.boxes ∧ panel 2 (n+1) ≤ panel 2 n ∧
    width (panel 2 n) = 1/(4*(n:ℚ)+1) :=
  ⟨quarterR.valid,(panelAnti 2).1 (Nat.le_succ _),by simp [panel,altWidth,reciprocalTerm]; ring⟩
lemma panelBound (d n : ℕ) : bounded (panel d n) 1 := by
  have a : panel d n ≤ panel d 0 := (panelAnti d).1 (Nat.zero_le n)
  have k : (panel d 0).toProd = (0,1) := by simp [panel,alt,box,partialAlt,reciprocalTerm]
  have b : (panel d 0).fst = 0 := congrArg Prod.fst k
  have c : (panel d 0).snd = 1 := congrArg Prod.snd k
  exact ⟨by linarith [a.1],a.2.trans_eq c⟩
theorem exercise_1_4_2_e : width (times (panel 1 1000) (panel 2 1000)) < 1/1000 ∧
    fine (logTwoR * quarterR).boxes := by
  refine ⟨(proposition_1_1_27 _ _ one_pos one_pos (panelBound 1 1000) (panelBound 2 1000)).trans_lt ?_,
    (logTwoR * quarterR).valid.1⟩
  rw [(exercise_1_4_2_b _).2,(exercise_1_4_2_d _).2.2]; norm_num
theorem p060_l32 (n : ℕ) {e : ℚ} (p : 0 < e) (h : 2/e < (n:ℚ)+1) :
    times (panel 1 n) (panel 2 n) ∈ (logTwoR*quarterR).boxes ∧
    width (times (panel 1 n) (panel 2 n)) < e := by
  refine ⟨⟨_,⟨n,rfl⟩,_,⟨n,rfl⟩,rfl⟩,
    (proposition_1_1_27 _ _ one_pos one_pos (panelBound 1 n) (panelBound 2 n)).trans_lt ?_⟩
  rw [(exercise_1_4_2_b _).2,(exercise_1_4_2_d _).2.2,one_mul,one_mul]
  have a : 2/((n:ℚ)+1) < e := (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ p).mp h])
  have k (d : ℚ) (t : 1 ≤ d) : 1/(d*n+1) ≤ 1/((n:ℚ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℚ) n])
  refine (add_le_add (k 2 (by norm_num)) (k 4 (by norm_num))).trans_lt ?_
  rw [← add_div,one_add_one_eq_two]; exact a
theorem exercise_1_4_2_f : logTwoR < quarterR :=
  ⟨_,⟨4,rfl⟩,_,⟨4,rfl⟩,by change (panel 1 4).snd < (panel 2 4).fst; decide +kernel⟩
theorem exercise_1_4_2_g : quarterR * quarterR < embed (5/8) := by
  refine ⟨times (panel 2 24) (panel 2 24),⟨_,⟨24,rfl⟩,_,⟨24,rfl⟩,rfl⟩,pt (5/8),rfl,?_⟩
  have a : (panel 2 24).snd = 861155216216700676697767265782552787507/1089380862964257455695840764614254743075 := by
    norm_num [panel,alt,box,partialAlt,sum_range_succ,reciprocalTerm]
  have z : (panel 2 0).fst = 0 := by simp [panel,alt,box,partialAlt]
  have p : 0 ≤ (panel 2 24).fst := z.symm.trans_le (show panel 2 24 ≤ panel 2 0 from (panelAnti 2).1 (by decide +kernel)).1
  change (times _ _).snd < (5:ℚ)/8
  rw [(p031_l30 _ _ p p).2,a]; norm_num

abbrev p060_l03 := Real.tendsto_sum_pi_div_four
theorem p059_l11 : Tendsto (fun n => (partialAlt (reciprocalTerm 1) n : ℝ)) atTop (𝓝 (Real.log 2)) := by
  have t : Tendsto (fun n : ℕ => 2*n) atTop atTop := tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id
  have e (n : ℕ) : partialAlt (reciprocalTerm 1) (2*n) = harmonic (2*n) - harmonic n := by
    induction n with
    | zero => simp [partialAlt]
    | succ n ih =>
      rw [(p059_l24 _ n).2,(p059_l24 _ n).1,ih,show 2*(n+1)=2*n+1+1 by omega,
        harmonic_succ (2*n+1),harmonic_succ (2*n),harmonic_succ n]
      unfold reciprocalTerm; push_cast; field_simp; ring
  have b := ((Real.tendsto_harmonic_sub_log.comp t).sub Real.tendsto_harmonic_sub_log).add_const (Real.log 2)
  rw [sub_self,zero_add] at b
  have v : Tendsto (fun n : ℕ => (partialAlt (reciprocalTerm 1) (2*n) : ℝ)) atTop (𝓝 (Real.log 2)) := by
    apply b.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp; rw [e]; push_cast; rw [Real.log_mul (by norm_num) (by positivity)]; ring
  have u : Antitone (fun i : ℕ => 1/((i:ℝ)+1)) := by
    intro i j h
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right h 1
  obtain ⟨l,h⟩ := u.tendsto_alternating_series_of_tendsto_zero
    (by
      simp only [one_div]
      apply Tendsto.inv_tendsto_atTop
      apply tendsto_atTop_add_const_right
      exact tendsto_natCast_atTop_atTop)
  have k : Tendsto (fun n => (partialAlt (reciprocalTerm 1) n : ℝ)) atTop (𝓝 l) := by
    simpa [partialAlt,reciprocalTerm] using h
  rwa [← tendsto_nhds_unique (k.comp t) v]

abbrev TwoBelowThree := @exercise_1_4_1_a
abbrev TwoShrinkingTubes := @exercise_1_4_1_b
abbrev TubeQuotients := @exercise_1_4_1_c
abbrev AlternatingCriterion := @exercise_1_4_2_h
abbrev PairedPartialSums := @p059_l24
abbrev NestedSumDiagram := @exercise_1_4_2_a
abbrev HarmonicWidths := @exercise_1_4_2_b
abbrev LogarithmFamily := @exercise_1_4_2_c
abbrev GregoryFamily := @exercise_1_4_2_d
abbrev ProductPanelPrecision := @exercise_1_4_2_e
abbrev RationalSeriesGap := @exercise_1_4_2_f
abbrev QuarterSquare := @exercise_1_4_2_g
abbrev LeibnizFormula := @p060_l03
abbrev HarmonicLogFormula := @p059_l11

abbrev ProductPanelIndex := @p060_l32

end Bridger.RealAnalysisConstructive.Chapter01
