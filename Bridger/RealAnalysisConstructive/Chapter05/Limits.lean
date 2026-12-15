import Bridger.RealAnalysisConstructive.Chapter05.Transforms
import Bridger.RealAnalysisConstructive.Chapter04.Oscillation

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Filter Topology Real Chapter04

variable {f : ℝ → ℝ} {a b B L : ℝ}

theorem exercise_5_3_8_a_corrected (h : UC f (Ici 1)) (p : ∀ x ∈ Ici 1, 0 ≤ f x)
    (t : Upper f 1 B) : Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e q
  obtain ⟨d,r,k⟩ := h _ (half_pos q)
  have small : CauchyAtInfinity f 1 := topCauchy.mpr (smallIff.mpr ⟨_,t⟩)
  obtain ⟨A,w⟩ := small (e*d/4) (by positivity)
  filter_upwards [eventually_gt_atTop A,eventually_ge_atTop 1] with x i j
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (p x j)]
  by_contra! n
  let y := x+d/2
  have o : x < y := lt_add_of_pos_right _ (half_pos r)
  have z := w y ⟨i.trans o,j.trans o.le⟩ x ⟨i,j⟩
  rw [← p186_l103 (show x ∈ Icc 1 y from ⟨j,o.le⟩)
    (restrictUC h (fun _ l => l.1)),add_sub_cancel_left] at z
  have low := areaMono o.le (f := fun _ => e/2) continuousOn_const
    (ucCont (restrictUC h (fun _ l => j.trans l.1))) (fun u l => by
      have v := k u (j.trans l.1) x j (by
        rw [abs_of_nonneg (sub_nonneg.mpr l.1)]
        have m := l.2; unfold y at m; linarith)
      linarith [(abs_le.mp v).1])
  rw [areaConst] at low
  have w' := (abs_lt.mp z).2
  dsimp [y] at low w'; nlinarith
abbrev UniformPositiveIntegralVanishes := @exercise_5_3_8_a_corrected

theorem exercise_5_3_8_a_obstruction : ¬ ∃ f : ℝ → ℝ, UC f (Ici 1) ∧
    (∀ x ∈ Ici 1, 0 ≤ f x) ∧ AtRight f 1 ∧ ¬Converges atTop f := by
  rintro ⟨f,h,p,⟨_,t⟩,n⟩
  exact n ⟨_,exercise_5_3_8_a_corrected h p t⟩
abbrev NoUniformSpikeExample := @exercise_5_3_8_a_obstruction

theorem exercise_5_3_8_b (h : UC f (Ici 1)) (p : ∀ x ∈ Ici 1, 0 ≤ f x)
    (t : Upper f 1 B) (w : Tendsto f atTop (𝓝 L)) : L = 0 :=
  tendsto_nhds_unique w (exercise_5_3_8_a_corrected h p t)
abbrev OnlyPossibleLimit := @exercise_5_3_8_b

def cosSq (x : ℝ) := cos x/x^2

lemma cosLocal : LocalUC cosSq (Ioi 0) :=
  localOfCont ordConnected_Ioi (continuous_cos.continuousOn.div (continuousOn_id.pow 2)
    fun x i => pow_ne_zero _ (ne_of_gt i))

theorem exercise_5_3_10_counterexample : ¬ ∃ L, OpenRay cosSq 0 L := by
  rintro ⟨L,u,b,p,X,Y,t,_⟩
  have z : ∀ᶠ x : ℝ in 𝓝[>] 0, 1/2 < cos x :=
    ((continuous_cos.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.eventually
      (lt_mem_nhds (by norm_num : (1:ℝ)/2 < cos 0)))
  obtain ⟨d,q,k⟩ := (nhdsGT_basis 0).eventually_iff.mp z
  let c := min (d/2) b
  have i : 0 < c := lt_min (half_pos q) p
  have w : Tendsto (fun x => area cosSq x c) (𝓝[>] (0:ℝ)) (𝓝 (X-area cosSq c b)) := by
    apply (t.sub_const _).congr'
    filter_upwards [self_mem_nhdsWithin] with x j
    linarith [localCut ordConnected_Ioi u j p i]
  apply not_tendsto_atTop_of_tendsto_nhds w
  refine poleDiverges i (by norm_num : (0:ℝ) < 1/2) u ?_
  intro y j
  have r := k (show y ∈ Ioo 0 d from ⟨j.1,j.2.trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self q))⟩)
  rw [invSq,cosSq,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right r.le (sq_nonneg _)
abbrev CosinePoleDiverges := @exercise_5_3_10_counterexample

theorem exercise_5_3_10_corrected : AtRight cosSq 1 := by
  refine dominatedEventually (localRestrict cosLocal (fun x i => mem_Ioi.mpr (zero_lt_one.trans_le i)))
    (invSqLocal one_pos) ?_ exercise_5_3_5
  apply Eventually.of_forall
  intro x
  rw [cosSq,abs_div,abs_of_nonneg (a := x^2) (sq_nonneg _)]
  exact div_le_div_of_nonneg_right (abs_cos_le_one _) (sq_nonneg _)
abbrev CosineTailComparison := @exercise_5_3_10_corrected

theorem exercise_5_3_11 (u : LocalUC f univ) (t : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun x => 1/x*area f 0 x) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr
  intro e p
  obtain ⟨A,r⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp t _ (half_pos p))
  let y := max A 0
  let C := area f 0 y-L*y
  filter_upwards [eventually_gt_atTop y,eventually_gt_atTop (|C|/(e/2))] with x o i
  have q := (le_max_right A 0).trans_lt o
  have v := summary_5_1_13_1 o.le (u (mem_univ y) (mem_univ x))
    (L := L-e/2) (U := L+e/2) (fun z j => by
      have k := r z ((le_max_left _ _).trans j.1)
      rw [Real.dist_eq,abs_lt] at k
      constructor <;> linarith)
  have h := abs_lt.mp ((div_lt_iff₀ (half_pos p)).mp i)
  dsimp [C] at h
  rw [Real.dist_eq,one_div,inv_mul_eq_div,← localCut ordConnected_univ u
    (mem_univ 0) (mem_univ x) (mem_univ y),abs_lt]
  have j := mul_nonneg p.le (le_max_right A 0)
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ q]; nlinarith [v.1]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ q]; nlinarith [v.2]
abbrev IntegralAverageAtInfinity := @exercise_5_3_11

def sineRatio (x : ℝ) := sin x/x

theorem p200_l56 (i : (0:ℝ) ∉ Icc a b) : UC sineRatio (Icc a b) := by
  apply restrictUC (exercise_4_2_7 (Icc a b)).1
  intro x j
  exact ⟨j,fun t => i ((show x = 0 from t) ▸ j)⟩
abbrev SineRatioAwayFromZero := @p200_l56

abbrev p200_l57 := exercise_4_2_7_b
abbrev SineRatioLimit := @p200_l57

theorem exercise_5_3_14_a (I : Set ℝ) : UC sineRatio (I \ {0}) := (exercise_4_2_7 I).1
abbrev SineRatioPunctured := @exercise_5_3_14_a

theorem exercise_5_3_14_b : UC sinc univ ∧ sinc 0 = 1 ∧ EqOn sinc sineRatio (univ \ {0}) :=
  (exercise_4_2_7 univ).2
abbrev SineRatioExtension := @exercise_5_3_14_b

theorem example_5_3_4 : UC sineRatio (Ioc 0 1) ∧ EqOn sinc sineRatio (Ioc 0 1) ∧ UC sinc (Icc 0 1) := by
  have i : Ioc (0:ℝ) 1 ⊆ univ \ {0} := fun _ j => ⟨mem_univ _,j.1.ne'⟩
  exact ⟨restrictUC (exercise_5_3_14_a _) i,exercise_5_3_14_b.2.2.mono i,
    restrictUC exercise_5_3_14_b.1 (subset_univ _)⟩
abbrev SineRatioOnUnit := @example_5_3_4

theorem exercise_5_3_14_c (p : 0 ≤ b) :
    (b = 0 ∧ area sinc 0 b = 0 ∧ area sinc (-b) 0 = 0) ∨
    (0 < b ∧ Starts sineRatio 0 b (area sinc 0 b) ∧ Ends sineRatio (-b) 0 (area sinc (-b) 0)) := by
  rcases p.eq_or_lt with e|q
  · left; simp [← e]
  have c (a : ℝ) := (p156_l04.mp (proposition_5_3_1_corrected ordConnected_univ
    exercise_5_3_14_b.1 (mem_univ a) (B := 1) (fun x _ => abs_sinc_le_one x))).continuousOn
  right
  have r (a : ℝ) : Continuous (area sinc a) := continuousOn_univ.mp (c a)
  refine ⟨q,?_,?_⟩
  · rw [areaFlip sinc b 0]
    apply ((r b).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.neg.congr'
    filter_upwards [Ioc_mem_nhdsGT q] with x j
    rw [← areaFlip]
    exact areaCongr j.2 continuous_sinc.continuousOn
      (fun _ i => sinc_of_ne_zero (j.1.trans_le i.1).ne')
  · apply ((r (-b)).continuousWithinAt (x := 0) (s := Iio 0)).tendsto.congr'
    filter_upwards [Ico_mem_nhdsLT (neg_lt_zero.mpr q)] with x j
    exact areaCongr j.1 continuous_sinc.continuousOn
      (fun _ i => sinc_of_ne_zero (i.2.trans_lt j.2).ne)
abbrev SineRatioEndpoints := @exercise_5_3_14_c

end
end Bridger.RealAnalysisConstructive.Chapter05
