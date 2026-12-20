import Trench.IntroductionToRealAnalysis.Chapter07.Improper
import Trench.IntroductionToRealAnalysis.Chapter07.Switching

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 Set MeasureTheory Real
open Lebl.BasicAnalysis1.Chapter05 (RI)
open scoped Classical Matrix

theorem p465_l17_counterexample :
    (![0,0] : Plane) ∉ {x : Plane | (x 0)^2+(x 1)^2 = 1 ∧ 0 ≤ x 0} := by
  norm_num

theorem exercise_7_2_5_c_counterexample :
    ∃ x ∈ planeBox 0 1 0 1, x 0*x 1 = 0 ∧ √((x 0)^2+(x 1)^2) = 0 := by
  exact ⟨0,by simp [planeBox,Pi.le_def,Fin.forall_fin_two],by simp⟩

theorem exercise_7_2_10_counterexample :
    ∃ F : ℝ → ℝ → ℝ,
      Riemann (planeBox 0 1 2 3) (fun x => F (x 0) (x 1)) ∧
      ¬ RI (fun x => upper (segmentBox 0 1) (fun y => F x (y 0))) 0 1 := by
  let g := fun x : ℝ => if x ∈ Lebl.BasicAnalysis1.Chapter03.rationals then (0:ℝ) else 1
  let F := fun x y : ℝ => if y ≤ 1 then g x else 0
  have r := theorem_10_1_15 (s := planeBox 0 1 2 3) (f := fun _ => 0)
    isCompact_Icc continuousOn_const
  refine ⟨F,(p096_l60 r (g := fun x => F (x 0) (x 1)) ?_).1,?_⟩
  · intro x hx
    exact if_neg (by linarith [show 2 ≤ x 1 from hx.1 1])
  have e (x : ℝ) : upper (segmentBox 0 1) (fun y => F x (y 0)) = g x := by
    have h := proposition_10_1_6 (s := segmentBox 0 1) (f := fun y => F x (y 0))
      (m := g x) (M := g x) isCompact_Icc (by
        intro y hy; simp [F,(segmentMem.mp hy).2])
    have v : volume.real (segmentBox 0 1) = 1 := by
      erw [(volumes (show (0:Line) ≤ 1 from zero_le_one)).1]; simp [BoxVolume,p091_l17]
    rw [v,mul_one] at h
    exact le_antisymm h.2.2 (h.1.trans h.2.1)
  simp_rw [e]
  intro h
  have q := (p091_l07 zero_le_one g).2.2.1.mpr h
  obtain ⟨l,u⟩ := denseExtremes (a := (0:Line)) (b := 1) (m := 0) (M := 1)
    (f := fun x => g (x 0)) (by intro x _; unfold g; split <;> simp) (by
      intro a b _ k
      obtain ⟨⟨x,hx,p⟩,y,hy,t⟩ := bothKinds (k 0)
      have i (v : ℝ) (hv : v ∈ Icc (a 0) (b 0)) : (fun _ => v) ∈ Icc a b :=
        ⟨fun j => by fin_cases j; exact hv.1,fun j => by fin_cases j; exact hv.2⟩
      exact ⟨⟨_,i _ hx,if_pos p⟩,_,i _ hy,if_neg t⟩)
  have w := q.2.2
  erw [l,u,(volumes (show (0:Line) ≤ 1 from zero_le_one)).1] at w
  norm_num [BoxVolume,p091_l17] at w

theorem answer_7_2_14_d_counterexample :
    ∃ r ∈ Ioo (-1:ℝ) 0, exp (2*r) = -2*r ∧
      RegionInt (region r 3 (fun x => -2*x) (fun x => exp (2*x))) (onPair fun _ _ => 1)
        ≠ (exp 6+17)/2 := by
  obtain ⟨r,h,e,t,m⟩ := exercise_7_2_14_d
  exact ⟨r,h,e,t.2.2.trans_ne m.ne'⟩

-- Use distinct first and second upper endpoints, 1 and 2. The printed
-- question uses 2 twice, whereas the answers use each endpoint once.
theorem answer_7_2_19_a_counterexample :
    RInt (planeBox 0 2 0 2) (fun x => ∑ i, x i) ≠ 3 := by
  rw [(exercise_7_2_19_a (show (![0,0] : Plane) ≤ ![2,2] by
    intro i; fin_cases i <;> norm_num)).2]
  norm_num [BoxVolume,p091_l17,Fin.prod_univ_two,Fin.sum_univ_two]

theorem answer_7_2_19_b_counterexample :
    RInt (planeBox 0 2 0 2) (fun x => ∑ i, (x i)^2) ≠ 10/3 := by
  rw [(exercise_7_2_19_b (show (![0,0] : Plane) ≤ ![2,2] by
    intro i; fin_cases i <;> norm_num)).2]
  norm_num [BoxVolume,p091_l17,Fin.prod_univ_two,Fin.sum_univ_two]

theorem answer_7_2_19_c_counterexample :
    RInt (planeBox 0 2 0 2) (fun x => ∏ i, x i) ≠ 1 := by
  rw [(exercise_7_2_19_c (show (![0,0] : Plane) ≤ ![2,2] by
    intro i; fin_cases i <;> norm_num)).2]
  norm_num [Fin.prod_univ_two]

theorem exercise_7_2_22_counterexample :
    ¬ RI (fun y : ℝ => 1/√(0^2+y^2)) 0 1 := by
  rintro ⟨_,⟨m,M,h⟩,_⟩
  let C := |M|+2
  have c : 1 < C := by unfold C; linarith [abs_nonneg M]
  have p : 0 < C := by linarith
  have k := (h C⁻¹ ⟨by positivity,inv_le_one_of_one_le₀ c.le⟩).2
  simp only [zero_pow (by decide : 2 ≠ 0),zero_add,sqrt_sq (inv_pos.mpr p).le,one_div,inv_inv] at k
  unfold C at k
  linarith [le_abs_self M]

theorem p496_l40_counterexample :
    let R := Icc (-1:Line) 1
    let s := Icc (-1:Line) 0 ∪ rationalTrace
    let P : Grid (Fin 1) := {(0,0)}
    s ⊆ R ∧ ¬ Small (frontier s) ∧ (-1:Line) ∈ frontier s ∧
    ∀ d : Code P, (-1:Line) ∈ Block R P d → Block R P d ⊆ s := by
  intro R s P
  have k : s ⊆ R := by
    rintro x (hx|hx)
    · exact ⟨hx.1,hx.2.trans zero_le_one⟩
    exact ⟨(neg_nonpos.mpr zero_le_one).trans hx.1.1,hx.1.2⟩
  refine ⟨k,fun z => ?_,⟨subset_closure (Or.inl (left_mem_Icc.mpr (neg_nonpos.mpr zero_le_one))),
    fun h => ?_⟩,fun d hd x hx => ?_⟩
  · have e : s ∩ cube (Fin 1) = rationalTrace := by
      ext x
      constructor
      · rintro ⟨h|h,m⟩
        · have v : x = 0 := le_antisymm h.2 m.1
          exact ⟨m,⟨0,by simp [v]⟩⟩
        exact h
      exact fun h => ⟨Or.inr h,h.1⟩
    have j := (theorem_7_3_1 (isCompact_Icc.isBounded.subset k)).mpr z
    have t := (exercise_7_3_3 j (fromBoundary isCompact_Icc.isBounded
      (boxNull (0:Line) 1))).2
    rw [e] at t
    exact p524_l53.2 t
  · have v := interior_mono k h
    unfold R at v
    rw [← pi_univ_Icc,interior_pi_set finite_univ] at v
    simp only [interior_Icc] at v
    exact lt_irrefl (-1:ℝ) (v 0 trivial).1
  let w : ↥P := ⟨(0,0),by simp [P]⟩
  have l := hd.2 w
  have b := hx.2 w
  refine Or.inl ⟨hx.1.1,fun i => ?_⟩
  fin_cases i
  cases m : d w <;> norm_num [half,m,w] at l <;> norm_num [half,m,w] at b ⊢ <;> exact b

-- For the identity matrix, take α = (0,1) and β = (2,2). The common
-- floor α₁ gives a square, not the rectangle with separate lower bounds.
theorem answer_7_3_24_a_counterexample :
    let α : Plane := ![0,1]
    let β : Plane := ![2,2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    Lebl.BasicAnalysis2.Chapter10.Content (slabs A (fun _ => α 0) β) ≠ (∏ i, (β i-α i)) / |A.det| := by
  intro α β A
  have w : (fun _ : Fin 2 => α 0) = (![0,0] : Plane) := by
    ext i; fin_cases i <;> rfl
  rw [w]
  change Lebl.BasicAnalysis2.Chapter10.Content (slabs (1 : Matrix (Fin 2) (Fin 2) ℝ) ![0,0] ![2,2]) ≠ _
  rw [(exercise_7_3_24_a (A := 1) (by simp) (show (![0,0] : Plane) ≤ ![2,2] by
    intro i; fin_cases i <;> norm_num)).2]
  norm_num [A,α,β,BoxVolume,p091_l17,Fin.prod_univ_two]

theorem exercise_7_3_24_b_counterexample :
    let α : Plane := ![0,1]
    let β : Plane := ![2,2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let c : Plane := ![0,1]
    let S := slabs A (fun _ => α 0) β
    RegionInt S (fun x => c ⬝ᵥ x) ≠ Lebl.BasicAnalysis2.Chapter10.Content S / 2 * ∑ i, (Aᵀ⁻¹ *ᵥ c) i * (α i+β i) := by
  intro α β A c S
  have w : (fun _ : Fin 2 => α 0) = (![0,0] : Plane) := by
    ext i; fin_cases i <;> rfl
  have q : S = slabs (1 : Matrix (Fin 2) (Fin 2) ℝ) ![0,0] ![2,2] := by
    unfold S; rw [w]
  rw [q]
  have h : (![0,0] : Plane) ≤ ![2,2] := by intro i; fin_cases i <;> norm_num
  have k := (exercise_7_3_24_b_corrected (A := 1) (by simp) h ![0,1]).2
  unfold c
  rw [k,(exercise_7_3_24_a (A := 1) (by simp) h).2]
  norm_num [A,α,β,BoxVolume,p091_l17,Fin.prod_univ_two,Fin.sum_univ_two]

abbrev ArcExcludesItsCenter := @p465_l17_counterexample -- 465:9-20
abbrev UndefinedRadialCorner := @exercise_7_2_5_c_counterexample -- 491:37-43
abbrev ExtraneousIntervalMayDestroyIntegrability := @exercise_7_2_10_counterexample -- 492:94-101
abbrev NegativeIntersectionAnswerFails := @answer_7_2_14_d_counterexample -- 575:64-64
abbrev FirstMomentRepeatedEndpoint := @answer_7_2_19_a_counterexample -- 575:84-86
abbrev SquareMomentRepeatedEndpoint := @answer_7_2_19_b_counterexample -- 575:87-91
abbrev ProductMomentRepeatedEndpoint := @answer_7_2_19_c_counterexample -- 575:92-96
abbrev SingularCapSectionUnbounded := @exercise_7_2_22_counterexample -- 494:29-39
abbrev EnclosingBoxBoundaryMissed := @p496_l40_counterexample -- 496:39-43
abbrev CommonSlabFloorChangesVolume := @answer_7_3_24_a_counterexample -- 575:133-133
abbrev CommonSlabFloorChangesCentroid := @exercise_7_3_24_b_counterexample -- 527:31-71
end Trench.IntroductionToRealAnalysis.Chapter07
