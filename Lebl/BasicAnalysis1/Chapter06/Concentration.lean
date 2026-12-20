import Lebl.BasicAnalysis1.Chapter06.Interchange

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02 Chapter05
open scoped Topology

def wedge (n : ℕ) (x : ℝ) :=
  if x = 0 then 0 else if x < reciprocal n then idx n-idx n^2*x else 0

theorem wedgeArea (n : ℕ) : Has (wedge n) 0 1 (1/2) := by
  let f := fun x => idx n-idx n^2*x
  have p := idxPos n
  obtain ⟨l,r⟩ := recUnit n
  have u := exercise_5_2_3 (lemma_5_2_7 l (f := f) (by unfold f; fun_prop))
    (g := wedge n) (fun x hx => by simp only [f,wedge,if_neg hx.1.ne',if_pos hx.2])
  have v := Chapter05.flat r (f := wedge n) 0 (fun x hx => by
    simp only [wedge,if_neg (not_lt.mpr hx.1.le)]; simp)
  have h := (proposition_5_2_2 l r).1.mpr ⟨u.1,v.1⟩
  have e := everywhere (f := f) (F := fun x => idx n*x-idx n^2*x^2/2)
    (by unfold f; fun_prop) (fun x => by
      convert! ((hasDerivAt_id' x).const_mul (idx n)).sub
        ((((hasDerivAt_id' x).fun_pow 2).const_mul (idx n^2)).div_const 2) using 1
      unfold f; ring) 0 (reciprocal n)
  refine ⟨h,?_⟩
  rw [(proposition_5_2_2 l r).2 h,u.2,v.2,e]
  unfold reciprocal
  field_simp
  <;> ring

theorem scaledWedge (s : Sequence) :
    PW (fun n x => s n*wedge n x) (fun _ => 0) (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with e|e
  · simp [← e,wedge,Lim]
  apply tendsto_const_nhds.congr'
  filter_upwards [example_2_1_4.eventually (gt_mem_nhds e)] with n hn
  simp only [wedge,if_neg (not_lt.mpr hn.le)]; simp

theorem example_6_2_3 :
    (∀ n, Has (wedge n) 0 1 (1/2)) ∧ PW wedge (fun _ => 0) (Icc 0 1) ∧
    Lim (fun n => area (wedge n) 0 1) (1/2) ∧ Has (fun _ => 0) 0 1 0 ∧ (1:ℝ)/2 ≠ 0 :=
  ⟨wedgeArea,by simpa using scaledWedge (fun _ => 1),
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (wedgeArea n).2.symm),
    by simpa using example_5_1_11 zero_le_one 0,by norm_num⟩
abbrev EscapingTriangleArea := example_6_2_3

theorem p235_l69 :
    ∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ), (∀ n, RI (F n) 0 1) ∧ RI f 0 1 ∧ PW F f (Icc 0 1) ∧
      conv (fun n => area (F n) 0 1) ∧ ¬Lim (fun n => area (F n) 0 1) (area f 0 1) := by
  obtain ⟨h,t,l,z,e⟩ := example_6_2_3
  exact ⟨wedge,fun _ => 0,fun n => (h n).1,z.1,t,⟨_,l⟩,
    fun k => e ((tendsto_nhds_unique l k).trans z.2)⟩
abbrev PointwiseFailsIntegralInterchange := p235_l69

theorem p236_l18 (n : ℕ) : ContinuousOn (wedge n) (Ioc 0 1) ∧
    Bounds (wedge n) 0 1 0 (idx n) := by
  have z (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : wedge n x = idx n*ramp n x := by
    rw [wedge,if_neg hx.1.ne',example_6_2_1.2.1]
    split <;> ring
  refine ⟨(continuousOn_const.mul (example_6_2_1.1 n).continuousOn).congr z,fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with e|e
  · simp [wedge,← e,(idxPos n).le]
  rw [z x ⟨e,hx.2⟩]
  exact ⟨mul_nonneg (idxPos n).le (le_max_right ..),
    mul_le_of_le_one_right (idxPos n).le (max_le
      (sub_le_self _ (mul_nonneg (idxPos n).le hx.1)) zero_le_one)⟩
abbrev TriangleRegularity := p236_l18

def amplified (s : Sequence) (n : ℕ) (x : ℝ) := 2*s n*wedge n x
theorem amplify (s : Sequence) : PW (amplified s) (fun _ => 0) (Icc 0 1) ∧
    ∀ n, Has (amplified s n) 0 1 (s n) := by
  refine ⟨scaledWedge (fun n => 2*s n),fun n => ?_⟩
  have z := (wedgeArea n).1.scale (2*s n)
  rw [(wedgeArea n).2,show 2*s n*(1/2) = s n by ring] at z
  exact z
theorem exercise_6_2_12_a :
    PW (amplified idx) (fun _ => 0) (Icc 0 1) ∧ (∀ n, RI (amplified idx n) 0 1) ∧
    StrictMono (fun n => area (amplified idx n) 0 1) ∧
    Tendsto (fun n => area (amplified idx n) 0 1) atTop atTop := by
  obtain ⟨h,w⟩ := amplify idx
  refine ⟨h,fun n => (w n).1,?_,example_2_3_11.1.congr' (Eventually.of_forall fun n => (w n).2.symm)⟩
  intro i j ij
  dsimp only
  rw [(w i).2,(w j).2]
  unfold idx; gcongr
abbrev IncreasingTriangleIntegrals := exercise_6_2_12_a
theorem exercise_6_2_12_b : PW (amplified swing) (fun _ => 0) (Icc 0 1) ∧
    ∀ n, Has (amplified swing n) 0 1 ((-1)^(n+1)) := amplify swing
abbrev AlternatingTriangleIntegrals := exercise_6_2_12_b

theorem exercise_6_2_9 : PW (amplified idx) (fun _ => 0) (Icc 0 1) ∧
    (∀ n, RI (amplified idx n) 0 1) ∧ Tendsto (fun n => p243_l49 (amplified idx n)) atTop atTop := by
  obtain ⟨h,w,_,t⟩ := exercise_6_2_12_a
  refine ⟨h,w,t.congr' (Eventually.of_forall fun n => ?_)⟩
  exact (p188_l43 (w n) (g := fun x => |amplified idx n x|) (fun x hx =>
    (abs_of_nonneg (mul_nonneg (mul_pos two_pos (idxPos n)).le ((p236_l18 n).2 x hx).1)).symm)).2.symm
abbrev DivergentMeanNorm := exercise_6_2_9

def cutoff (n : ℕ) (x : ℝ) := if x < reciprocal n then 0 else 1/x
theorem example_6_2_7 : (∀ n, ∀ x ∈ Icc (0:ℝ) 1, |cutoff n x| ≤ idx n) ∧
    PW cutoff (fun x => if x = 0 then 0 else 1/x) (Icc 0 1) ∧
    ¬Bound (Icc 0 1) (fun x => if x = 0 then 0 else 1/x) := by
  refine ⟨fun n x _ => ?_,fun x hx => ?_,?_⟩
  · unfold cutoff; split
    · rw [abs_zero]; exact (idxPos n).le
    · rename_i e
      have i := (recPos n).trans_le (not_lt.mp e)
      rw [abs_of_pos (one_div_pos.mpr i)]
      simpa [reciprocal] using one_div_le_one_div_of_le (recPos n) (not_lt.mp e)
  · rcases hx.1.eq_or_lt with e|e
    · simp [← e,cutoff,recPos,Lim]
    apply tendsto_const_nhds.congr'
    filter_upwards [example_2_1_4.eventually (gt_mem_nhds e)] with n hn
    simp only [cutoff,if_neg e.ne',if_neg (not_lt.mpr hn.le)] <;> simp
  · rintro ⟨B,w⟩
    apply p051_l23.2
    exact ⟨B,fun n => by simpa [(idxPos n).ne',reciprocal] using w _ (recUnit n)⟩
abbrev UnboundedCutoffLimit := example_6_2_7

def box (n : ℕ) (x : ℝ) := reciprocal n*ElementaryStep (Icc 0 (idx n)) x
theorem exercise_6_2_22 :
    UC box (fun _ => 0) univ ∧ ∀ n, LocalOn (box n) univ ∧ Whole (box n) 1 := by
  refine ⟨uniformMajorant example_2_1_4 (fun n x _ => ?_),fun n => ?_⟩
  · by_cases i : x ∈ Icc 0 (idx n)
    · simp [box,ElementaryStep,p198_l81,i,abs_of_pos (idxPos n)]
    · simp [box,ElementaryStep,p198_l81,i,(idxPos n).le]
  have h (a b : ℝ) (e : a ≤ b) : Has (box n) a b (reciprocal n*overlap a b 0 (idx n)) := by
    have k := exercise_5_2_12 e (s := Icc 0 (idx n)) ⟨(idxPos n).le,Ioo_subset_Icc_self,Subset.rfl⟩
    have w := k.1.scale (reciprocal n)
    rwa [k.2] at w
  have i : LocalOn (box n) univ := fun a _ b _ e => (h a b e).1
  refine ⟨i,(wholeSplit i 0).mpr ⟨0,1,⟨fun x hx => (h x 0 hx).1,?_⟩,
    ⟨fun x hx => (h 0 x hx).1,?_⟩,zero_add 1⟩⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    simp [(h x 0 hx).2,overlap,min_eq_left (idxPos n).le,max_eq_right hx]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (idx n)] with x hx
    rw [(h 0 x ((idxPos n).le.trans hx)).2]
    simp [overlap,min_eq_right hx,max_eq_right (idxPos n).le,mul_comm,recMul,(idxPos n).ne']
abbrev SpreadingUnitMass := exercise_6_2_22

end Lebl.BasicAnalysis1.Chapter06
