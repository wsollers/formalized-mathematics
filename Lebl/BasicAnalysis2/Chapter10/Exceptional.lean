import Lebl.BasicAnalysis2.Chapter10.Calculations
import Lebl.BasicAnalysis1.Chapter03.Continuity

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Filter MeasureTheory Metric Lebl.BasicAnalysis1.Chapter03
open scoped Topology Classical Matrix ENNReal
variable {ι : Type} [Fintype ι] [Nonempty ι] {i : ι}

abbrev cube (ι : Type) := Icc (0 : X ι) 1
lemma cubeVolume : volume (cube ι) = 1 := by simp [cube,Real.volume_Icc_pi]
lemma chiBound (s t : Set (X ι)) : Limited s (Chi t) :=
  ⟨1,zero_le_one,fun x _ => by by_cases h : x ∈ t <;> simp [Chi,p123_l08,h]⟩

lemma denseRational (i : ι) : Dense {x : X ι | x i ∈ rationals} := by
  intro x
  refine Metric.mem_closure_iff.mpr fun ε h => ?_
  obtain ⟨q,l,u⟩ := exists_rat_btwn (show x i < x i + ε by linarith)
  refine ⟨Function.update x i (q:ℝ),by simp [rationals],?_⟩
  rw [dist_comm]
  apply (dist_pi_lt_iff h).mpr
  intro j
  by_cases e : j = i
  · simp only [e,Function.update_self,Real.dist_eq,abs_lt]; constructor <;> linarith
  simpa [e] using h

lemma ratWall (i : ι) : volume {x : X ι | x i ∈ rationals} = 0 := by
  apply measure_mono_null (t := ⋃ q : ℚ, {x : X ι | x i = q})
  · rintro x ⟨q,e⟩; exact mem_iUnion.mpr ⟨q,e.symm⟩
  exact measure_iUnion_null fun q => Measure.pi_hyperplane (fun _ : ι => (volume : Measure ℝ)) i (q:ℝ)

lemma denseFailure {s : Set (X ι)} (d : Dense s) (z : volume s = 0) :
    ¬Riemann (cube ι) (Chi s) := by
  intro r
  have eq : ∀ᵐ x, x ∉ cube ι := by
    filter_upwards [localized r (boxNull 0 1),avoids z] with x h hx k
    have n := p123_l36.mp (h k)
    exact n ⟨d x,fun m => hx (interior_subset m)⟩
  have e : volume (cube ι) = 0 := by rw [ae_iff] at eq; simpa only [not_not,setOf_mem_eq] using! eq
  exact one_ne_zero (cubeVolume.symm.trans e)

theorem exercise_10_1_11_a :
    Riemann (cube (Fin 2)) (Chi {x | x 0 = x 1}) ∧
    RInt (cube (Fin 2)) (Chi {x | x 0 = x 1}) = 0 := by
  let D : Submodule ℝ (X (Fin 2)) :=
    { carrier := {x | x 0 = x 1}
      add_mem' := by intro x y hx hy; change x 0 + y 0 = x 1 + y 1; rw [show x 0 = x 1 from hx,show y 0 = y 1 from hy]
      zero_mem' := rfl
      smul_mem' := by intro c x hx; change c * x 0 = c * x 1; rw [show x 0 = x 1 from hx] }
  have n : D ≠ ⊤ := by
    intro k
    have h : (![0,1] : X (Fin 2)) ∈ D := k.symm ▸ Submodule.mem_top
    exact zero_ne_one (show (0:ℝ) = 1 from h)
  exact exercise_10_4_3 isCompact_Icc (chiBound _ _) (isClosed_eq (continuous_apply 0)
    (continuous_apply 1)) (Measure.addHaar_submodule volume D n)
    (fun _ h => indicator_of_notMem h.2 _)
abbrev DiagonalSpike := exercise_10_1_11_a -- 102:3-13 The diagonal is a closed proper subspace and the characteristic function has integral zero.

theorem exercise_10_1_11_b :
    ¬Riemann (cube (Fin 2)) (Chi {x | x 0 ∈ rationals ∨ x 1 ∈ rationals}) :=
  denseFailure ((denseRational 0).mono (fun _ h => Or.inl h))
    (measure_union_null (ratWall 0) (ratWall 1))
abbrev RationalCoordinateCross := exercise_10_1_11_b -- 102:14-21 The two rational coordinate strips form a dense null set.

theorem exercise_10_4_5_b (i : ι) :
    ∃ (s : Set (X ι)) (f : X ι → ℝ), s ⊆ cube ι ∧ volume s = 0 ∧ ¬IsClosed s ∧
    Limited (cube ι) f ∧ ContinuousOn f (cube ι \ s) ∧ ¬Riemann (cube ι) f := by
  let t := {x : X ι | x i ∈ rationals}
  let s := cube ι ∩ t
  have z : volume s = 0 := measure_mono_null inter_subset_right (ratWall i)
  have c : ContinuousOn (Chi t) (cube ι \ s) :=
    continuousOn_const.congr fun _ h => indicator_of_notMem (fun l => h.2 ⟨h.1,l⟩) _
  have r := denseFailure (denseRational i) (ratWall i)
  exact ⟨s,Chi t,inter_subset_left,z,fun h =>
    r (exercise_10_4_5_a isCompact_Icc (chiBound _ _) h z c),chiBound _ _,c,r⟩
abbrev RemovingDenseExceptions := @exercise_10_4_5_b -- 121:51-52 A rational-coordinate indicator becomes constant after deleting a nonclosed null set.

theorem exercise_10_4_8_b :
    ∃ (g : X (Fin 2) → X (Fin 2)) (f : X (Fin 2) → ℝ),
    ContDiff ℝ 1 g ∧ ¬InjOn g (cube (Fin 2)) ∧ MapsTo g (cube (Fin 2)) (cube (Fin 2)) ∧
    Riemann (cube (Fin 2)) f ∧ ¬Riemann (cube (Fin 2)) (f ∘ g) := by
  let g : X (Fin 2) → X (Fin 2) := fun x => ![x 0,0]
  let t := {x : X (Fin 2) | x 0 ∈ rationals ∧ x 1 = 0}
  refine ⟨g,Chi t,contDiff_pi.mpr (fun i => ?_),?_,?_,?_,?_⟩
  · fin_cases i <;> simp [g] <;> fun_prop
  · intro k
    have e := k (show (0:X (Fin 2)) ∈ cube (Fin 2) from left_mem_Icc.mpr zero_le_one)
      (show (![0,1] : X (Fin 2)) ∈ cube (Fin 2) by
        simp [cube,Pi.le_def,Fin.forall_fin_two]) rfl
    exact zero_ne_one (congrFun e 1)
  · intro x hx
    simpa [g,cube,Pi.le_def,Fin.forall_fin_two] using And.intro (hx.1 0) (hx.2 0)
  · exact (exercise_10_4_3 isCompact_Icc (chiBound _ _)
      (isClosed_eq (continuous_apply 1) continuous_const)
      (Measure.pi_hyperplane (fun _ : Fin 2 => volume) 1 0)
      (fun x hx => indicator_of_notMem (fun u => hx.2 u.2) _)).1
  have e : Chi t ∘ g = Chi {x : X (Fin 2) | x 0 ∈ rationals} := by
    funext x; simp [Chi,p123_l08,Function.comp,g,indicator,t]
  rw [e]; exact denseFailure (denseRational 0) (ratWall 0)
abbrev CollapseToBadLine := exercise_10_4_8_b -- 122:18-18 Projection onto the bottom edge pulls a line-supported function back to a nonintegrable one.

theorem exercise_10_5_5_c (i : ι) :
    ∃ s t : Set (X ι), Jordan s ∧ t ⊆ s ∧ volume t = 0 ∧ ¬Jordan t ∧ ¬Jordan (s \ t) := by
  let s := cube ι
  let t := s ∩ {x | x i ∈ rationals}
  have j : Jordan s := fromBoundary isCompact_Icc.isBounded (boxNull 0 1)
  have z : volume t = 0 := measure_mono_null inter_subset_right (ratWall i)
  have n : ¬Jordan t := by
    intro u
    have r := (p123_l18 u (show t ⊆ s from inter_subset_left)).1
    apply denseFailure (denseRational i) (ratWall i)
    apply ofRegular r.1 (chiBound _ _)
    filter_upwards [regularOfRiemann r] with x h hx
    apply (h hx).congr_of_eventuallyEq_of_mem _ hx
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [Chi,p123_l08,t,indicator,show y ∈ s from hy]
  refine ⟨s,t,j,inter_subset_left,z,n,fun q => n ?_⟩
  have e : s \ (s \ t) = t := by unfold t; ext; simp
  exact e ▸ minusNull j (nullBoundary q)
abbrev BadNullDeletion := @exercise_10_5_5_c -- 127:47-48 A dense null trace of rational slices and its complement both fail the Jordan criterion.

lemma heightRange (x : ℝ) : popcorn x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ rationals
  · obtain ⟨q,rfl⟩ := h
    have u : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
    rw [popcorn_rat]
    exact ⟨by positivity,one_div_le_one_div_of_le zero_lt_one u |>.trans (by simp)⟩
  simp [popcorn,h]
lemma heightRegular (i : ι) : Riemann (cube ι) (fun x => popcorn (x i)) := by
  apply ofRegular isCompact_Icc (boundedRange fun _ _ => heightRange _)
  filter_upwards [avoids (ratWall i)] with x h _
  have k : ContinuousAt popcorn (x i) :=
    (continuousWithinAt_univ _ _).mp ((popcornAtCluster (clusterReal _)).mpr h)
  exact (k.comp (f := fun v : X ι => v i) (continuous_apply i).continuousAt).continuousWithinAt

theorem exercise_10_4_9 :
    Riemann (cube (Fin 2)) (fun x => popcorn (x 0) * popcorn (x 1)) :=
  (exercise_10_4_2 (heightRegular 0) (heightRegular 1) 1).2.2
abbrev PopcornSurface := exercise_10_4_9 -- 122:19-30 Multiply the two reduced-denominator heights, continuous away from the corresponding rational walls.

theorem exercise_10_2_9_a :
    Riemann (cube (Fin 2)) (fun x => if x 0 ∈ rationals then popcorn (x 1) else 0) := by
  apply ofRegular isCompact_Icc
  · apply boundedRange (m := 0) (M := 1)
    intro x _; split
    · exact heightRange _
    exact ⟨le_rfl,zero_le_one⟩
  filter_upwards [regularOfRiemann (heightRegular (ι := Fin 2) 1),avoids (ratWall 1)] with x k h hx
  have e : popcorn (x 1) = 0 := dif_neg h
  have l := (k hx).tendsto
  rw [e] at l
  rw [ContinuousWithinAt,show (if x 0 ∈ rationals then popcorn (x 1) else 0) = 0 by simp [e]]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
  · intro y; dsimp only; split <;> first | exact (heightRange _).1 | exact le_rfl
  intro y; dsimp only; split <;> first | exact le_rfl | exact (heightRange _).1
abbrev RationalPopcornSurface := exercise_10_2_9_a -- 107:91-98 The second-coordinate height squeezes the entire surface to zero at irrational ordinates.

def p122_l33 (x : X (Fin 2)) := x 0*x 1/(x 0^2+x 1^2)
abbrev SaddleRatio := p122_l33 -- 122:31-39 Use real division with value zero at the origin.

theorem exercise_10_4_10 (x : X (Fin 2)) :
    Osc univ SaddleRatio x = if x = 0 then 1 else 0 := by
  split
  · rename_i h; subst x
    have bd (y : X (Fin 2)) : -(1/2) ≤ SaddleRatio y ∧ SaddleRatio y ≤ 1/2 := by
      by_cases z : y 0^2+y 1^2 = 0
      · norm_num [SaddleRatio,p122_l33,z]
      have d : 0 < y 0^2+y 1^2 := lt_of_le_of_ne (by positivity) (Ne.symm z)
      rw [SaddleRatio,p122_l33,le_div_iff₀ d,div_le_iff₀ d]
      constructor <;> nlinarith [sq_nonneg (y 0-y 1),sq_nonneg (y 0+y 1)]
    apply le_antisymm
    · refine iInf_le_of_le 1 (iInf_le_of_le zero_lt_one (ediam_image_le_iff.mpr ?_))
      intro y _ z _
      rw [edist_dist,Real.dist_eq,← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_le]; constructor <;> linarith [bd y,bd z]
    refine le_iInf fun r => le_iInf fun d => ?_
    let a : X (Fin 2) := ![r/2,r/2]
    let b : X (Fin 2) := ![r/2,-(r/2)]
    have k : a ∈ ball 0 r ∩ univ ∧ b ∈ ball 0 r ∩ univ := by
      simp only [a,b,mem_inter_iff,mem_univ,and_true,mem_ball,dist_pi_lt_iff d,Fin.forall_fin_two]
      simp [Real.dist_eq,abs_of_pos d] <;> linarith
    have e := edist_le_ediam_of_mem (mem_image_of_mem SaddleRatio k.1)
      (mem_image_of_mem SaddleRatio k.2)
    have l : SaddleRatio a = 1/2 := by
      simp [SaddleRatio,p122_l33,a]; field_simp; ring
    have m : SaddleRatio b = -(1/2) := by
      simp [SaddleRatio,p122_l33,b]; field_simp; ring
    norm_num [edist_dist,Real.dist_eq,l,m] at e
    simpa [Spread,p117_l10] using! e
  rename_i h
  apply (proposition_10_4_1 (mem_univ x)).mp
  apply ContinuousWithinAt.div (by fun_prop) (by fun_prop)
  intro z
  apply h
  funext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
abbrev RatioOscillation := exercise_10_4_10 -- 122:31-39 The two diagonals attain opposite half heights in each ball centered at zero; elsewhere the ratio is continuous.

theorem exercise_10_4_11 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Osc (Icc 0 1) popcorn x = ENNReal.ofReal (popcorn x) := by
  let s := Icc (0:ℝ) 1
  have k := popcornLimit (S := s) x
  haveI : (punct s x).NeBot := by
    have w := clusterMono Ioo_subset_Icc_self (clusterIoo zero_lt_one hx)
    simpa [Cluster,AccPt,punct,nhdsWithin,sdiff_eq,inf_assoc,inf_left_comm,inf_comm] using w
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    obtain ⟨ε,_,l,u⟩ := ENNReal.lt_iff_exists_real_btwn.mp hb
    have d : popcorn x < ε := ENNReal.ofReal_lt_ofReal_iff
      (ENNReal.ofReal_pos.mp (bot_le.trans_lt l)) |>.mp l
    have v : ∀ᶠ y in 𝓝[s] x, popcorn y < ε := by
      have z := k.eventually (gt_mem_nhds ((heightRange x).1.trans_lt d))
      obtain ⟨a,p,q⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp z
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds p] with y hy ya
      by_cases e : y = x
      · rwa [e]
      exact q ⟨ya,hy,e⟩
    obtain ⟨r,p,q⟩ := Metric.mem_nhdsWithin_iff.mp v
    refine iInf_le_of_le r (iInf_le_of_le p (le_trans (ediam_image_le_iff.mpr ?_) u.le))
    intro a ha b hb
    rw [edist_dist,Real.dist_eq]
    apply ENNReal.ofReal_le_ofReal
    have a' : popcorn a < ε := q ha
    have b' : popcorn b < ε := q hb
    rw [abs_le]; constructor <;> linarith [(heightRange a).1,(heightRange b).1]
  refine le_iInf fun r => le_iInf fun d => ?_
  have e : Tendsto (fun y => edist (popcorn x) (popcorn y)) (punct s x)
      (𝓝 (edist (popcorn x) 0)) := tendsto_const_nhds.edist k
  rw [edist_dist,Real.dist_eq,sub_zero,abs_of_nonneg (heightRange x).1] at e
  apply le_of_tendsto e
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x d)]
    with y hy h
  exact edist_le_ediam_of_mem (mem_image_of_mem popcorn ⟨mem_ball_self d,hx⟩)
    (mem_image_of_mem popcorn ⟨h,hy.1⟩)
abbrev HeightOscillation := @exercise_10_4_11 -- 122:40-49 On the closed unit interval, including one-sided endpoints, oscillation equals the height at the center.

end Lebl.BasicAnalysis2.Chapter10
