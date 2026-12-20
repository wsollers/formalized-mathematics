import Trench.IntroductionToRealAnalysis.Chapter07.DenseLevels

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 Set Filter MeasureTheory Real
open Lebl.BasicAnalysis1.Chapter03 (rationals)
open Lebl.BasicAnalysis1.Chapter05 (Has area RI continuousBridge p188_l43)
open scoped Classical Topology Matrix

variable {ι : Type} [Fintype ι]

lemma uniformKind (x : X ι) (V : Set (X ι)) (h : V ∈ 𝓝 x) :
    (∃ y ∈ V, ∀ i, y i ∈ rationals) ∧ (∃ y ∈ V, ∀ i, y i ∉ rationals) := by
  obtain ⟨ε,e,s⟩ := Metric.mem_nhds_iff.mp h
  have chooseOne (i : ι) := bothKinds (show x i-ε/2 < x i+ε/2 by linarith)
  have inside (y : X ι) (k : ∀ i, y i ∈ Icc (x i-ε/2) (x i+ε/2)) : y ∈ V := by
    apply s
    apply (dist_pi_lt_iff e).mpr
    intro i; rw [Real.dist_eq,abs_lt]; constructor <;> linarith [(k i).1,(k i).2]
  choose y hy p using fun i => (chooseOne i).1
  choose z hz q using fun i => (chooseOne i).2
  exact ⟨⟨y,inside y hy,p⟩,z,inside z hz,q⟩

-- The extreme continuous branches can be approached in each open
-- neighborhood. Intermediate branches need only stay between them.
lemma envelopes (f l u A B : X ι → ℝ)
    (cl : Continuous l) (cu : Continuous u) (ca : Continuous A) (cb : Continuous B)
    (h : ∀ x ∈ cube ι, l x ≤ f x ∧ f x ≤ u x)
    (w : ∀ x ∈ cube ι, (l x = A x ∧ u x = B x) ∨ (l x = B x ∧ u x = A x))
    (p : ∀ x, (∀ i, x i ∈ rationals) → f x = A x)
    (q : ∀ x, (∀ i, x i ∉ rationals) → f x = B x) :
    lower (cube ι) f = ∫ x in cube ι, l x ∧ upper (cube ι) f = ∫ x in cube ι, u x := by
  let s := cube ι
  have c : IsCompact s := isCompact_Icc
  have Lr := theorem_10_1_15 c cl.continuousOn
  have Ur := theorem_10_1_15 c cu.continuousOn
  have b : Limited s f := by
    obtain ⟨m,_,i⟩ := Lr.2.1
    obtain ⟨M,_,j⟩ := Ur.2.1
    exact boundedRange (m := -m) (M := M) (fun x hx =>
      ⟨(abs_le.mp (i x hx)).1.trans (h x hx).1,(h x hx).2.trans (abs_le.mp (j x hx)).2⟩)
  have D (P : Grid ι) : L s f P ≤ (∫ x in s, l x) ∧ (∫ x in s, u x) ≤ U s f P := by
    have v : ∀ᵐ x ∂volume.restrict s, step s P f sInf x ≤ l x ∧ u x ≤ step s P f sSup x := by
      filter_upwards [ae_restrict_mem c.measurableSet,ae_restrict_of_ae (offWalls P),
        ae_restrict_of_ae (avoids (boxNull (0:X ι) 1))] with x hx hw hz
      have n : s ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp
        (by rw [← self_sdiff_frontier]; exact ⟨hx,hz⟩)
      have N : cell s P x ∈ 𝓝 x := by
        filter_upwards [hw,n] with y hy iy
        unfold cell; rw [← hy]; exact inCell P iy
      have branch (g : X ι → ℝ) (d : Continuous g)
          (k : ∀ V ∈ 𝓝 x, ∃ y ∈ V, f y = g y) :
          step s P f sInf x ≤ g x ∧ g x ≤ step s P f sSup x := by
        have bd := bounds b (show cell s P x ⊆ s from fun _ h => h.1)
        constructor <;> by_contra! e
        · obtain ⟨y,⟨i,j⟩,r⟩ := k _ (inter_mem N (d.continuousAt (gt_mem_nhds e)))
          exact (not_lt_of_ge ((csInf_le bd.1 (mem_image_of_mem f i)).trans r.le)) j
        obtain ⟨y,⟨i,j⟩,r⟩ := k _ (inter_mem N (d.continuousAt (lt_mem_nhds e)))
        exact (not_lt_of_ge (r.ge.trans (le_csSup bd.2 (mem_image_of_mem f i)))) j
      have α := branch A ca (by
        intro V hV; obtain ⟨y,i,j⟩ := (uniformKind x V hV).1; exact ⟨y,i,p _ j⟩)
      have β := branch B cb (by
        intro V hV; obtain ⟨y,i,j⟩ := (uniformKind x V hV).2; exact ⟨y,i,q _ j⟩)
      rcases w x hx with r|r <;> rw [r.1,r.2] <;> exact ⟨by tauto,by tauto⟩
    unfold L U
    rw [← (sumStep c P f sInf).2,← (sumStep c P f sSup).2]
    exact ⟨integral_mono_ae (sumStep c P f sInf).1 (integrable Lr) (v.mono fun _ h => h.1),
      integral_mono_ae (integrable Ur) (sumStep c P f sSup).1 (v.mono fun _ h => h.2)⟩
  constructor
  · refine le_antisymm (csSup_le (range_nonempty _) ?_) ?_
    · rintro _ ⟨P,rfl⟩; exact (D P).1
    rw [← bridge Lr]
    apply csSup_le (range_nonempty _)
    rintro _ ⟨P,rfl⟩
    apply le_trans _ (bracket c b P).1
    apply Finset.sum_le_sum; intro d _
    by_cases e : (Block s P d).Nonempty
    · apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
      apply le_csInf (e.image f)
      rintro _ ⟨x,hx,rfl⟩
      exact (csInf_le (bounds Lr.2.1 (show Block s P d ⊆ s from fun _ z => z.1)).1
        (mem_image_of_mem l hx)).trans (h x hx.1).1
    simp [not_nonempty_iff_eq_empty.mp e]
  refine le_antisymm ?_ (le_csInf (range_nonempty _) ?_)
  · rw [← bridge Ur]
    change upper s f ≤ lower s u
    rw [Ur.2.2]
    apply le_csInf (range_nonempty _)
    rintro _ ⟨P,rfl⟩
    apply (bracket c b P).2.2.trans
    apply Finset.sum_le_sum; intro d _
    by_cases e : (Block s P d).Nonempty
    · apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
      apply csSup_le (e.image f)
      rintro _ ⟨x,hx,rfl⟩
      exact (h x hx.1).2.trans (le_csSup (bounds Ur.2.1 (show Block s P d ⊆ s from fun _ z => z.1)).2
        (mem_image_of_mem u hx))
    simp [not_nonempty_iff_eq_empty.mp e]
  rintro _ ⟨P,rfl⟩; exact (D P).2

def lowSlope (x : ℝ) := min (2*x) 1
def highSlope (x : ℝ) := max (2*x) 1

lemma slopeAreas : Has lowSlope 0 1 (3/4) ∧ Has highSlope 0 1 (5/4) := by
  have p : (0:ℝ) ≤ 1/2 := by norm_num
  have q : (1:ℝ)/2 ≤ 1 := by norm_num
  have a := p188_l43 (affine p 2 0).1 (g := lowSlope)
    (fun x hx => by rw [lowSlope,min_eq_left (by linarith [hx.2]),add_zero])
  have b := p188_l43 (constant q 1).1 (g := lowSlope)
    (fun x hx => by rw [lowSlope,min_eq_right (by linarith [hx.1])])
  have c := p188_l43 (constant p 1).1 (g := highSlope)
    (fun x hx => by rw [highSlope,max_eq_right (by linarith [hx.2])])
  have d := p188_l43 (affine q 2 0).1 (g := highSlope)
    (fun x hx => by rw [highSlope,max_eq_left (by linarith [hx.1]),add_zero])
  constructor
  · convert a.join b using 1; rw [(affine p 2 0).2,(constant q 1).2]; norm_num
  convert c.join d using 1; rw [(constant p 1).2,(affine q 2 0).2]; norm_num

lemma slopeLine {g : ℝ → ℝ} {v : ℝ} (c : Continuous g) (h : Has g 0 1 v) :
    (∫ x in Icc (0:ℝ) 1, g x) = v := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← continuousBridge zero_le_one c.continuousOn,h.2]

lemma switchedBounds {x y : ℝ} (h : 0 ≤ y) :
    lowSlope x*y ≤ switched x y ∧ switched x y ≤ highSlope x*y := by
  unfold switched lowSlope highSlope
  split
  · exact ⟨mul_le_mul_of_nonneg_right (min_le_left _ _) h,
      mul_le_mul_of_nonneg_right (le_max_left _ _) h⟩
  simpa using And.intro (mul_le_mul_of_nonneg_right (min_le_right (2*x) 1) h)
    (mul_le_mul_of_nonneg_right (le_max_right (2*x) 1) h)

lemma switchPair {g : ℝ → ℝ} {v : ℝ} (c : Continuous g) (h : Has g 0 1 v) :
    (∫ x in cube (Fin 2), g (x 0)*x 1) = v/2 := by
  have z := pairIntegral 0 1 0 1 g id
  have eq : planeBox 0 1 0 1 = cube (Fin 2) := by
    ext x; simp [cube,planeBox,Pi.le_def,Fin.forall_fin_two]
  rw [eq,slopeLine c h] at z
  refine z.trans ?_
  simp only [id_eq]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,integral_id]; ring

theorem exercise_7_2_7_a :
    let F := fun x : Plane => switched (x 0) (x 1)
    lower (cube (Fin 2)) F = 3/8 ∧ upper (cube (Fin 2)) F = 5/8 ∧ ¬Riemann (cube (Fin 2)) F := by
  intro F
  have z := envelopes F (fun x => lowSlope (x 0)*x 1) (fun x => highSlope (x 0)*x 1)
    (fun x => 2*x 0*x 1) (fun x => x 1) (by unfold lowSlope; fun_prop)
    (by unfold highSlope; fun_prop) (by fun_prop) (by fun_prop)
    (fun x hx => switchedBounds (hx.1 1)) (by
      intro x _; unfold lowSlope highSlope
      rcases le_total (2*x 0) 1 with l|l
      · simp [min_eq_left l,max_eq_right l]
      simp [min_eq_right l,max_eq_left l])
    (fun _ h => if_pos (h 1)) (fun _ h => if_neg (h 1))
  rw [switchPair (by unfold lowSlope; fun_prop) slopeAreas.1,
    switchPair (by unfold highSlope; fun_prop) slopeAreas.2] at z
  exact ⟨z.1.trans (by norm_num),z.2.trans (by norm_num),fun h => by linarith [h.2.2,z.1,z.2]⟩

lemma switchLine {x : ℝ} :
    let f := fun y : Line => switched x (y 0)
    lower (cube (Fin 1)) f = lowSlope x/2 ∧ upper (cube (Fin 1)) f = highSlope x/2 := by
  intro f
  have z := envelopes f (fun y => lowSlope x*y 0) (fun y => highSlope x*y 0)
    (fun y => 2*x*y 0) (fun y => y 0) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun y hy => switchedBounds (hy.1 0)) (by
      intro y _; unfold lowSlope highSlope
      rcases le_total (2*x) 1 with l|l
      · simp [min_eq_left l,max_eq_right l]
      simp [min_eq_right l,max_eq_left l])
    (fun _ h => if_pos (h 0)) (fun _ h => if_neg (h 0))
  have v (c : ℝ) : (∫ y in cube (Fin 1), c*y 0) = c/2 := by
    have h := coordinate (a := (0:Line)) (b := 1) zero_le_one 0 id (1/2) (by
      simp [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,integral_id])
    rw [integral_const_mul]
    simp [id_eq,BoxVolume,p091_l17] at h
    rw [cube,h]; ring
  rwa [v,v] at z

theorem example_7_2_3 :
    twice 0 1 (fun _ => 0) (fun _ => 1) (fun y x => switched x y) (1/2) ∧
    ¬Riemann (cube (Fin 2)) (fun x => switched (x 0) (x 1)) ∧
    ¬ ∃ v, twice 0 1 (fun _ => 0) (fun _ => 1) switched v := by
  refine ⟨rows id (fun y _ => switchAcross y) ?_,exercise_7_2_7_a.2.2,?_⟩
  · convert! affine zero_le_one 1 0 using 1 <;> simp [id] <;> rfl
  rintro ⟨_,h,_⟩
  have r := (p091_l07 zero_le_one (switched 0)).2.2.1.mpr (h 0 ⟨le_rfl,zero_le_one⟩)
  have e := (switchLine (x := 0)).1.symm.trans (r.2.2.trans (switchLine (x := 0)).2)
  norm_num [lowSlope,highSlope] at e

theorem exercise_7_2_7_b :
    Has (fun x => lower (cube (Fin 1)) (fun y => switched x (y 0))) 0 1 (3/8) ∧
    Has (fun x => upper (cube (Fin 1)) (fun y => switched x (y 0))) 0 1 (5/8) := by
  have half {g : ℝ → ℝ} {v : ℝ} (c : Continuous g) (h : Has g 0 1 v) :
      Has (fun x => g x/2) 0 1 (v/2) := by
    refine ⟨Lebl.BasicAnalysis1.Chapter05.lemma_5_2_7 zero_le_one (by fun_prop),?_⟩
    rw [continuousBridge zero_le_one (by fun_prop),intervalIntegral.integral_div,
      ← continuousBridge zero_le_one c.continuousOn,h.2]
  simp_rw [switchLine.1,switchLine.2]
  constructor
  · convert half (by unfold lowSlope; fun_prop) slopeAreas.1 using 1; norm_num
  convert half (by unfold highSlope; fun_prop) slopeAreas.2 using 1; norm_num

lemma switchTriple {g : ℝ → ℝ} {v : ℝ} (c : Continuous g) (h : Has g 0 1 v) :
    (∫ x in cube (Fin 3), g (x 0)*(x 1+x 2)) = v := by
  have l := boxProduct (0:X (Fin 3)) 1 ![g,id,fun _ => 1]
  have r := boxProduct (0:X (Fin 3)) 1 ![g,fun _ => 1,id]
  have a : (∫ x in Icc (0:ℝ) 1, x) = 1/2 := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,integral_id]; ring
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.succ_zero_eq_one,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Pi.zero_apply,Pi.one_apply,mul_one,one_mul,id_eq,slopeLine c h,
    setIntegral_const,smul_eq_mul,volume_real_Icc_of_le zero_le_one,sub_zero,
    a] at l r
  simp_rw [mul_add]
  erw [cube,integral_add,l,r]
  · ring
  all_goals apply ContinuousOn.integrableOn_compact isCompact_Icc; fun_prop

theorem exercise_7_2_8_a :
    let f := fun x : X (Fin 3) => switched (x 0) (x 1)+switched (x 0) (x 2)
    lower (cube (Fin 3)) f = 3/4 ∧ upper (cube (Fin 3)) f = 5/4 := by
  intro f
  have z := envelopes f (fun x => lowSlope (x 0)*(x 1+x 2))
    (fun x => highSlope (x 0)*(x 1+x 2)) (fun x => 2*x 0*(x 1+x 2)) (fun x => x 1+x 2)
    (by unfold lowSlope; fun_prop) (by unfold highSlope; fun_prop) (by fun_prop) (by fun_prop)
    (by
      intro x hx
      have s := switchedBounds (x := x 0) (y := x 1) (hx.1 1)
      have t := switchedBounds (x := x 0) (y := x 2) (hx.1 2)
      rw [mul_add,mul_add]
      exact ⟨add_le_add s.1 t.1,add_le_add s.2 t.2⟩)
    (by
      intro x _; unfold lowSlope highSlope
      rcases le_total (2*x 0) 1 with l|l
      · simp [min_eq_left l,max_eq_right l]
      simp [min_eq_right l,max_eq_left l])
    (fun _ h => by simp only [f,switched,if_pos (h 1),if_pos (h 2),mul_add]) (fun _ h => by simp only [f,switched,if_neg (h 1),if_neg (h 2)])
  rwa [switchTriple (by unfold lowSlope; fun_prop) slopeAreas.1,
    switchTriple (by unfold highSlope; fun_prop) slopeAreas.2] at z

lemma fixedShift (z : ℝ) : Continuous (fun x => switched x z) := by
  unfold switched; by_cases h : z ∈ rationals <;> simp [h] <;> fun_prop

lemma shiftedIntegral {g : ℝ → ℝ} {v : ℝ} (z : ℝ) (c : Continuous g) (h : Has g 0 1 v) :
    (∫ x in cube (Fin 2), g (x 0)*x 1+switched (x 0) z) = v/2+z := by
  have k := fixedShift z
  rw [integral_add,switchPair c h]
  · have w := coordinate (a := (0:Plane)) (b := 1) zero_le_one 0 (fun x => switched x z) z
      (by simpa using slopeLine k (switchAcross z))
    simpa [cube,BoxVolume,p091_l17] using congrArg (v/2 + ·) w
  · apply ContinuousOn.integrableOn_compact isCompact_Icc; fun_prop
  exact (k.comp (continuous_apply 0)).continuousOn.integrableOn_compact isCompact_Icc

theorem exercise_7_2_8_b (z : ℝ) :
    let f := fun x : Plane => switched (x 0) (x 1)+switched (x 0) z
    lower (cube (Fin 2)) f = z+3/8 ∧ upper (cube (Fin 2)) f = z+5/8 := by
  intro f
  have k : Continuous (fun x : Plane => switched (x 0) z) := (fixedShift z).comp (continuous_apply 0)
  have w := envelopes f (fun x => lowSlope (x 0)*x 1+switched (x 0) z)
    (fun x => highSlope (x 0)*x 1+switched (x 0) z)
    (fun x => 2*x 0*x 1+switched (x 0) z) (fun x => x 1+switched (x 0) z)
    (Continuous.add (by unfold lowSlope; fun_prop) k) (Continuous.add (by unfold highSlope; fun_prop) k)
    (Continuous.add (by fun_prop) k) (Continuous.add (by fun_prop) k)
    (by
      intro x hx
      have d := switchedBounds (x := x 0) (y := x 1) (hx.1 1)
      exact ⟨add_le_add_left d.1 _,add_le_add_left d.2 _⟩)
    (by
      intro x _; unfold lowSlope highSlope
      rcases le_total (2*x 0) 1 with l|l
      · simp [min_eq_left l,max_eq_right l]
      simp [min_eq_right l,max_eq_left l])
    (fun _ h => by simp only [f,switched,if_pos (h 1)]) (fun _ h => by simp only [f,switched,if_neg (h 1)])
  rw [shiftedIntegral z (by unfold lowSlope; fun_prop) slopeAreas.1,
    shiftedIntegral z (by unfold highSlope; fun_prop) slopeAreas.2] at w
  exact ⟨w.1.trans (by ring),w.2.trans (by ring)⟩

theorem answer_7_2_8_b_counterexample :
    let f := fun x : Plane => switched (x 0) (x 1)+switched (x 0) 1
    lower (cube (Fin 2)) f ≠ 3/4*(1+1/2) ∧ upper (cube (Fin 2)) f ≠ 5/4*(1+1/2) := by
  intro f; rw [(exercise_7_2_8_b 1).1,(exercise_7_2_8_b 1).2]; norm_num

abbrev SimultaneousRationalSwitch := @exercise_7_2_8_a -- 492:20-42
abbrev FixedParameterAddsItsMean := @exercise_7_2_8_b -- 492:43-50
abbrev FrozenCoordinateAnswerFails := @answer_7_2_8_b_counterexample -- 575:36-45
abbrev TwoDenseSlopes := @exercise_7_2_7_a -- 491:73-492:7
abbrev EnvelopesInReverseOrder := @exercise_7_2_7_b -- 492:8-19
abbrev OnlyOneOrderExists := @example_7_2_3 -- 476:112-477:19
end Trench.IntroductionToRealAnalysis.Chapter07
