import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.HolomorphicHull

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Metric Filter Set
open scoped Topology

def triangle := {z ∈ UnitPolydisc 2 | ‖z 1‖ < ‖z 0‖}

private def punctured := regularSet (UnitPolydisc 2) (fun z => z 0)

private lemma punctured_convex : p098_l96 punctured := by
  apply exercise_2_6_7 (exercise_2_6_5 ⟨isOpen_ball,isConnected_ball one_pos⟩
    (convex_ball _ _)) (by fun_prop)
  intro e
  have x : (![1/2,0] : Space 2) ∈ UnitPolydisc 2 := by
    apply p013_l32.mpr; intro i; fin_cases i <;> norm_num
  have bad := e x
  norm_num at bad

private def blowDown (z : Space 2) : Space 2 := ![z 0,z 0 * z 1]
private def ratio (z : Space 2) : Space 2 := ![z 0,z 1 / z 0]

private lemma blow_diff : Differentiable ℂ blowDown := by
  apply differentiable_pi.mpr; intro i; fin_cases i <;> simp [blowDown] <;> fun_prop

private lemma blow_maps : MapsTo blowDown punctured triangle := by
  intro z hz
  have l := mul_lt_of_lt_one_right (norm_pos_iff.mpr hz.2) (p013_l32.mp hz.1 1)
  have m := p013_l32.mp hz.1 0
  refine ⟨p013_l32.mpr fun i => ?_,by simpa [blowDown,norm_mul] using l⟩
  fin_cases i
  · exact m
  · simpa [blowDown,norm_mul] using l.trans m

private lemma first_ne {z : Space 2} (hz : z ∈ triangle) : z 0 ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt hz.2)

private lemma ratio_maps : MapsTo ratio triangle punctured := by
  intro z hz
  have h := first_ne hz
  refine ⟨p013_l32.mpr fun i => ?_,h⟩
  fin_cases i
  · exact p013_l32.mp hz.1 0
  · simpa [ratio,norm_div,div_lt_one (norm_pos_iff.mpr h)] using hz.2

private lemma ratio_left : LeftInvOn blowDown ratio triangle := by
  intro z hz; funext i; fin_cases i <;>
    simp [blowDown,ratio,mul_div_cancel₀ _ (first_ne hz)]

private lemma triangle_domain : Chapter00.p006_l08 triangle := by
  have e : triangle = blowDown '' punctured := Subset.antisymm
    (fun x hx => ⟨ratio x,ratio_maps hx,ratio_left hx⟩) (image_subset_iff.mpr blow_maps)
  refine ⟨isOpen_ball.inter (isOpen_lt (continuous_apply _).norm (continuous_apply _).norm),?_⟩
  rw [e]
  exact punctured_convex.1.2.image _ blow_diff.continuous.continuousOn

private lemma ratio_diff : DifferentiableOn ℂ ratio triangle := by
  apply differentiableOn_pi.mpr
  intro i
  fin_cases i
  · simp [ratio]; fun_prop
  · simp only [ratio,div_eq_mul_inv]
    have first : DifferentiableOn ℂ (fun z : Space 2 => z 0) triangle := by fun_prop
    exact DifferentiableOn.mul (by fun_prop) (first.inv fun _ hx => first_ne hx)

-- The reverse identity also holds. In §4.4 we will need both
-- identities to transport Dolbeault cohomology.
lemma triangle_coordinates :
    let V := regularSet (UnitPolydisc 2) (fun z => z 0)
    Chapter00.p006_l08 V ∧ ∃ F G, definition_1_4_1 triangle V F G := by
  refine ⟨punctured_convex.1,ratio,blowDown,(map_iff triangle_domain.1).mpr ratio_diff,
    (map_iff punctured_convex.1.1).mpr blow_diff.differentiableOn,
    ratio_maps,blow_maps,ratio_left,?_⟩
  intro z hz
  have nonzero : z 0 ≠ 0 := hz.2
  funext i
  fin_cases i <;> simp [ratio,blowDown,mul_div_cancel_left₀ _ nonzero]

theorem exercise_2_6_10_a : p098_l96 triangle :=
  transport_hull triangle_domain punctured_convex ratio_diff blow_diff.differentiableOn
    ratio_maps blow_maps ratio_left
abbrev TriangleHolomorphicConvexity := exercise_2_6_10_a

private lemma triangle_hol : definition_2_1_1 triangle := by
  refine ⟨triangle_domain,fun W V h x hx => ?_⟩
  have b : x ∈ UnitPolydisc 2 :=
    (exercise_2_1_7 ⟨isOpen_ball,isConnected_ball one_pos⟩ (convex_ball _ _)).2 W V
      (h.enlarge (fun _ hz => hz.1)) hx
  have ne := barrier h (g := fun z => z 0) (by fun_prop) (by fun_prop)
    (fun _ hz => first_ne hz) x hx
  refine ⟨b,?_⟩
  by_contra! le
  let c := x 1 / x 0
  have large : 1 ≤ ‖c‖ := by rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr ne),one_mul]; exact le
  have nz (y) (hy : y ∈ triangle) : y 1 - c * y 0 ≠ 0 := by
    intro e
    have t := hy.2
    rw [sub_eq_zero.mp e,norm_mul] at t
    exact t.not_ge (le_mul_of_one_le_left (norm_nonneg _) large)
  exact barrier h (g := fun z => z 1 - c * z 0) (by fun_prop) (by fun_prop)
    nz x hx (by simp [c,ne])

private def strip (r : ℝ) := {z ∈ UnitPolydisc 2 | ‖z 1‖ < r}

private lemma strip_domain {r : ℝ} (hr : 0 < r) : Chapter00.p006_l08 (strip r) := by
  have c : Convex ℝ (strip r) := by
    intro x hx y hy a b ha hb hab
    refine ⟨convex_ball _ _ hx.1 hy.1 ha hb hab,mem_ball_zero_iff.mp ?_⟩
    exact convex_ball _ _ (mem_ball_zero_iff.mpr hx.2) (mem_ball_zero_iff.mpr hy.2) ha hb hab
  exact ⟨isOpen_ball.inter (isOpen_lt (continuous_apply _).norm continuous_const),
    c.isConnected ⟨0,mem_ball_self one_pos,by simpa using hr⟩⟩

private def scaleSecond (a : ℂ) (z : Space 2) : Space 2 := ![z 0,a * z 1]

private lemma scale_diff (a : ℂ) : Differentiable ℂ (scaleSecond a) := by
  apply differentiable_pi.mpr; intro i; fin_cases i <;> simp [scaleSecond] <;> fun_prop

-- The outer arm has to move out as the target radius in w grows.
-- No one fixed figure contained in the thickening fills the bidisc.
private lemma fill_strip {U : Set (Space 2)} (s : triangle ⊆ U)
    {b : ℝ} (hb : b ∈ Ioo 0 1) (core : ball (0 : Space 2) b ⊆ U)
    {f : Space 2 → ℂ} (d : DifferentiableOn ℂ f U) (r : ℝ) (hr : r ∈ Ioo 0 1) :
    ∃ g, DifferentiableOn ℂ g (strip r) ∧ g =ᶠ[𝓝 0] f ∧
      ∀ z ∈ strip r, r < ‖z 0‖ → g z = f z := by
  let H := p049_l09 ({0} : Set (Fin 2)) r b
  let T := scaleSecond (r : ℂ)
  let S := scaleSecond (r : ℂ)⁻¹
  have small (z) (hz : z ∈ UnitPolydisc 2) : ‖T z 1‖ < r := by
    simp only [T,scaleSecond,Matrix.cons_val_one,Matrix.cons_val_zero,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg hr.1.le]
    exact mul_lt_of_lt_one_right hr.1 (p013_l32.mp hz 1)
  have maps : MapsTo T H U := by
    intro z hz
    have t := small z hz.1
    by_cases a : r < ‖z 0‖
    · apply s
      refine ⟨p013_l32.mpr fun i => ?_,t.trans a⟩
      fin_cases i
      · exact p013_l32.mp hz.1 0
      · exact t.trans hr.2
    have h := hz.2.resolve_left (fun q => a (q 0 rfl))
    by_cases l : b ≤ ‖z 0‖
    · have u : ‖T z 1‖ < b := by
        change ‖(r : ℂ) * z 1‖ < b
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans_lt (h 1 (by decide))
      apply s
      refine ⟨p013_l32.mpr fun i => ?_,u.trans_le l⟩
      fin_cases i
      · exact p013_l32.mp hz.1 0
      · exact t.trans hr.2
    · apply core
      rw [mem_ball_zero_iff,pi_norm_lt_iff hb.1]
      intro i; fin_cases i
      · exact lt_of_not_ge l
      · change ‖(r : ℂ) * z 1‖ < b
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.1.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans_lt (h 1 (by decide))
  obtain ⟨_,F,dF,e⟩ := theorem_2_1_4 {0} r b hr hb
    (d.comp (scale_diff _).differentiableOn maps)
  have inv (z) : T (S z) = z := by
    have ne : (r:ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
    funext i; fin_cases i <;> simp [S,T,scaleSecond,ne]
  have m : MapsTo S (strip r) (UnitPolydisc 2) := by
    intro z hz
    apply p013_l32.mpr
    intro i
    fin_cases i
    · exact p013_l32.mp hz.1 0
    · change ‖(r : ℂ)⁻¹ * z 1‖ < 1
      rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hr.1.le,
        inv_mul_lt_iff₀ hr.1,mul_one]
      exact hz.2
  have val (z) (hz : S z ∈ H) : (F ∘ S) z = f z :=
    (e hz).trans (congrArg f (inv z))
  refine ⟨F ∘ S,dF.comp (scale_diff _).differentiableOn m,?_,
    fun z hz t => val z ⟨m hz,.inl fun i hi => by rw [show i = 0 from hi]; exact t⟩⟩
  have c : Continuous S := (scale_diff _).continuous
  filter_upwards [c.continuousAt.preimage_mem_nhds
    (isOpen_ball.mem_nhds (show S 0 ∈ ball (0 : Space 2) b by
      simp [S,scaleSecond,mem_ball,hb.1,show (![0,0] : Space 2) = 0 by
        funext i; fin_cases i <;> rfl]))] with z hz
  have t := (pi_norm_lt_iff hb.1).mp (mem_ball_zero_iff.mp hz)
  exact val z ⟨p013_l32.mpr fun i => (t i).trans hb.2,.inr fun i _ => t i⟩

private lemma triangle_extension {ε : ℝ} (hε : ε ∈ Ioo 0 1)
    {f : Space 2 → ℂ} (df : DifferentiableOn ℂ f (triangle ∪ p014_l09 0 ε)) :
    p048_l32 (triangle ∪ p014_l09 0 ε) (UnitPolydisc 2) f := by
  let B := p014_l09 (0 : Space 2) ε
  have eq : B = (euclid 2) ⁻¹' ball 0 ε := by
    ext z; simp [B,p014_l09,mem_ball,norm_euclid]
  have o : IsOpen B := by rw [eq]; exact isOpen_ball.preimage (euclid 2).continuous
  have zero : (0 : Space 2) ∈ B := by rw [eq]; simp [hε.1]
  have sub : B ⊆ UnitPolydisc 2 := by
    intro z hz
    rw [eq] at hz
    exact p013_l32.mpr fun i => (PiLp.norm_apply_le (euclid 2 z) i).trans_lt
      ((mem_ball_zero_iff.mp hz).trans hε.2)
  obtain ⟨b,hb,u⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds zero)
  choose F d e l using fill_strip (subset_union_left (s := triangle) (t := B))
    (show min b (1/2) ∈ Ioo (0:ℝ) 1 from ⟨lt_min hb (by norm_num),
      min_lt_of_right_lt (by norm_num)⟩)
    ((ball_subset_ball (min_le_left b (1/2))).trans (u.trans subset_union_right)) df
  have z0 {r : ℝ} (p : 0 < r) : (0 : Space 2) ∈ strip r :=
    ⟨mem_ball_self one_pos,by simpa using p⟩
  have same {r t} (hr : r ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
      EqOn (F r hr) (F t ht) (strip (min r t)) := by
    have q := strip_domain (lt_min hr.1 ht.1)
    exact p025_l23 q
      (of_joint q.1 ((d r hr).mono fun _ hz => ⟨hz.1,(lt_min_iff.mp hz.2).1⟩))
      (of_joint q.1 ((d t ht).mono fun _ hz => ⟨hz.1,(lt_min_iff.mp hz.2).2⟩))
      (z0 (lt_min hr.1 ht.1)) ((e r hr).trans (e t ht).symm)
  choose R lo hi using fun z (hz : z ∈ UnitPolydisc 2) => exists_between (p013_l32.mp hz 1)
  have good z hz : R z hz ∈ Ioo (0:ℝ) 1 := ⟨(norm_nonneg _).trans_lt (lo z hz),hi z hz⟩
  classical
  let G (z : Space 2) := if h : z ∈ UnitPolydisc 2 then F (R z h) (good z h) z else 0
  have agree (r) (hr : r ∈ Ioo (0:ℝ) 1) : EqOn G (F r hr) (strip r) := by
    intro z hz
    unfold G; rw [dif_pos hz.1]
    exact same (good z hz.1) hr ⟨hz.1,lt_min (lo z hz.1) hz.2⟩
  have dg : DifferentiableOn ℂ G (UnitPolydisc 2) := by
    intro z hz
    have m := (strip_domain (good z hz).1).1.mem_nhds
      (show z ∈ strip (R z hz) from ⟨hz,lo z hz⟩)
    exact ((d _ (good z hz) |>.differentiableAt m).congr_of_eventuallyEq
      ((eventually_mem_set.mpr m).mono fun _ hy => agree _ (good z hz) hy)).differentiableWithinAt
  refine ⟨union_subset (fun _ h => h.1) sub,G,dg,?_⟩
  intro z hz
  rcases hz with t|t
  · obtain ⟨r,h₁,h₂⟩ := exists_between t.2
    have hr : r ∈ Ioo (0:ℝ) 1 := ⟨(norm_nonneg _).trans_lt h₁,h₂.trans (p013_l32.mp t.1 0)⟩
    exact (agree r hr ⟨t.1,h₁⟩).trans (l r hr z ⟨t.1,h₁⟩ h₂)
  · have c : IsConnected B := by
      rw [eq]; exact (euclid 2).toHomeomorph.isConnected_preimage.mpr (isConnected_ball hε.1)
    have a : (1/2:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
    apply p025_l23 ⟨o,c⟩ (of_joint o (dg.mono sub)) (of_joint o (df.mono subset_union_right)) zero _ t
    exact Filter.EventuallyEq.trans ((eventually_mem_set.mpr ((strip_domain a.1).1.mem_nhds (z0 a.1))).mono
      fun _ hy => agree _ a hy) (e _ a)

private def axis (t : ℝ) : Space 2 := ![0,(t:ℂ)]

private lemma axis_length (t : ℝ) (ht : 0 ≤ t) : p013_l45 (axis t - 0) = t := by
  simp [axis,p013_l45,Fin.sum_univ_two,abs_of_nonneg ht,Real.sqrt_sq ht]

theorem exercise_2_1_9 {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    definition_2_1_1 triangle ∧ ¬ definition_2_1_1 (triangle ∪ p014_l09 0 ε) ∧
      ∀ f, DifferentiableOn ℂ f (triangle ∪ p014_l09 0 ε) →
        p048_l32 (triangle ∪ p014_l09 0 ε) (UnitPolydisc 2) f := by
  refine ⟨triangle_hol,fun h => ?_,fun _ d => triangle_extension hε d⟩
  have m : axis ε ∈ UnitPolydisc 2 := by
    apply p013_l32.mpr
    intro i; fin_cases i <;> simp [axis,abs_of_pos hε.1,hε.2]
  have sub := (triangle_extension hε (f := fun _ => 0) (differentiableOn_const _)).1
  have p : patch (triangle ∪ p014_l09 0 ε) (UnitPolydisc 2) (triangle ∪ p014_l09 0 ε) := by
    refine ⟨h.1.1,h.1.2.nonempty,subset_inter Subset.rfl sub,⟨isOpen_ball,isConnected_ball one_pos⟩,
      fun _ d => (triangle_extension hε d).2⟩
  rcases h.2 _ _ p m with t|t
  · exact (abs_nonneg ε).not_gt (by simpa [axis] using t.2)
  · exact lt_irrefl ε ((axis_length ε hε.1.le).symm.trans_lt t)
abbrev ThickenTriangle := @exercise_2_1_9

theorem exercise_2_6_10_b {ε : ℝ} (hε : ε ∈ Ioo 0 1) :
    ¬ p098_l96 (triangle ∪ p014_l09 0 ε) := by
  intro h
  obtain ⟨t,et,to'⟩ := exists_between hε.2
  obtain ⟨r,tr,ro⟩ := exists_between to'
  let R : Fin 2 → ℝ := ![r,t]
  have pos (i) : 0 ≤ R i := by
    fin_cases i
    · exact (hε.1.trans (et.trans tr)).le
    · exact (hε.1.trans et).le
  have small (i) : R i < 1 := by
    fin_cases i
    · exact ro
    · exact to'
  let K := {z : Space 2 | ∀ i, ‖z i‖ = R i}
  have k : IsCompact K := by
    rw [show K = Set.pi univ (fun i => sphere (0 : ℂ) (R i)) by
      ext z; simp [K,Set.mem_pi,mem_sphere]]
    exact isCompact_univ_pi fun _ => isCompact_sphere _ _
  have sub : K ⊆ triangle ∪ p014_l09 0 ε := by
    intro z hz
    exact .inl ⟨p013_l32.mpr fun i => (hz i).trans_lt (small i),
      (hz 1).trans_lt (tr.trans_eq (hz 0).symm)⟩
  have b := h.2 K (by rw [p090_l48,k.isClosed.closure_eq]; exact ⟨k,sub⟩)
  have hit : axis ε ∈ triangle ∪ p014_l09 0 ε := by
    apply b.2
    have c : Continuous axis := by
      apply continuous_pi; intro i; fin_cases i <;> simp [axis] <;> fun_prop
    apply mem_closure_of_tendsto (c.continuousWithinAt (x := ε) (s := Iio ε))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hε.1)] with u hu pu
    have a : axis u ∈ triangle ∪ p014_l09 0 ε :=
      .inr ((axis_length u pu.le).trans_lt hu)
    refine ⟨a,fun f df M bd => ?_⟩
    obtain ⟨_,F,dF,e⟩ := triangle_extension hε df
    have m : axis u ∈ definition_2_6_1 (UnitPolydisc 2) K := by
      rw [(exercise_2_6_4 R pos small).1]
      intro i
      fin_cases i
      · exact (show ‖(0:ℂ)‖ ≤ R 0 by simpa using pos 0)
      · simpa [axis,R,abs_of_pos pu] using ((show u < ε from hu).trans et).le
    rw [← e a]
    exact m.2 _ dF M fun y hy => by rw [e (sub hy)]; exact bd y hy
  rcases hit with t|t
  · exact (abs_nonneg ε).not_gt (by simpa [axis] using t.2)
  · exact lt_irrefl ε ((axis_length ε hε.1.le).symm.trans_lt t)
abbrev ThickTriangleHullEscapes := @exercise_2_6_10_b

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
