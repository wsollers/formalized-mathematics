import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Traces
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Inverse

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Filter Metric Complex Chapter02 InnerProductSpace
open scoped Topology ComplexConjugate
variable {u v : ℂ → ℝ} {U : Set ℂ} {z w t : ℂ}

private lemma safeCay (h : 0 ≤ t.im) : t+I ≠ 0 := by
  intro e
  have := congrArg im e
  simp at this
  linarith

private lemma caySide (h : 0 < t.im) : cay t ∈ ball (0:ℂ) 1 :=
  mem_ball_zero_iff.mpr (p035_l15.1.mapsTo h)

private lemma cayEdge (h : t.im = 0) : ‖cay t‖ = 1 := by
  have e : ‖t-I‖ = ‖t+I‖ := by
    rw [← norm_conj (t-I),map_sub,conj_eq_iff_im.mpr h,conj_I,sub_neg_eq_add]
  rw [cay,norm_div,e,div_self (norm_ne_zero_iff.mpr (safeCay h.ge))]

private lemma cayClosed (h : 0 ≤ t.im) : cay t ∈ closedBall (0:ℂ) 1 := by
  rcases h.eq_or_lt with j|j
  · exact mem_closedBall_zero_iff.mpr (cayEdge j.symm).le
  exact ball_subset_closedBall (caySide j)

private lemma cayAnalytic (h : t+I ≠ 0) : AnalyticAt ℂ cay t := by
  unfold cay
  exact (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) h

private lemma turn (hw : ‖w‖ = 1) :
    w * cay (conj t) = (conj (w * cay t))⁻¹ := by
  have l : (conj w)⁻¹ = w := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_comm,Complex.mul_conj',hw]; simp
  simp [cay,map_div₀,sub_neg_eq_add,← sub_eq_add_neg,mul_inv_rev,l,mul_comm]

private def across (u : ℂ → ℝ) (z : ℂ) :=
  if ‖z‖ ≤ 1 then u z else -u (conj z)⁻¹

theorem exercise_7_3_7 (o : IsOpen U) (s : MapsTo (fun z => (conj z)⁻¹) U U)
    (k : ContinuousOn u (U ∩ closedBall 0 1)) (h : Harmonic u (U ∩ ball 0 1))
    (e : EqOn u 0 (U ∩ sphere 0 1)) :
    ∃ g, Harmonic g U ∧ EqOn g u (U ∩ closedBall 0 1) := by
  refine ⟨across u,fun z hz => ?_,fun _ hw => if_pos (mem_closedBall_zero_iff.mp hw.2)⟩
  by_cases b : ‖z‖ < 1
  · apply (harmonicAt_congr_nhds _).mp (h z ⟨hz,mem_ball_zero_iff.mpr b⟩)
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds b)] with x hx
    exact (if_pos hx.le).symm
  have nz : z ≠ 0 := by rintro rfl; simp at b
  obtain ⟨w,hw,j⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ w ≠ z := by
    by_cases a : 1 = z
    · exact ⟨-1,by simp,by rw [← a]; norm_num⟩
    exact ⟨1,norm_one,a⟩
  let F := fun t => w*cay t
  let G := fun x : ℂ => I*(w+x)/(w-x)
  have inv (x : ℂ) (l : w ≠ x) : G x+I ≠ 0 ∧ F (G x) = x := by
    have a : w ≠ 0 := norm_pos_iff.mp (hw.symm ▸ one_pos)
    have m := sub_ne_zero.mpr l
    have y : G x+I = 2*I*w/(w-x) := by unfold G; field_simp; ring
    have r : G x+I ≠ 0 := by rw [y]; exact div_ne_zero (by simp [a]) m
    refine ⟨r,?_⟩
    unfold F cay
    rw [← mul_div_assoc,div_eq_iff r]
    unfold G
    field_simp; ring
  let V : Set ℂ := {t | t+I ≠ 0 ∧ t-I ≠ 0 ∧ F t ∈ U}
  have D (t) (ht : t ∈ V) : AnalyticAt ℂ F t :=
    analyticAt_const.mul (cayAnalytic ht.1)
  have O : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact inter_mem ((continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds ht.1)) (inter_mem
        ((continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
          (isOpen_compl_singleton.mem_nhds ht.2.1))
        ((D t ht).continuousAt.preimage_mem_nhds (o.mem_nhds ht.2.2)))
  have S : MapsTo conj V V := by
    intro t ht
    refine ⟨by simpa using (show conj (t-I) ≠ 0 by intro h; exact ht.2.1 (by simpa [sub_eq_add_neg] using congrArg conj h)),
      by simpa [sub_eq_add_neg] using (show conj (t+I) ≠ 0 by intro h; exact ht.1 (by simpa [sub_eq_add_neg] using congrArg conj h)),?_⟩
    rw [show F (conj t) = _ from turn hw]
    exact s ht.2.2
  have a (t) : ‖F t‖ = ‖cay t‖ := by simp [F,norm_mul,hw]
  have L (t) (ht : 0 < t.im) : F t ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,a]; exact mem_ball_zero_iff.mp (caySide ht)
  have J (t) (ht : t.im = 0) : F t ∈ sphere (0:ℂ) 1 := by
    simpa [mem_sphere,a] using cayEdge ht
  have H := theorem_7_3_3 (u := u ∘ F) O S
    (k.comp (fun t ht => (D _ ht.1).continuousAt.continuousWithinAt)
      (fun t ht => ⟨ht.1.2.2,mem_closedBall_zero_iff.mpr (by
        rw [a]; exact mem_closedBall_zero_iff.mp (cayClosed ht.2))⟩))
    (fun t ht => pullAt (h _ ⟨ht.1.2.2,L t ht.2⟩) (D _ ht.1))
    (fun t ht b => e ⟨ht.2.2,J t b⟩)
  have m : G z ∈ V := by
    refine ⟨(inv z j).1,fun n => nz ?_,(inv z j).2.symm ▸ hz⟩
    rw [← (inv z j).2]; simp [F,cay,n]
  have Y : AnalyticAt ℂ G z := by
    unfold G
    exact (analyticAt_const.mul (analyticAt_const.add analyticAt_id)).div
      (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr j)
  apply (harmonicAt_congr_nhds _).mp (pullAt (H.1 _ m) Y)
  filter_upwards [isOpen_compl_singleton.eventually_mem (Ne.symm j)] with x hx
  have l := inv x (Ne.symm (show x ≠ w from hx))
  have side : ‖x‖ ≤ 1 ↔ 0 ≤ (G x).im := by
    constructor
    · intro b
      by_contra n
      have t := (Chapter01.p024_l38 (-(G x))).mpr (by simpa using lt_of_not_ge n)
      rw [show -G x-I = -(G x+I) by ring,show -G x+I = -(G x-I) by ring,
        norm_neg,norm_neg] at t
      have y : 1 < ‖F (G x)‖ := by
        rw [a,cay,norm_div,lt_div_iff₀ (norm_pos_iff.mpr l.1),one_mul]; exact t
      exact y.not_ge (l.2.symm ▸ b)
    · intro b
      have y := mem_closedBall_zero_iff.mp (cayClosed b)
      rwa [← a,l.2] at y
  simp only [Function.comp_apply,OddMirror,p186_l18,across,side,
    show F (conj (G x)) = _ from turn hw,l.2]
  simp only [show w * cay (G x) = x from l.2]
abbrev CircleReflection := @exercise_7_3_7

theorem exercise_7_3_10_b {S : Set ℂ} (s : S.Finite) (r : S ⊆ sphere 0 1)
    (k : ContinuousOn u (closedBall 0 1 \ S)) (l : ContinuousOn v (closedBall 0 1 \ S))
    (h : Harmonic u (ball 0 1)) (g : Harmonic v (ball 0 1))
    (e : EqOn u v (sphere 0 1 \ S)) {M : ℝ}
    (b : ∀ z ∈ ball (0:ℂ) 1, |u z-v z| ≤ M) : EqOn u v (closedBall 0 1 \ S) := by
  let T := {t : ℂ | t.im = 0 ∧ cay t ∈ S}
  have y : T.Finite := by
    apply Set.Finite.of_injOn (f := cay) (fun t ht => ht.2) _ s
    intro x hx z hz E
    unfold cay at E
    have j := (div_eq_div_iff (safeCay hx.1.ge) (safeCay hz.1.ge)).mp E
    apply mul_right_cancel₀ (show (2:ℂ)*I ≠ 0 by simp)
    linear_combination j
  have m : MapsTo cay ({z | 0 ≤ z.im} \ T) (closedBall 0 1 \ S) := by
    intro x hx
    refine ⟨cayClosed hx.1,fun a => ?_⟩
    rcases (show 0 ≤ x.im from hx.1).eq_or_lt with j|j
    · exact hx.2 ⟨j.symm,a⟩
    exact (mem_ball.mp (caySide j)).ne (mem_sphere.mp (r a))
  have c : ContinuousOn cay ({z | 0 ≤ z.im} \ T) :=
    fun x hx => (cayAnalytic (safeCay hx.1)).continuousAt.continuousWithinAt
  have E := exercise_7_3_10_a y (fun _ ht => ht.1) (k.comp c m) (l.comp c m)
    (fun x hx => pullAt (h _ (caySide hx)) (cayAnalytic (safeCay (le_of_lt hx))))
    (fun x hx => pullAt (g _ (caySide hx)) (cayAnalytic (safeCay (le_of_lt hx))))
    (fun x hx j => e ⟨by simpa [mem_sphere] using cayEdge j,fun a => hx ⟨j,a⟩⟩)
    (fun x hx => b _ (caySide hx))
  intro z hz
  rcases (mem_closedBall.mp hz.1).eq_or_lt with j|j
  · exact e ⟨mem_sphere.mpr j,hz.2⟩
  obtain ⟨x,hx,rfl⟩ := p035_l15.1.surjOn (show z ∈ disc by simpa [disc] using j)
  have a : 0 < x.im := hx
  exact E ⟨a.le,fun t => a.ne' t.1⟩
abbrev FiniteTraceDiscUniqueness := @exercise_7_3_10_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
