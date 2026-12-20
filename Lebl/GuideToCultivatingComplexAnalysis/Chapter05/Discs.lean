import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Argument

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Filter Metric Complex Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology
variable {f g : ℂ → ℂ} {p q : ℂ} {U V : Set ℂ} {r : ℝ} {k : ℕ}

lemma circleData (h : 0 < r) (s : closedBall p r ⊆ U) :
    let A := roundChain h (sphere_subset_closedBall.trans s)
    UnitCycle A ∧ NullIn A U ∧ Filled A = ball p r := by
  intro A
  have b : trace A = sphere p r := roundTrace _ _
  have W (z) := exercise_4_1_6 (z := z) h (sphere_subset_closedBall.trans s)
  refine ⟨⟨roundCycle _ _,fun z hz => ?_⟩,fun z hz =>
    (W z).2 (fun j => hz (s j)),?_⟩
  · rw [b,mem_sphere] at hz
    rcases lt_or_gt_of_ne hz with l|l
    · exact .inr ((W z).1 l)
    exact .inl ((W z).2 (not_le.mpr l))
  ext z
  constructor
  · intro i
    have n := i.1
    rw [b,mem_sphere] at n
    exact lt_of_le_of_ne (le_of_not_gt fun j =>
      zero_ne_one (((W z).2 (not_le.mpr j)).symm.trans i.2)) n
  intro i
  exact ⟨by rw [b,mem_sphere]; exact (mem_ball.mp i).ne,(W z).1 i⟩

lemma discRouche (o : IsOpen U) (h : 0 < r) (s : closedBall p r ⊆ U)
    (d : Holomorphic f U) (e : Holomorphic g U)
    (b : ∀ z ∈ sphere p r, ‖f z-g z‖ < ‖f z‖+‖g z‖) :
    count f (ball p r) = count g (ball p r) := by
  obtain ⟨a,n,t⟩ := circleData h s
  rw [← t]
  exact corollary_5_4_3 o a n d e (by rwa [roundTrace])

lemma strictDisc (o : IsOpen U) (h : 0 < r) (s : closedBall p r ⊆ U)
    (d : Holomorphic f U) (e : Holomorphic g U)
    (b : ∀ z ∈ sphere p r, ‖f z-g z‖ < ‖f z‖) :
    count f (ball p r) = count g (ball p r) :=
  discRouche o h s d e fun z hz => (b z hz).trans_le (le_add_of_nonneg_right (norm_nonneg _))

lemma discSupport (o : IsOpen U) (h : 0 < r) (s : closedBall p r ⊆ U)
    (d : Holomorphic f U) (b : ∀ z ∈ sphere p r, f z ≠ 0) :
    (ball p r \ Good f).Finite ∧
    (∀ z, z ∈ support f (ball p r) ↔ z ∈ ball p r ∧ f z = 0) ∧
    (∀ z ∈ support f (ball p r), 0 < multiplicity f z) := by
  obtain ⟨a,n,t⟩ := circleData h s
  have i := goodTrace o d (A := roundChain h (sphere_subset_closedBall.trans s))
    (by rwa [roundTrace])
  have m := goodMeromorphic (withoutPoles o d)
  have B := exercise_5_4_1 a.1 n (withoutPoles o d) i
  rw [filledDefects a i,t] at B
  have H (z) : z ∈ support f (ball p r) ↔ z ∈ ball p r ∧ f z = 0 := by
    rw [memSupport B]
    exact ⟨fun u => ⟨u.1,by_contra fun j => u.2 ⟨analytic o d z
      (s (ball_subset_closedBall u.1)),j⟩⟩,fun u => ⟨u.1,fun j => j.2 u.2⟩⟩
  refine ⟨B,H,fun z hz => ?_⟩
  obtain ⟨l,v⟩ := (H z).mp hz
  have C : z ∈ core (roundChain h (sphere_subset_closedBall.trans s)) := by
    rw [← t] at l
    exact fun j => zero_ne_one (j.2.symm.trans l.2)
  have j := s (ball_subset_closedBall l)
  obtain ⟨k,y⟩ := isolatedOrder (analytic o d z j) v
    ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (m _ j)).mp (noFlatCore a.1 n m i C))
  rw [p136_l56_zero y]
  exact_mod_cast y.1

lemma countOnly (h : p ∈ V) (a : ∀ z ∈ V, AnalyticAt ℂ f z)
    (v : ZeroOfOrder f p k) (w : ∀ z ∈ V, f z = 0 → z = p) : count f V = k := by
  have e : V \ Good f = {p} := by
    ext z
    exact ⟨fun u => w z u.1 (by_contra fun t => u.2 ⟨a _ u.1,t⟩),
      fun u => by obtain rfl : z = p := u; exact ⟨h,fun b => b.2 (zeroValue v)⟩⟩
  have m : support f V = {p} := by unfold support; simp [e]
  rw [count,m,Finset.sum_singleton,p136_l56_zero v]

lemma countNone (a : ∀ z ∈ V, AnalyticAt ℂ f z) (m : ∀ z ∈ V, f z ≠ 0) :
    count f V = 0 := by
  have e : V \ Good f = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => hz.2 ⟨a z hz.1,m z hz.1⟩
  simp [count,support,e]

lemma countExists (a : ∀ z ∈ V, AnalyticAt ℂ f z) (m : count f V ≠ 0) :
    ∃ z ∈ V, f z = 0 := by
  by_contra! b
  exact m (countNone a b)

lemma countOne (o : IsOpen U) (h : 0 < r) (s : closedBall p r ⊆ U)
    (d : Holomorphic f U) (b : ∀ z ∈ sphere p r, f z ≠ 0) (m : count f (ball p r) = 1) :
    ∃! z, z ∈ ball p r ∧ f z = 0 := by
  classical
  obtain ⟨_,e,c⟩ := discSupport o h s d b
  obtain ⟨z,u,v⟩ := countExists (fun _ hz => analytic o d _ (s (ball_subset_closedBall hz)))
    (m ▸ one_ne_zero : count f (ball p r) ≠ 0)
  refine ⟨z,⟨u,v⟩,fun w hw => ?_⟩
  by_contra j
  have q := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({z,w} : Finset ℂ) ⊆ support f (ball p r) from by
      intro x hx; simp at hx; rcases hx with rfl|rfl
      · exact (e _).mpr ⟨u,v⟩
      · exact (e _).mpr hw) (fun i hi _ => (c i hi).le)
  rw [Finset.sum_insert (by simp [Ne.symm j]),Finset.sum_singleton] at q
  unfold count at m
  have := c z ((e z).mpr ⟨u,v⟩)
  have := c w ((e w).mpr hw)
  omega

lemma powerCount (h : 0 < r) (b : 0 < k) :
    count (fun z => (z-p)^k) (ball p r) = k :=
  countOnly (mem_ball_self h) (fun _ _ => (analyticAt_id.sub analyticAt_const).pow _)
    ⟨b,(analyticAt_id.sub analyticAt_const).pow _,analyticOrderAt_centeredMonomial⟩
    fun z _ e => sub_eq_zero.mp (by_contra fun j => pow_ne_zero k j e)

lemma originPower (h : 0 < r) (b : 0 < k) :
    count (fun z => z^k) (ball 0 r) = k := by simpa using powerCount (p := 0) h b

theorem p138_l18 (o : IsOpen U) {A : List (ℤ × Track U)} (a : UnitCycle A)
    (n : NullIn A U) (d : Holomorphic f U) (t : ∀ z ∈ trace A, f z ≠ 0)
    (i : p ∈ Filled A) (v : SimpleZero f p) (b : ∀ z ∈ Filled A, f z = 0 → z = p) :
    τ⁻¹ * Along A (fun z => z*(deriv f z/f z)) = p := by
  have s : Filled A ⊆ U := fun z hz => by_contra fun j => zero_ne_one ((n z j).symm.trans hz.2)
  have e : Filled A \ Good f = {p} := by
    ext z
    exact ⟨fun u => b z u.1 (by_contra fun j => u.2 ⟨analytic o d _ (s u.1),j⟩),
      fun u => by obtain rfl : z = p := u; exact ⟨i,fun k => k.2 (zeroValue v)⟩⟩
  simpa [support,e,p136_l56_zero v] using p138_l08 o a n d t 1
abbrev ExtractSingleRoot := @p138_l18

theorem p145_l43 (o : IsOpen U) (h : 0 < r) (s : closedBall p r ⊆ U)
    (d : Holomorphic f U) {δ : ℝ} (m : ∀ z ∈ sphere p r, δ ≤ ‖f z-f p‖) :
    ball (f p) δ ⊆ f '' ball p r := by
  intro w hw
  rw [mem_ball,dist_eq_norm] at hw
  let F := fun z => f z-f p
  have D : Holomorphic F U := fun z hz => (d z hz).sub_const _
  have B (z) (hz : z ∈ sphere p r) : F z ≠ 0 :=
    norm_pos_iff.mp (((norm_nonneg _).trans_lt hw).trans_le (m z hz))
  obtain ⟨_,j,c⟩ := discSupport o h s D B
  have P : 0 < count F (ball p r) :=
    Finset.sum_pos c ⟨p,(j p).mpr ⟨mem_ball_self h,sub_self _⟩⟩
  have L := strictDisc o h s D (g := fun z => f z-w) (fun z hz => (d z hz).sub_const _)
    (fun z hz => by
      rw [show F z-(f z-w) = w-f p by unfold F; ring]
      exact hw.trans_le (m z hz))
  rw [L] at P
  obtain ⟨z,hz,e⟩ := countExists (fun z hz =>
    (analytic o d z (s (ball_subset_closedBall hz))).sub analyticAt_const) P.ne'
  exact ⟨z,hz,sub_eq_zero.mp e⟩
abbrev QuantitativeOpenDisc := @p145_l43

theorem exercise_5_4_12 (o : IsOpen U) (s : closedBall (0:ℂ) 1 ⊆ U)
    (d : Holomorphic f U) (m : ∀ z ∈ sphere (0:ℂ) 1, 1 ≤ ‖f z‖)
    (hp : p ∈ ball (0:ℂ) 1) (v : ‖f p‖ < 1) :
    ball (0:ℂ) 1 ⊆ f '' ball (0:ℂ) 1 := by
  have C (w : ℂ) (h : ‖w‖ < 1) : count f (ball 0 1) =
      count (fun z => f z-w) (ball 0 1) :=
    strictDisc o one_pos s d (fun z hz => (d z hz).sub_const _)
      (fun z hz => by simpa using h.trans_le (m z hz))
  have D : Holomorphic (fun z => f z-f p) U := fun z hz => (d z hz).sub_const _
  obtain ⟨_,j,c⟩ := discSupport o one_pos s D (fun z hz =>
    sub_ne_zero.mpr fun e => v.not_ge (e ▸ m z hz))
  have P : 0 < count (fun z => f z - f p) (ball 0 1) :=
    Finset.sum_pos c ⟨p,(j p).mpr ⟨hp,sub_self _⟩⟩
  intro w hw
  rw [← C _ v,C w (mem_ball_zero_iff.mp hw)] at P
  obtain ⟨z,hz,e⟩ := countExists (fun z hz =>
    (analytic o d z (s (ball_subset_closedBall hz))).sub analyticAt_const) P.ne'
  exact ⟨z,hz,sub_eq_zero.mp e⟩
abbrev BoundaryBarrierCoversDisc := @exercise_5_4_12

theorem exercise_5_4_13 (o : IsOpen U) (s : closedBall (0:ℂ) 1 ⊆ U)
    (d : Holomorphic f U) (m : MapsTo f (closedBall 0 1) (ball 0 1)) :
    ∃! z, z ∈ ball (0:ℂ) 1 ∧ f z = z := by
  have b (z) (hz : z ∈ sphere (0:ℂ) 1) : ‖f z‖ < ‖z‖ := by
    rw [show ‖z‖ = 1 by simpa [mem_sphere] using hz]
    exact mem_ball_zero_iff.mp (m (sphere_subset_closedBall hz))
  have D : Holomorphic (fun z => z-f z) U := fun z hz => differentiableAt_fun_id.sub (d z hz)
  have E := strictDisc o one_pos s (f := id) (fun _ _ => differentiableAt_id) D
    (fun z hz => by simpa using b z hz)
  have v : count id (ball (0:ℂ) 1) = 1 := by simpa [id_def] using! originPower one_pos one_pos
  simpa only [sub_eq_zero,eq_comm] using countOne o one_pos s D
    (fun z hz => sub_ne_zero.mpr fun e => (b z hz).ne (congrArg norm e.symm)) (E.symm.trans v)
abbrev UniqueDiscFixedPoint := @exercise_5_4_13

theorem exercise_5_4_11 (o : IsOpen U) (s : closedBall (0:ℂ) 1 ⊆ U)
    (d : Holomorphic f U) (n : ∀ z ∈ ball (0:ℂ) 1, f z ≠ 0) :
    ∃ z ∈ sphere (0:ℂ) 1, 1 ≤ ‖f z-z‖ := by
  by_contra! h
  have e := strictDisc o one_pos s (f := id) (fun _ _ => differentiableAt_id) d (by
    intro z hz
    rw [id_eq,norm_sub_rev,show ‖z‖ = 1 by simpa [mem_sphere] using hz]
    exact h z hz)
  have v : count id (ball (0:ℂ) 1) = 1 := by simpa [id_def] using! originPower one_pos one_pos
  rw [v,countNone (fun z hz => analytic o d z (s (ball_subset_closedBall hz))) n] at e
  exact one_ne_zero e
abbrev ZeroFreeDistanceFromIdentity := @exercise_5_4_11

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
