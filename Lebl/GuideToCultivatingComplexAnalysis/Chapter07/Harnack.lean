import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Means
import Mathlib.Topology.Connected.Clopen

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex InnerProductSpace
open Real (circleAverage)
open scoped Topology
variable {U K : Set ℂ} {p z w : ℂ} {u : ℂ → ℝ} {R r : ℝ}

def positiveClass (U : Set ℂ) (u : ℂ → ℝ) := Harmonic u U ∧ ∀ z ∈ U, 0 ≤ u z

theorem p180_l19 (hw : z ∈ ball p R) (hs : w ∈ sphere p R) :
    (R-‖z-p‖)/(R+‖z-p‖) ≤ poissonKernel p z w ∧
      poissonKernel p z w ≤ (R+‖z-p‖)/(R-‖z-p‖) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact ⟨le_re_herglotzRieszKernel hs hw,re_herglotzRieszKernel_le hs hw⟩
abbrev KernelBounds := @p180_l19

lemma innerHarnack (a : 0 < R) (m : z ∈ ball p R) (h : positiveClass (closedBall p R) u) :
    (R-‖z-p‖)/(R+‖z-p‖)*u p ≤ u z ∧ u z ≤ (R+‖z-p‖)/(R-‖z-p‖)*u p := by
  have k := h.1.contDiffOn.continuousOn.mono sphere_subset_closedBall
  have i := ((kernelCont m).smul k).circleIntegrable a.le
  have e : circleAverage u p R = u p :=
    HarmonicOnNhd.circleAverage_eq (h.1.mono (show closedBall p |R| ⊆ closedBall p R by rw [abs_of_pos a]))
  have g (b : ℝ) : circleAverage (b • u) p R = b * u p := by rw [Real.circleAverage_smul,e]; rfl
  rw [← h.1.circleAverage_poissonKernel_smul m,← g,← g]
  constructor
  · apply Real.circleAverage_mono ((k.const_smul _).circleIntegrable a.le) i
    intro w hw; rw [abs_of_pos a] at hw
    exact mul_le_mul_of_nonneg_right (p180_l19 m hw).1 (h.2 _ (sphere_subset_closedBall hw))
  · apply Real.circleAverage_mono i ((k.const_smul _).circleIntegrable a.le)
    intro w hw; rw [abs_of_pos a] at hw
    exact mul_le_mul_of_nonneg_right (p180_l19 m hw).2 (h.2 _ (sphere_subset_closedBall hw))

theorem theorem_7_2_7 (h : positiveClass (ball p R) u) (a : 0 < r) (b : r < R)
    (m : z ∈ closedBall p r) :
    (R-r)/(R+r)*u p ≤ u z ∧ u z ≤ (R+r)/(R-r)*u p := by
  have j : ‖z-p‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using m
  have l : ‖z-p‖ < R := j.trans_lt b
  have g : 0 < R := a.trans b
  have t : ∀ᶠ s in 𝓝[<] R, (s-‖z-p‖)/(s+‖z-p‖)*u p ≤ u z ∧
      u z ≤ (s+‖z-p‖)/(s-‖z-p‖)*u p := by
    filter_upwards [Ioo_mem_nhdsLT l] with s hs
    have e := closedBall_subset_ball (x := p) hs.2
    exact innerHarnack ((norm_nonneg _).trans_lt hs.1)
      (mem_ball.mpr (by rw [dist_eq_norm]; exact hs.1))
      ⟨h.1.mono e,fun _ hw => h.2 _ (e hw)⟩
  have d := sub_pos.mpr l
  have k : 0 < R + ‖z-p‖ := by positivity
  have n := h.2 p (mem_ball_self g)
  have T : Tendsto (fun x : ℝ => x) (𝓝[<] R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  have y : Tendsto (fun s => (s-‖z-p‖)/(s+‖z-p‖)*u p) (𝓝[<] R)
      (𝓝 ((R-‖z-p‖)/(R+‖z-p‖)*u p)) :=
    ((T.sub_const _).div (T.add_const _) k.ne').mul_const _
  have x : Tendsto (fun s => (s+‖z-p‖)/(s-‖z-p‖)*u p) (𝓝[<] R)
      (𝓝 ((R+‖z-p‖)/(R-‖z-p‖)*u p)) :=
    ((T.add_const _).div (T.sub_const _) d.ne').mul_const _
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ n) (le_of_tendsto y (t.mono fun _ h => h.1))
    rw [div_le_div_iff₀ (by positivity) k]; nlinarith
  · refine le_trans (ge_of_tendsto x (t.mono fun _ h => h.2)) (mul_le_mul_of_nonneg_right ?_ n)
    rw [div_le_div_iff₀ d (sub_pos.mpr b)]; nlinarith
abbrev HarnackDisc := @theorem_7_2_7

def extremal (z : ℂ) := ((1+z)/(1-z)).re

theorem p180_l49 : positiveClass (ball 0 1) extremal ∧ extremal 0 = 1 ∧
    ∀ r : ℝ, extremal r = (1+r)/(1-r) ∧ extremal (-r) = (1-r)/(1+r) := by
  have n (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : 1-z ≠ 0 := by
    rw [sub_ne_zero]; rintro rfl; simp [mem_ball] at hz
  refine ⟨⟨(p166_l60 isOpen_ball (F := fun z => (1+z)/(1-z)) (fun z hz =>
    ((differentiableAt_const _).add differentiableAt_id).div
      ((differentiableAt_const _).sub differentiableAt_id) (n z hz))).1,?_⟩,by simp [extremal],?_⟩
  · intro z hz
    have m : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have l := le_re_herglotzRieszKernel (show (1:ℂ) ∈ sphere 0 1 by simp [mem_sphere]) hz
    simpa [extremal] using (div_nonneg (sub_nonneg.mpr (by simpa using m.le :
      ‖z-(0:ℂ)‖ ≤ 1)) (by positivity)).trans l
  · intro r
    simp [extremal,← ofReal_one,← ofReal_add,← ofReal_sub,← ofReal_div,← ofReal_neg,sub_eq_add_neg]
abbrev SharpPoissonExtremizer := p180_l49

theorem p181_l25 (a : 0 < r) (s : ball p (2*r) ⊆ U) (m : z ∈ ball p r)
    (h : positiveClass U u) : u p ≤ 3*u z ∧ u z ≤ 3*u p := by
  have l := theorem_7_2_7 (p := p) (R := 2*r)
    (u := u) ⟨h.1.mono s,fun _ hw => h.2 _ (s hw)⟩ a (by linarith) (ball_subset_closedBall m)
  rw [show (2*r-r)/(2*r+r) = 1/3 by field_simp; ring,
    show (2*r+r)/(2*r-r) = 3 by field_simp; ring] at l
  exact ⟨by linarith [l.1],l.2⟩
abbrev HalfDiscComparison := @p181_l25

def link (U : Set ℂ) (x y : ℂ) (C : ℝ) :=
  ∀ u, positiveClass U u → u x ≤ C*u y ∧ u y ≤ C*u x

lemma chain {x y z : ℂ} {A B : ℝ} (a : 0 < A) (b : 0 < B)
    (h : link U x y A) (g : link U y z B) : link U x z (A*B) := by
  intro u hu
  obtain ⟨l,r⟩ := h u hu
  obtain ⟨i,j⟩ := g u hu
  rw [mul_assoc,mul_right_comm A B (u x),mul_comm (A*u x) B]
  exact ⟨l.trans (mul_le_mul_of_nonneg_left i a.le),j.trans (mul_le_mul_of_nonneg_left r b.le)⟩

lemma localLink (o : IsOpen U) (hp : p ∈ U) : ∀ᶠ y in 𝓝 p, link U p y 3 := by
  obtain ⟨r,d,s⟩ := Metric.isOpen_iff.mp o p hp
  filter_upwards [ball_mem_nhds p (half_pos d)] with y hy
  exact fun _ h => p181_l25 (half_pos d) (by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]) hy h

def comparison (U K : Set ℂ) (C : ℝ) :=
  ∀ u, positiveClass U u → ∀ x ∈ K, ∀ y ∈ K, u x ≤ C*u y

theorem corollary_7_2_8 (o : IsOpen U) (c : IsConnected U) (s : K ⊆ U) (k : IsCompact K) :
    ∃ C > 0, comparison U K C := by
  obtain ⟨p,hp⟩ := c.nonempty
  have l (x) (hx : x ∈ U) : ∃ C > 0, link U p x C := by
    apply c.isPreconnected.induction₂ (fun x y => ∃ C > 0, link U x y C) _ _ _ hp hx
    · exact fun z hz => ((localLink o hz).filter_mono nhdsWithin_le_nhds).mono
        fun _ g => ⟨3,by norm_num,g⟩
    · rintro _ _ _ _ _ _ ⟨A,a,f⟩ ⟨B,b,g⟩; exact ⟨_,mul_pos a b,chain a b f g⟩
    · rintro _ _ _ _ ⟨A,a,f⟩; exact ⟨A,a,fun _ h => (f _ h).symm⟩
  let W := fun C : ℝ => interior {x | x ∈ U ∧ link U p x C}
  have mono : Monotone W := by
    intro A B le
    apply interior_mono
    rintro x ⟨hx,e⟩
    exact ⟨hx,fun u h => ⟨(e u h).1.trans (mul_le_mul_of_nonneg_right le (h.2 _ hx)),
      (e u h).2.trans (mul_le_mul_of_nonneg_right le (h.2 _ hp))⟩⟩
  obtain ⟨B,b⟩ := k.elim_directed_cover W (fun _ => isOpen_interior)
    (fun x hx => by
      obtain ⟨A,a,e⟩ := l x (s hx)
      apply mem_iUnion.mpr
      refine ⟨A*3,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [o.eventually_mem (s hx),localLink o (s hx)] with y hy g
      exact ⟨hy,chain a (by norm_num) e g⟩) mono.directed_le
  let C := max B 1
  have a : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have t (z) (hz : z ∈ K) : link U p z C :=
    (show z ∈ {y | y ∈ U ∧ link U p y C} from interior_subset (mono (le_max_left B 1) (b hz))).2
  refine ⟨C*C,mul_pos a a,fun u h x hx y hy => ?_⟩
  rw [mul_assoc]
  exact ((t x hx u h).2).trans (mul_le_mul_of_nonneg_left (t y hy u h).1 a.le)
abbrev CompactHarnack := @corollary_7_2_8

theorem exercise_7_2_19 : ∃ U K, IsOpen U ∧ ¬ IsConnected U ∧ K ⊆ U ∧ IsCompact K ∧
    ∀ C > 0, ¬ comparison U K C := by
  let U := {z : ℂ | z.re ≠ 0}
  let f := fun z : ℂ => if 0 < z.re then (1:ℝ) else 0
  have o : IsOpen U := isOpen_ne_fun continuous_re continuous_const
  have n : positiveClass U f := by
    refine ⟨fun z hz => ?_,fun z _ => by unfold f; split <;> norm_num⟩
    rcases lt_or_gt_of_ne (show z.re ≠ 0 from hz) with l | l
    · apply (harmonicAt_congr_nhds _).mp (hc (U := univ) 0 z trivial)
      filter_upwards [continuous_re.continuousAt.eventually (gt_mem_nhds l)] with w hw
      simp [f,hw.not_gt]
    · apply (harmonicAt_congr_nhds _).mp (hc (U := univ) 1 z trivial)
      filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds l)] with w hw
      simp [f,hw]
  have s : ({1,-1} : Set ℂ) ⊆ U := by simp [U,insert_subset_iff]
  have t (C : ℝ) : ¬ comparison U {1,-1} C := fun e => by
    have j := e f n 1 (by simp) (-1) (by simp)
    norm_num [f] at j
  refine ⟨U,{1,-1},o,?_,s,((finite_singleton _).insert _).isCompact,fun C _ => t C⟩
  intro c
  obtain ⟨C,_,e⟩ := corollary_7_2_8 o c s ((finite_singleton _).insert _).isCompact
  exact t C e
abbrev DisconnectedComparisonFailure := exercise_7_2_19

theorem exercise_7_2_20 (M : ℝ) (a : 0 < M) :
    ∃ u, Harmonic u (ball 0 1) ∧ u 0 = 1 ∧ M ≤ u (1/2) :=
  ⟨(fun _ => 1) + (2*M) • re,(hc 1).add ((p169_l48.1.mono (subset_univ _)).const_smul),
    by simp,by simp [div_re]; linarith⟩
abbrev SignedComparisonFailure := exercise_7_2_20

theorem exercise_7_2_22 {A B p R r x : ℝ} (a : 0 < r) (b : r < R)
    (h : ∀ y ∈ Icc (p-R) (p+R), 0 ≤ A*y+B) (m : |x-p| ≤ r) :
    (1-r/R)*(A*p+B) ≤ A*x+B ∧ A*x+B ≤ (1+r/R)*(A*p+B) ∧
    (∀ y ∈ Icc (p-R) (p+R), 0 ≤ y-p+R) ∧
    (p-r-p+R = (1-r/R)*R) ∧ (p+r-p+R = (1+r/R)*R) := by
  have d := a.trans b
  have l := h (p-R) ⟨le_rfl,by linarith⟩
  have u := h (p+R) ⟨by linarith,le_rfl⟩
  have j : |A| * R ≤ A*p+B := by
    rcases le_total 0 A with t | t
    · rw [abs_of_nonneg t]; linarith
    · rw [abs_of_nonpos t]; linarith
  have k := (mul_le_mul_of_nonneg_left m (abs_nonneg A)).trans
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ d).mpr j) a.le)
  rw [← abs_mul,abs_le] at k
  rw [show (A*p+B)/R*r = r/R*(A*p+B) by ring] at k
  refine ⟨by linarith [k.1],by linarith [k.2],fun y hy => by linarith [hy.1],?_,?_⟩ <;> field_simp <;> ring
abbrev SharpAffineHarnack := @exercise_7_2_22

theorem exercise_7_2_23 {C : ℝ → ℝ}
    (h : ∀ r : ℝ, 0 < r → r < 1 → comparison (ball 0 1) (closedBall 0 r) (C r)) :
    Tendsto C (𝓝[<] 1) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  have a : 0 < 1/(|M|+1) := by positivity
  filter_upwards [Ioo_mem_nhdsLT (show max 0 (1-1/(|M|+1)) < 1 by
    rw [max_lt_iff]; constructor <;> linarith)] with r hr
  obtain ⟨m,j⟩ := max_lt_iff.mp hr.1
  have t := h r m hr.2 extremal p180_l49.1 (r:ℂ)
    (by simp [mem_closedBall,abs_of_pos m]) 0 (mem_closedBall_self m.le)
  rw [p180_l49.2.1,mul_one,(p180_l49.2.2 r).1] at t
  apply le_trans _ t
  rw [le_div_iff₀ (sub_pos.mpr hr.2)]
  have x := (lt_div_iff₀ (by positivity : 0 < |M|+1)).mp (show 1-r < 1/(|M|+1) by linarith)
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) (sub_nonneg.mpr hr.2.le)]
abbrev ConstantsBlowUp := @exercise_7_2_23

theorem exercise_7_2_24 (h : positiveClass univ u) (z : ℂ) : u z = u 0 := by
  let r := ‖z‖+1
  have a : 0 < r := by unfold r; positivity
  have l (R : ℝ) (b : r < R) : R*|u z-u 0| ≤ r*(u z+u 0) := by
    obtain ⟨x,y⟩ := theorem_7_2_7 (u := u) (p := 0) (R := R)
      ⟨h.1.mono (subset_univ _),fun _ _ => h.2 _ trivial⟩ a b
      (show z ∈ closedBall 0 r by simp [mem_closedBall,r])
    have d := a.trans b
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at x
    rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr b)] at y
    rcases le_total (u z) (u 0) with v | v
    · rw [abs_of_nonpos (sub_nonpos.mpr v)]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr v)]; linarith
  by_contra n
  have b := abs_pos.mpr (sub_ne_zero.mpr n)
  obtain ⟨R,d⟩ := exists_gt (max r (r*(u z+u 0)/|u z-u 0|))
  exact (l R (max_lt_iff.mp d).1).not_gt ((div_lt_iff₀ b).mp (max_lt_iff.mp d).2)
abbrev LiouvilleByHarnack := @exercise_7_2_24

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
