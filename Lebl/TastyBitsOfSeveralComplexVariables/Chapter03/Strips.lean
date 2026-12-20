import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Traces
import Mathlib.Analysis.Complex.HasPrimitives

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Set Complex Filter Metric MeasureTheory
open scoped Interval Topology

namespace Strips

def box (a b c d : ℝ) : Set ℂ := Icc a b ×ℂ Icc c d

def loop (f : ℂ → ℂ) (a b c d : ℝ) :=
  (∫ x in a..b, f (x + (c:ℂ) * I)) - (∫ x in a..b, f (x + (d:ℂ) * I)) +
    I * ((∫ y in c..d, f ((b:ℂ) + y * I)) - ∫ y in c..d, f ((a:ℂ) + y * I))

variable {a b c d u v : ℝ} {K S : Set ℂ} {f : ℂ → ℂ}

private lemma hor (h : ContinuousOn f K) (r : box a b c d ⊆ K)
    (ab : a ≤ b) (t : ℝ) (ht : t ∈ Icc c d) :
    IntervalIntegrable (fun x : ℝ => f (x + (t:ℂ) * I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ab]
  exact h.comp (by fun_prop) fun x hx => r (by simpa [box,reProdIm] using And.intro hx ht)

private lemma vert (h : ContinuousOn f K) (r : box a b c d ⊆ K)
    (cd : c ≤ d) (t : ℝ) (ht : t ∈ Icc a b) :
    IntervalIntegrable (fun y : ℝ => f ((t:ℂ) + y * I)) volume c d := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le cd]
  exact h.comp (by fun_prop) fun y hy => r (by simpa [box,reProdIm] using And.intro ht hy)

private lemma splitY (h : ContinuousOn f K) (r : box a b c d ⊆ K)
    (ab : a ≤ b) (cu : c ≤ u) (ud : u ≤ d) :
    loop f a b c d = loop f a b c u + loop f a b u d := by
  have e (x : ℝ) (hx : x ∈ Icc a b) := intervalIntegral.integral_add_adjacent_intervals
    (vert h (show box a b c u ⊆ K from fun z hz => r ⟨hz.1,hz.2.1,hz.2.2.trans ud⟩) cu x hx)
    (vert h (show box a b u d ⊆ K from fun z hz => r ⟨hz.1,cu.trans hz.2.1,hz.2.2⟩) ud x hx)
  unfold loop
  rw [← e a (left_mem_Icc.mpr ab),← e b (right_mem_Icc.mpr ab)]
  ring

private lemma loop_zero (ab : a ≤ b) (cd : c ≤ d)
    (h : DifferentiableOn ℂ f (box a b c d)) : loop f a b c d = 0 := by
  have q := integral_boundary_rect_eq_zero_of_differentiableOn f (a + c * I) (b + d * I)
    (by simpa [uIcc_of_le ab,uIcc_of_le cd,box] using h)
  simpa [loop,smul_eq_mul,mul_sub,mul_add,sub_eq_add_neg,add_assoc] using q

private lemma small_loop (ab : a ≤ b) (cd : c ≤ d) (h : ContinuousOn f K)
    (r : box a b c d ⊆ K) {ε : ℝ}
    (osc : ∀ z ∈ box a b c d, ∀ w ∈ box a b c d, dist (f z) (f w) ≤ ε) :
    ‖loop f a b c d‖ ≤ ε * (b-a + (d-c)) := by
  unfold loop
  rw [← intervalIntegral.integral_sub (hor h r ab c (left_mem_Icc.mpr cd))
      (hor h r ab d (right_mem_Icc.mpr cd)),
    ← intervalIntegral.integral_sub (vert h r cd b (right_mem_Icc.mpr ab))
      (vert h r cd a (left_mem_Icc.mpr ab)),mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← abs_of_nonneg (sub_nonneg.mpr ab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ∈ Icc a b := by simpa [uIcc_of_le ab] using uIoc_subset_uIcc hx
    rw [← dist_eq_norm_sub]
    apply osc <;> simp [box,reProdIm,hx',cd]
  · rw [norm_mul,norm_I,one_mul,← abs_of_nonneg (sub_nonneg.mpr cd)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    have hy' : y ∈ Icc c d := by simpa [uIcc_of_le cd] using uIoc_subset_uIcc hy
    rw [← dist_eq_norm_sub]
    apply osc <;> simp [box,reProdIm,hy',ab]

-- In a narrow vertical strip only a rectangle of comparable height can
-- meet the exceptional graph. Above and below it Cauchy applies directly.
private lemma trim (h : ContinuousOn f K) (df : ∀ z ∈ K, z ∉ S → DifferentiableAt ℂ f z)
    {L : ℝ} (lp : 0 < L)
    (slope : ∀ z ∈ K, z ∈ S → ∀ w ∈ K, w ∈ S → |z.im-w.im| ≤ L * |z.re-w.re|)
    (ab : a ≤ b) (cd : c ≤ d) (r : box a b c d ⊆ K) :
    ∃ u v, c ≤ u ∧ u ≤ v ∧ v ≤ d ∧ v-u ≤ 2*(L+1)*(b-a) ∧
      loop f a b c d = loop f a b u v := by
  rcases ab.eq_or_lt with e|lt
  · subst b; exact ⟨c,c,le_rfl,le_rfl,cd,by simp,by simp [loop]⟩
  by_cases ex : ∃ z ∈ box a b c d, z ∈ S
  case neg =>
    refine ⟨c,c,le_rfl,le_rfl,cd,by rw [sub_self]; exact mul_nonneg (by positivity) (sub_nonneg.mpr ab),?_⟩
    rw [loop_zero ab cd (fun z hz => (df z (r hz) (fun hs => ex ⟨z,hz,hs⟩)).differentiableWithinAt)]
    simp [loop]
  obtain ⟨z,hz,zs⟩ := ex
  let R := (L+1)*(b-a)
  let u := max c (z.im-R)
  let v := min d (z.im+R)
  have rp : 0 < R := mul_pos (by positivity) (sub_pos.mpr lt)
  have cu : c ≤ u := le_max_left _ _
  have vd : v ≤ d := min_le_left _ _
  have uv : u ≤ v := le_trans (max_le hz.2.1 (sub_le_self _ rp.le))
    (le_min hz.2.2 (le_add_of_nonneg_right rp.le))
  have q (w) (hw : w ∈ box a b c d) (ws : w ∈ S) : |w.im-z.im| < R := by
    refine (slope w (r hw) ws z (r hz) zs).trans_lt ?_
    have bnd : |w.re-z.re| ≤ b-a := abs_le.mpr ⟨by linarith [hw.1.1,hz.1.2],
      by linarith [hw.1.2,hz.1.1]⟩
    unfold R; nlinarith
  have low : loop f a b c u = 0 := by
    rcases cu.eq_or_lt with e|e
    · rw [e]; simp [loop]
    apply loop_zero ab cu
    intro w hw
    have k : w ∈ box a b c d := ⟨hw.1,hw.2.1,hw.2.2.trans (uv.trans vd)⟩
    apply (df w (r k) ?_).differentiableWithinAt
    intro ws
    have un : u = z.im-R := max_eq_right (le_of_lt ((lt_max_iff.mp e).resolve_left (lt_irrefl _)))
    linarith [(abs_lt.mp (q w k ws)).1,hw.2.2]
  have high : loop f a b v d = 0 := by
    rcases vd.eq_or_lt with e|e
    · rw [e]; simp [loop]
    apply loop_zero ab vd
    intro w hw
    have k : w ∈ box a b c d := ⟨hw.1,(cu.trans uv).trans hw.2.1,hw.2.2⟩
    apply (df w (r k) ?_).differentiableWithinAt
    intro ws
    have vn : v = z.im+R := min_eq_right (le_of_lt ((min_lt_iff.mp e).resolve_left (lt_irrefl _)))
    linarith [(abs_lt.mp (q w k ws)).2,hw.2.1]
  refine ⟨u,v,cu,uv,vd,?_,?_⟩
  · have a₁ : z.im-R ≤ u := le_max_right _ _
    have a₂ : v ≤ z.im+R := min_le_right _ _
    unfold R at a₁ a₂; linarith
  rw [splitY h r ab cu (uv.trans vd),low,zero_add,
    splitY h (show box a b u d ⊆ K from fun w hw => r ⟨hw.1,cu.trans hw.2.1,hw.2.2⟩) ab uv vd,
    high,add_zero]

private lemma by_strips (k : IsCompact K) (h : ContinuousOn f K)
    (df : ∀ z ∈ K, z ∉ S → DifferentiableAt ℂ f z) {L : ℝ} (lp : 0 < L)
    (slope : ∀ z ∈ K, z ∈ S → ∀ w ∈ K, w ∈ S → |z.im-w.im| ≤ L * |z.re-w.re|)
    (ab : a ≤ b) (cd : c ≤ d) (r : box a b c d ⊆ K) : loop f a b c d = 0 := by
  let C := 1+2*(L+1)
  have cp : 0 < C := by unfold C; positivity
  suffices ∀ ε : ℝ, 0 < ε → ‖loop f a b c d‖ ≤ ε * C * (b-a) by
    apply norm_le_zero_iff.mp
    have t : Tendsto (fun ε : ℝ => ε * C * (b-a)) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).mul_const C).mul_const (b-a)
    exact ge_of_tendsto t (eventually_mem_nhdsWithin.mono this)
  intro ε he
  obtain ⟨δ,hd,ω⟩ := Metric.uniformContinuousOn_iff.mp (k.uniformContinuousOn_of_continuous h) ε he
  have step (n : ℕ) (x y : ℝ) (xy : x ≤ y) (s : box x y c d ⊆ K)
      (len : C*(y-x) < δ*2^n) : ‖loop f x y c d‖ ≤ ε*C*(y-x) := by
    induction n generalizing x y with
    | zero =>
      obtain ⟨u,v,cu,uv,vd,bnd,e⟩ := trim h df lp slope xy cd s
      have sub : box x y u v ⊆ K := fun w hw => s ⟨hw.1,cu.trans hw.2.1,hw.2.2.trans vd⟩
      have l : y-x+(v-u) ≤ C*(y-x) := by unfold C; linarith
      rw [e,mul_assoc]
      refine (small_loop xy uv h sub ?_).trans (mul_le_mul_of_nonneg_left l he.le)
      intro z hz w hw
      apply le_of_lt (ω z (sub hz) w (sub hw) ?_)
      rw [dist_eq_norm_sub]
      refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      rw [sub_re,sub_im]
      have a₁ : |z.re-w.re| ≤ y-x := abs_le.mpr ⟨by linarith [hz.1.1,hw.1.2],
        by linarith [hz.1.2,hw.1.1]⟩
      have a₂ : |z.im-w.im| ≤ v-u := abs_le.mpr ⟨by linarith [hz.2.1,hw.2.2],
        by linarith [hz.2.2,hw.2.1]⟩
      simpa using (add_le_add a₁ a₂).trans_lt (l.trans_lt len)
    | succ n ih =>
      let m := (x+y)/2
      have xm : x ≤ m := by unfold m; linarith
      have my : m ≤ y := by unfold m; linarith
      have l : box x m c d ⊆ K := fun z hz => s ⟨⟨hz.1.1,hz.1.2.trans my⟩,hz.2⟩
      have t : box m y c d ⊆ K := fun z hz => s ⟨⟨xm.trans hz.1.1,hz.1.2⟩,hz.2⟩
      have add (z) (hz : z ∈ Icc c d) := intervalIntegral.integral_add_adjacent_intervals
        (hor h l xm z hz) (hor h t my z hz)
      have e : loop f x y c d = loop f x m c d + loop f m y c d := by
        unfold loop; rw [← add c (left_mem_Icc.mpr cd),← add d (right_mem_Icc.mpr cd)]; ring
      rw [pow_succ] at len
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add
        (ih x m xm l (by unfold m; linarith)) (ih m y my t (by unfold m; linarith))).trans ?_)
      exact le_of_eq (by ring)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C*(b-a)/δ) (show (1:ℝ) < 2 by norm_num)
  exact step n a b ab r (by rw [mul_comm δ]; exact (div_lt_iff₀ hd).mp hn)

lemma remove {p : ℂ} {R L : ℝ} (hr : 0 < R) (h : ContinuousOn f (closedBall p R))
    (df : ∀ z ∈ closedBall p R, z ∉ S → DifferentiableAt ℂ f z) (lp : 0 < L)
    (slope : ∀ z ∈ closedBall p R, z ∈ S → ∀ w ∈ closedBall p R, w ∈ S →
      |z.im-w.im| ≤ L * |z.re-w.re|) : DifferentiableAt ℂ f p := by
  apply DifferentiableOn.differentiableAt _ (ball_mem_nhds p hr)
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn isOpen_ball).mp
  refine ⟨fun z w s => ?_,h.mono ball_subset_closedBall⟩
  rw [← add_eq_zero_iff_eq_neg,wedgeIntegral_add_wedgeIntegral_eq,smul_eq_mul,smul_eq_mul,
    add_sub_assoc,← mul_sub]
  change loop f z.re w.re z.im w.im = 0
  have x (a b c d) : loop f b a c d = -loop f a b c d := by
    unfold loop; rw [intervalIntegral.integral_symm a b,intervalIntegral.integral_symm a b]; ring
  have y (a b c d) : loop f a b d c = -loop f a b c d := by
    unfold loop; rw [intervalIntegral.integral_symm c d,intervalIntegral.integral_symm c d]; ring
  have e := by_strips (isCompact_closedBall p R) h df lp slope (show min z.re w.re ≤ max z.re w.re from min_le_max)
    (show min z.im w.im ≤ max z.im w.im from min_le_max) (s.trans ball_subset_closedBall)
  rcases le_total z.re w.re with a|a <;> rcases le_total z.im w.im with b|b
  · simpa [a,b] using e
  · simpa [a,b,y z.re w.re z.im w.im] using e
  · simpa [a,b,x z.re w.re z.im w.im] using e
  · simpa [a,b,x z.re w.re w.im z.im,y z.re w.re z.im w.im] using e

end Strips
end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
