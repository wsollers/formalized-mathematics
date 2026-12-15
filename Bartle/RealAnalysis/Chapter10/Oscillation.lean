import Bartle.RealAnalysis.Chapter10.Primitives

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Filter Topology MeasureTheory
open scoped Classical
variable {a b c d u v t L ε : ℝ} {f g F B δ : ℝ → ℝ}

def spread (f δ : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {y | ∃ P Q, Path a b P ∧ Path a b Q ∧ Fine δ P ∧ Fine δ Q ∧ y = S f P-S f Q}

theorem zeroSpread (l : a ≤ b) (h : Gauge δ a b) : 0 ∈ spread f δ a b := by
  obtain ⟨P,p,i⟩ := pathExists l h; exact ⟨_,_,p,p,i,i,(sub_self _).symm⟩

theorem spreadAdd {x y} (h : x ∈ spread f δ a c) (k : y ∈ spread f δ c b) : x+y ∈ spread f δ a b := by
  obtain ⟨_,_,p,q,i,j,rfl⟩ := h; obtain ⟨_,_,r,s,m,n,rfl⟩ := k
  exact ⟨_,_,p.join r,q.join s,fineAppend.mpr ⟨i,m⟩,fineAppend.mpr ⟨j,n⟩,by rw [sAppend,sAppend]; ring⟩

theorem G.control (h : G f a b) (l : a < b) (he : 0 < ε) :
    ∃ B, Controls f (GI f a) B a b ∧ B b-B a < ε := by
  obtain ⟨δ,d,D⟩ := (theorem_10_1_6 l).mp h _ (half_pos he)
  let B x := sSup (spread f δ a x)
  have z {x} (i : x ∈ Icc a b) : 0 ∈ spread f δ a x :=
    zeroSpread i.1 fun _ ht => d _ ⟨ht.1,ht.2.trans i.2⟩
  have U {x} (i : x ∈ Icc a b) : ε/2 ∈ upperBounds (spread f δ a x) := by
    intro y hy
    have Z : 0 ∈ spread f δ x b := zeroSpread i.2 fun _ ht => d _ ⟨i.1.trans ht.1,ht.2⟩
    obtain ⟨P,Q,p,q,j,k,e⟩ := spreadAdd hy Z
    rw [add_zero] at e
    rw [e]; exact (le_abs_self _).trans (D P Q (by simpa [Path,l.ne] using p)
      (by simpa [Path,l.ne] using q) j k).le
  have step {x y w} (i : x ∈ Icc a b) (j : y ∈ Icc a b) (k : w ∈ spread f δ x y) :
      B x+w ≤ B y := by
    rw [← le_sub_iff_add_le]; exact csSup_le ⟨0,z i⟩ fun _ r =>
      le_sub_iff_add_le.mpr (le_csSup ⟨_,U j⟩ (spreadAdd r k))
  have m : MonotoneOn B (Icc a b) := by
    intro x i y j w
    simpa using step i j (zeroSpread w (δ := δ) fun _ ht => d _ ⟨i.1.trans ht.1,ht.2.trans j.2⟩)
  refine ⟨B,⟨m,?_⟩,?_⟩
  · intro t i
    have seg {x y} (j : x ∈ Icc a b) (k : y ∈ Icc a b) (w : x < y) (r : t ∈ Icc x y)
        (s : Icc x y ⊆ window δ t) : |GI f a y-GI f a x-(y-x)*f t| ≤ B y-B x := by
      let P : Panels := [⟨x,y,t⟩]
      have p : Path x y P := .inl (.single w r)
      have q : Fine δ P := oneFine.mpr s
      have Z : ∀ᶠ Q in fineFilter x y, |S f Q-S f P| ≤ B y-B x := by
        refine ⟨δ,fun _ ht => d _ ⟨j.1.trans ht.1,ht.2.trans k.2⟩,fun Q u v => ?_⟩
        change |S f Q-S f P| ≤ B y-B x
        exact abs_le.mpr (by constructor <;> linarith [step j k (w := S f Q-S f P) ⟨_,_,u,p,v,q,rfl⟩, step j k (w := S f P-S f Q) ⟨_,_,p,u,q,v,rfl⟩])
      letI := fineNe w.le
      simpa [P,mul_comm] using le_of_tendsto (((asLimit.mp (h.increment j.1 w.le k.2)).sub_const (S f P)).abs) Z
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds
      (sub_lt_self t (d t i)) (lt_add_of_pos_right t (d t i)))] with x j k
    rcases lt_trichotomy x t with w|rfl|w
    · have A := seg j i w ⟨w.le,le_rfl⟩ (Icc_subset_Icc k.1 (le_add_of_nonneg_right (d t i).le))
      rw [abs_sub_comm (B x),abs_of_nonneg (sub_nonneg.mpr (m j i w.le)),← abs_neg]
      convert A using 2; ring
    · simp
    exact (seg i j w ⟨le_rfl,w.le⟩ (Icc_subset_Icc (sub_le_self _ (d t i).le) k.2)).trans (le_abs_self _)
  have lo : 0 ≤ B a := le_csSup ⟨_,U (left_mem_Icc.mpr l.le)⟩ (z (left_mem_Icc.mpr l.le))
  have hi : B b ≤ ε/2 := csSup_le ⟨0,z (right_mem_Icc.mpr l.le)⟩ (U (right_mem_Icc.mpr l.le))
  linarith

theorem theorem_10_1_11_a (l : a < b) (h : G f a b) : ContinuousOn (GI f a) (Icc a b) := by
  intro t i; apply Metric.tendsto_nhds.mpr; intro e he
  obtain ⟨B,⟨m,H⟩,w⟩ := h.control l (half_pos he)
  have T : Tendsto (fun x => |(x-t)*f t|) (𝓝[Icc a b] t) (𝓝 0) := by
    simpa using (((continuousWithinAt_id (s := Icc a b) (x := t)).sub_const t).mul_const (f t)).abs
  filter_upwards [self_mem_nhdsWithin,H t i,T.eventually (gt_mem_nhds (half_pos he))] with x j k z
  have r (y) (hy : y ∈ Icc a b) := And.intro (m (left_mem_Icc.mpr l.le) hy hy.1)
    (m hy (right_mem_Icc.mpr l.le) hy.2)
  rw [Real.dist_eq]; exact abs_lt.mpr (by constructor <;> linarith [abs_le.mp k,abs_lt.mp z,abs_le.mpr (show -(B b-B a) ≤ B x-B t ∧ B x-B t ≤ B b-B a by
      constructor <;> linarith [r x j,r t i])])

theorem theorem_10_1_11_c (h : G f a b) (i : t ∈ Icc a b) (C : ContinuousWithinAt f (Icc a b) t) :
    HasDerivWithinAt (GI f a) (f t) (Icc a b) t := by
  apply HasDerivWithinAt.of_isLittleO; apply Asymptotics.IsLittleO.of_bound
  intro e he
  obtain ⟨r,p,H⟩ := Metric.continuousWithinAt_iff.mp C e he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t p)] with x j k
  have seg {u v} (m : a ≤ u) (n : u ≤ v) (o : v ≤ b) (s : Icc u v ⊆ Metric.ball t r) :
      |GI f a v-GI f a u-(v-u)*f t| ≤ e*(v-u) := by
    have A := h.increment m n o
    have V (y) (hy : y ∈ Icc u v) := abs_lt.mp (show |f y-f t| < e by
      simpa [Real.dist_eq] using H (Icc_subset_Icc m o hy) (Metric.mem_ball.mp (s hy)))
    exact abs_le.mpr (by constructor <;> linarith [theorem_10_1_5_c n (constG (f t-e) u v) A (fun y hy => by linarith [V y hy]),theorem_10_1_5_c n A (constG (f t+e) u v) (fun y hy => by linarith [V y hy])])
  simp only [smul_eq_mul,Real.norm_eq_abs]
  have z : t ∈ Metric.ball t r := Metric.mem_ball_self p
  rcases le_total t x with w|w
  · rw [abs_of_nonneg (sub_nonneg.mpr w)]
    exact seg i.1 w j.2 ((convex_ball t r).ordConnected.out z k)
  rw [abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr w),← abs_neg]
  convert seg j.1 w i.2 ((convex_ball t r).ordConnected.out k z) using 2; ring

/-- Normalize at the left endpoint before summing the controls. -/
theorem sumControls {B : ℕ → ℝ → ℝ} (l : a ≤ b) (m : ∀ n, MonotoneOn (B n) (Icc a b))
    (s : Summable fun n => B n b-B n a) : ∃ A : ℝ → ℝ, MonotoneOn A (Icc a b) ∧
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, HasSum (fun n => B n y-B n x) (A y-A x) := by
  have S (x) (i : x ∈ Icc a b) : Summable fun n => B n x-B n a := s.of_nonneg_of_le
    (fun n => sub_nonneg.mpr (m n (left_mem_Icc.mpr l) i i.1))
    (fun n => sub_le_sub (m n i (right_mem_Icc.mpr l) i.2) le_rfl)
  let A x := ∑' n, (B n x-B n a)
  exact ⟨A,fun x i y j w => (S x i).tsum_le_tsum (fun n => sub_le_sub (m n i j w) le_rfl) (S y j),
    fun x i y j => by simpa [A] using (S y j).hasSum.sub (S x i).hasSum⟩

theorem theorem_10_1_11_b (l : a < b) (h : G f a b) :
    ∀ᵐ t, t ∈ Icc a b → HasDerivWithinAt (GI f a) (f t) (Icc a b) t := by
  choose B H w using fun n : ℕ => h.control l (show (0:ℝ) < (1/2:ℝ)^n by positivity)
  have m n := (H n).1
  have s := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).of_nonneg_of_le
    (fun n => sub_nonneg.mpr (m n (left_mem_Icc.mpr l.le) (right_mem_Icc.mpr l.le) l.le)) (fun n => (w n).le)
  obtain ⟨A,M,S⟩ := sumControls l.le m s
  filter_upwards [M.ae_differentiableWithinAt_of_mem,ae_all_iff.mpr (fun n =>
    (m n).ae_differentiableWithinAt_of_mem)] with t i j
  intro ht
  let d n := derivWithin (B n) (Icc a b) t
  have pos n : 0 ≤ d n := (m n).derivWithin_nonneg
  have lim : Summable d := by
    apply summable_of_sum_range_le pos (c := derivWithin A (Icc a b) t)
    intro n
    let T x := ∑ k ∈ Finset.range n, B k x
    have r : MonotoneOn (fun x => A x-T x) (Icc a b) := by
      intro x hx y hy xy
      have z := sum_le_hasSum (Finset.range n) (fun k _ => sub_nonneg.mpr (m k hx hy xy)) (S x hx y hy)
      rw [Finset.sum_sub_distrib] at z; unfold T; linarith
    have D : HasDerivWithinAt T (∑ k ∈ Finset.range n, d k) (Icc a b) t :=
      HasDerivWithinAt.fun_sum (fun k _ => (j k ht).hasDerivWithinAt)
    apply sub_nonneg.mp
    rw [← ((i ht).hasDerivWithinAt.sub D).derivWithin (uniqueDiffOn_Icc l t ht)]
    exact r.derivWithin_nonneg
  apply HasDerivWithinAt.of_isLittleO; apply Asymptotics.IsLittleO.of_bound; intro e he
  obtain ⟨n,hn⟩ := (lim.tendsto_atTop_zero.eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [(H n).2 t ht,(j n ht).hasDerivWithinAt.isLittleO.bound (half_pos he)] with x hx k
  simp only [smul_eq_mul,Real.norm_eq_abs] at k ⊢
  have U : |(x-t)*d n| ≤ |x-t| * (e/2) := by rw [abs_mul,abs_of_nonneg (pos n)]; gcongr
  have V := abs_sub_le (B n x-B n t) ((x-t)*d n) 0
  simp only [sub_zero] at V; unfold d at *; linarith

abbrev GaugePrimitiveContinuous := @theorem_10_1_11_a
abbrev GaugePrimitiveAlmostEverywhere := @theorem_10_1_11_b
abbrev GaugePrimitiveAtContinuity := @theorem_10_1_11_c

end
end Bartle.RealAnalysis.Chapter10
