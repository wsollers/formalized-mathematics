import Bartle.RealAnalysis.Chapter10.Singular
import Mathlib.Analysis.PSeries

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter06 Chapter07 Set Filter Topology Real
open scoped Classical
variable {a b c d x M L : ℝ} {f g F : ℝ → ℝ}

theorem G.add (h : G f a b) (k : G g a b) : G (fun x => f x+g x) a b :=
  ⟨_,h.choose_spec.add k.choose_spec⟩
theorem G.sub (h : G f a b) (k : G g a b) : G (fun x => f x-g x) a b :=
  ⟨_,h.choose_spec.sub k.choose_spec⟩
theorem G.scale (h : G f a b) (c : ℝ) : G (fun x => c*f x) a b := ⟨_,h.choose_spec.scale c⟩
theorem G.congr (h : G f a b) (e : EqOn f g (Icc a b)) : G g a b := ⟨_,h.choose_spec.congr e⟩
theorem G.mono (h : G f a b) (k : G g a b) (l : a ≤ b) (w : ∀ t ∈ Icc a b, f t ≤ g t) :
    GI f a b ≤ GI g a b := theorem_10_1_5_c l (h.val l) (k.val l) w

theorem G.pos (h : G f a b) (l : a ≤ b) (z : ∀ t ∈ Icc a b, 0 ≤ f t) : 0 ≤ GI f a b := by
  simpa using theorem_10_1_5_c l (constG 0 a b) (h.val l) z

theorem G.inc (h : G f a b) (z : ∀ t ∈ Icc a b, 0 ≤ f t) : MonotoneOn (GI f a) (Icc a b) := by
  intro u i v j k
  have T := theorem_10_1_5_c k (constG 0 u v) (h.increment i.1 k j.2) fun t ht => z t (Icc_subset_Icc i.1 j.2 ht)
  linarith

theorem absBound (l : a ≤ b) (h : G f a b) (k : G g a b) (w : ∀ t ∈ Icc a b, |f t| ≤ g t) :
    |GI f a b| ≤ GI g a b := by
  have A := theorem_10_1_5_c l ((h.val l).scale (-1)) (k.val l) (fun t i => by
    rw [neg_one_mul]; exact (neg_le_abs _).trans (w t i))
  exact abs_le.mpr ⟨by linarith,h.mono k l fun t i => (le_abs_self _).trans (w t i)⟩

theorem hint_10_1_9_counterexample : HasG (fun _ => 1) 0 1 1 ∧ (1:ℝ) ≠ 1/2 :=
  ⟨by simpa using constG 1 0 1,by norm_num⟩

def stair (n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range n, elementary (Icc 0 (1/(i+1:ℝ))) x

theorem hint_10_1_9_corrected (n : ℕ) : HasG (stair n) 0 1 (∑ i ∈ Finset.range n, (1/(i+1:ℝ))) := by
  induction n with
  | zero => unfold stair; simpa using constG 0 0 1
  | succ n ih =>
    have T := theorem_10_1_3 zero_lt_one (lemma_7_2_4 (a := 0) (b := 1) (c := 0) (d := 1/(n+1:ℝ))
      le_rfl (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
      Ioo_subset_Icc_self Subset.rfl)
    unfold stair
    simpa [stair,Finset.sum_range_succ] using ih.add T

theorem exercise_10_1_9 : ¬ G (fun x => 1/x) 0 1 := by
  intro H
  have W (n : ℕ) (x : ℝ) (p : 0 < x) : stair n x ≤ 1/x ∧ stair n x ≤ n := by
    induction n with
    | zero => simp [stair,p.le]
    | succ n ih =>
      rw [stair,Finset.sum_range_succ]; change stair n x + _ ≤ _ ∧ stair n x + _ ≤ _
      by_cases k : x ∈ Icc 0 (1/(n+1:ℝ))
      · rw [elementary,indicator_of_mem k]; push_cast
        have T := (le_div_iff₀ (by positivity)).mp k.2
        exact ⟨(add_le_add ih.2 (le_refl (1:ℝ))).trans ((le_div_iff₀ p).mpr (by nlinarith)),by linarith [ih.2]⟩
      rw [elementary,indicator_of_notMem k,add_zero]
      exact ⟨ih.1,ih.2.trans (by exact_mod_cast Nat.le_succ n)⟩
  obtain ⟨n,hn⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_gt_atTop
    (GI (fun x => 1/x) 0 1))).exists
  have Z : HasG (fun x => if x = 0 then stair n x else 0) 0 1 0 := countableG
    (countable_singleton 0) zero_lt_one fun _ _ h => if_neg h
  have T := theorem_10_1_5_c zero_le_one ((hint_10_1_9_corrected n).sub Z) (H.val zero_le_one)
    (fun x i => by rcases i.1.eq_or_lt with rfl|p; simp; simpa [p.ne'] using (W n x p).1)
  linarith

def denominators (x : ℝ) := if x = 0 then 0 else p134_l46 x

theorem unboundedDen (l : 0 ≤ a) (r : a < b) (M : ℝ) : ∃ t ∈ Ioo a b, M < denominators t := by
  obtain ⟨x,j,i,w⟩ := exists_irrational_btwn r
  obtain ⟨n,h⟩ := exists_nat_gt M
  have O := (avoid j n).and (Ioo_mem_nhds i w)
  obtain ⟨d,p,H⟩ := Metric.mem_nhds_iff.mp O
  obtain ⟨u,m,w⟩ := exists_rat_btwn (show x-d < x by linarith)
  obtain ⟨A,B⟩ := H (show (u:ℝ) ∈ Metric.ball x d by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)
  exact ⟨_,B,by rw [denominators,if_neg (l.trans_lt B.1).ne']; exact h.trans_le (A (Rat.not_irrational _))⟩

theorem exercise_10_1_10 : HasG denominators 0 1 0 ∧
    (∀ t ∈ Icc (0:ℝ) 1, ¬ ContinuousWithinAt denominators (Icc 0 1) t) ∧
    ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ 1 → ¬ Bnd denominators c d := by
  refine ⟨countableG (countable_range (fun q : ℚ => (q:ℝ))) zero_lt_one (fun t _ i => by
    simp [denominators,denIrr (show Irrational t from i)]),?_,?_⟩
  · intro t i C
    obtain ⟨δ,p,D⟩ := Metric.continuousWithinAt_iff.mp C 1 one_pos
    obtain ⟨x,h,w⟩ := unboundedDen (le_max_left 0 (t-δ)) (b := min 1 (t+δ))
      (by rw [max_lt_iff]; constructor <;> rw [lt_min_iff] <;> constructor <;> linarith [i.1,i.2])
      (denominators t+1)
    rw [mem_Ioo,max_lt_iff,lt_min_iff] at h
    have H := D ⟨h.1.1.le,h.2.1.le⟩ (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [h.1.2,h.2.2])
    rw [Real.dist_eq,abs_lt] at H; linarith
  rintro c d u v _ ⟨M,_,H⟩; obtain ⟨t,i,j⟩ := unboundedDen u v M
  exact j.not_ge ((le_abs_self _).trans (H _ (Ioo_subset_Icc_self i)))

theorem exercise_10_1_12 : (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun t => log |t|) (1/x) x) ∧
    ¬ ContinuousOn (fun t => log |t|) (Icc (-2) 2) ∧ ¬ G (fun t => 1/t) (-2) 2 := by
  simp only [log_abs]; refine ⟨fun _ h => by simpa [one_div] using hasDerivAt_log h,?_,
    fun h => exercise_10_1_9 (h.subinterval (by norm_num) zero_le_one (by norm_num))⟩
  intro C
  have T := (C 0 (by norm_num)).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  exact not_tendsto_nhds_of_tendsto_atBot tendsto_log_nhdsGT_zero _ T.continuousWithinAt

theorem exercise_10_1_18 : G (fun x => 1/√x) 0 1 ∧ ¬ G (fun x => (1/√x)^2) 0 1 := by
  refine ⟨⟨_,example_10_1_10_a one_pos⟩,fun h => exercise_10_1_9 (h.congr fun x hx => ?_)⟩
  dsimp only
  rw [div_pow,sq_sqrt hx.1,one_pow]

theorem hint_10_1_15 (p : 0 < x) : HasDerivAt (fun t => t*√t*cos (1/t))
    (3/2*√x*cos (1/x)+(1/√x)*sin (1/x)) x := by
  have q := sqrt_pos.mpr p
  convert! ((hasDerivAt_id' x).mul (hasDerivAt_sqrt p.ne')).mul ((hasDerivAt_inv p.ne').cos) using 1
  · funext t; simp [one_div]
  simp only [Pi.mul_apply,one_div]; field_simp; ring_nf; simp [sq_sqrt p.le] <;> ring

theorem oscCont {g : ℝ → ℝ} (h : Continuous g) (z : g 0 = 0) (k : ℝ) :
    Continuous (fun t => g t*cos (k/t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t; by_cases n : t = 0
  · subst t; rw [ContinuousAt]; simp only [z,zero_mul]
    apply squeeze_zero_norm' _ (by simpa [z] using (h.continuousAt (x := 0)).norm.tendsto : Tendsto (fun y => ‖g y‖) (𝓝 0) (𝓝 0))
    filter_upwards with y; rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using abs_cos_le_one (k/y))
  exact h.continuousAt.mul (continuous_cos.continuousAt.comp (continuousAt_const.div continuousAt_id n))

theorem exercise_10_1_15 : G (fun x => (1/√x)*sin (1/x)) 0 1 := by
  have T := interiorFTC zero_lt_one (oscCont (g := fun x => x*√x) (by fun_prop) (by simp) 1).continuousOn
    (f := fun x => 3/2*√x*cos (1/x)+(1/√x)*sin (1/x)) (fun _ i => hint_10_1_15 i.1)
  exact ⟨_,T.cancelLeft (ofR zero_lt_one (theorem_7_2_6 zero_lt_one
    (oscCont (g := fun x => 3/2*√x) (by fun_prop) (by simp) 1).continuousOn))⟩

theorem hint_10_1_16 (p : 0 < x) : HasDerivAt (fun t => t*cos (1/t)) (cos (1/x)+(1/x)*sin (1/x)) x := by
  convert! (hasDerivAt_id' x).mul ((hasDerivAt_inv p.ne').cos) using 1
  · funext t; simp [one_div]
  simp only [one_div]; field_simp <;> ring

theorem exercise_10_1_16 : G (fun x => (1/x)*sin (1/x)) 0 1 := by
  have T := interiorFTC zero_lt_one (oscCont continuous_id' rfl 1).continuousOn
    (f := fun x => cos (1/x)+(1/x)*sin (1/x)) (fun _ i => hint_10_1_16 i.1)
  have r : R (fun x => cos (1/x)) 0 1 := (exercise_7_2_11 zero_lt_one
    ⟨1,one_pos,fun _ _ => abs_cos_le_one _⟩ (fun c i => theorem_7_2_6 i.2
      (continuous_cos.comp_continuousOn (continuousOn_const.div continuousOn_id (fun x (j : x ∈ Icc c 1) => (i.1.trans_le j.1).ne'))))).1
  exact ⟨_,T.cancelLeft (ofR zero_lt_one r)⟩

theorem exercise_10_1_23 (l : a < b) (C : ContinuousOn f (Icc a b)) (p : G g a b)
    (s : (∀ x ∈ Icc a b, 0 ≤ g x) ∨ (∀ x ∈ Icc a b, g x ≤ 0)) (r : G (fun t => f t*g t) a b) :
    ∃ t ∈ Icc a b, GI (fun x => f x*g x) a b = f t*GI g a b := by
  obtain ⟨x,i,A⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr l.le) C
  obtain ⟨y,j,B⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr l.le) C
  have K := (isPreconnected_Icc.image (fun t => f t*GI g a b) (C.mul continuousOn_const)).ordConnected
  have U := K.out (mem_image_of_mem _ i) (mem_image_of_mem _ j)
  have V := K.out (mem_image_of_mem _ j) (mem_image_of_mem _ i)
  suffices GI (fun x => f x*g x) a b ∈ (fun t => f t*GI g a b) '' Icc a b by
    obtain ⟨t,k,e⟩ := this; exact ⟨_,k,e.symm⟩
  rcases s with s|s
  · exact U ⟨theorem_10_1_5_c l.le ((p.val l.le).scale _) (r.val l.le) fun t h =>
      mul_le_mul_of_nonneg_right (A h) (s t h),theorem_10_1_5_c l.le (r.val l.le) ((p.val l.le).scale _)
      fun t h => mul_le_mul_of_nonneg_right (B h) (s t h)⟩
  exact V ⟨theorem_10_1_5_c l.le ((p.val l.le).scale _) (r.val l.le) fun t h =>
      mul_le_mul_of_nonpos_right (B h) (s t h),theorem_10_1_5_c l.le (r.val l.le) ((p.val l.le).scale _)
      fun t h => mul_le_mul_of_nonpos_right (A h) (s t h)⟩

theorem exercise_10_1_24 (l : a < b) (h : G f a b) (m : p161_l32 g (Icc a b))
    (p : ∀ t ∈ Icc a b, 0 ≤ f t) : ∃ x ∈ Icc a b,
      GI (fun t => f t*g t) a b = g a*GI f a x+g b*GI f x b := by
  let K t := g a*GI f a t+g b*(GI f a b-GI f a t)
  have C := theorem_10_1_11_a l h
  have T : ContinuousOn K (Icc a b) := (C.const_mul _).add ((continuousOn_const.sub C).const_mul _)
  have U := (isPreconnected_Icc.image K T).ordConnected
  have i := left_mem_Icc.mpr l.le; have j := right_mem_Icc.mpr l.le
  have A : g a*GI f a b ∈ K '' Icc a b := ⟨b,j,by simp [K]⟩
  have B : g b*GI f a b ∈ K '' Icc a b := ⟨a,i,by simp [K]⟩
  have R := (theorem_10_1_14 l h m).val l.le
  have W {c d} (u : c*GI f a b ∈ K '' Icc a b) (v : d*GI f a b ∈ K '' Icc a b)
      (q : ∀ t ∈ Icc a b, c ≤ g t ∧ g t ≤ d) : GI (fun t => f t*g t) a b ∈ K '' Icc a b :=
    U.out u v ⟨theorem_10_1_5_c l.le ((h.val l.le).scale c) R (fun t ht => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (q t ht).1 (p t ht)),
      theorem_10_1_5_c l.le R ((h.val l.le).scale d) fun t ht => by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (q t ht).2 (p t ht)⟩
  obtain ⟨x,k,e⟩ := m.elim (fun m => W A B fun t ht => ⟨m i ht ht.1,m ht j ht.2⟩)
    (fun m => W B A fun t ht => ⟨m ht j ht.2,m i ht ht.1⟩)
  exact ⟨x,k,by rw [← e]; unfold K; rw [h.cut k.1 k.2,add_sub_cancel_left]⟩

abbrev ReciprocalGaugeDivergence := @exercise_10_1_9
abbrev DenseDenominatorSpikes := @exercise_10_1_10
abbrev LogJumpObstruction := @exercise_10_1_12
abbrev IntegrableRootOscillation := @exercise_10_1_15
abbrev IntegrableReciprocalOscillation := @exercise_10_1_16
abbrev NonintegrableGaugeSquare := @exercise_10_1_18
abbrev GaugeFirstMeanValue := @exercise_10_1_23
abbrev GaugeSecondMeanValue := @exercise_10_1_24
abbrev FirstStairArea := @hint_10_1_9_counterexample
abbrev CappedHarmonicStair := @hint_10_1_9_corrected
abbrev RootCosineDerivative := @hint_10_1_15
abbrev ReciprocalCosineDerivative := @hint_10_1_16

end
end Bartle.RealAnalysis.Chapter10
