import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Smoothing
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Set Metric Filter Complex
open scoped Real
open scoped Topology

structure Clock where
  T : ℕ → ℝ
  start : T 0 = 1
  pos : ∀ n, 0 < T n
  dec : StrictAnti T
  lim : Tendsto T atTop (𝓝 0)

namespace Clock
variable (C : Clock)
def tile (n : ℕ) := Icc (C.T (n+1)) (C.T n)
lemma lt (n : ℕ) : C.T (n+1) < C.T n := C.dec n.lt_succ_self
lemma le (n : ℕ) : C.T n ≤ 1 := C.start ▸ C.dec.antitone (Nat.zero_le n)

lemma covers {x : ℝ} (h : x ∈ Ioc (0:ℝ) 1) : ∃ n, x ∈ C.tile n := by
  have e : ∃ n, C.T n < x := (C.lim.eventually (gt_mem_nhds h.1)).exists
  have p := Nat.find_spec e
  cases l : Nat.find e with
  | zero => rw [l,C.start] at p; exact (p.not_ge h.2).elim
  | succ n =>
    rw [l] at p
    exact ⟨n,p.le,le_of_not_gt (Nat.find_min e (by omega : n < Nat.find e))⟩

def paste (g : ℕ → ℝ → ℂ) (x : ℝ) :=
  if h : x ∈ Ioc (0:ℝ) 1 then g (C.covers h).choose x else 0

lemma pasteEq (g : ℕ → ℝ → ℂ) (l : ∀ n, g n (C.T (n+1)) = 0)
    (r : ∀ n, g n (C.T n) = 0) (n : ℕ) : EqOn (C.paste g) (g n) (C.tile n) := by
  intro x hx
  have h : x ∈ Ioc (0:ℝ) 1 := ⟨(C.pos _).trans_le hx.1,hx.2.trans (C.le _)⟩
  rw [paste,dif_pos h]
  let m := (C.covers h).choose
  have y : x ∈ C.tile m := (C.covers h).choose_spec
  change g m x = g n x
  rcases lt_trichotomy m n with e|e|e
  · have v := C.dec.antitone (show m+1 ≤ n from e)
    rw [show x = C.T (m+1) by linarith [hx.2,y.1],l]
    rw [show C.T (m+1) = C.T n by linarith [hx.2,y.1],r]
  · exact congrArg (fun k => g k x) e
  have v := C.dec.antitone (show n+1 ≤ m from e)
  rw [show x = C.T (n+1) by linarith [hx.1,y.2],l]
  change g m _ = _
  rw [show C.T (n+1) = C.T m by linarith [hx.1,y.2],r]

lemma small {G : ℝ → ℂ} {b : ℕ → ℝ} (h : Tendsto b atTop (𝓝 0))
    (m : ∀ n, ∀ x ∈ C.tile n, ‖G x‖ ≤ b n) : Tendsto G (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨n,hn⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds he))
  filter_upwards [Ioo_mem_nhdsGT (C.pos n)] with x hx
  obtain ⟨i,hi⟩ := C.covers (show x ∈ Ioc 0 1 from ⟨hx.1,hx.2.le.trans (C.le n)⟩)
  have e : n ≤ i := by
    by_contra! v
    exact hx.2.not_ge ((C.dec.antitone (show i+1 ≤ n from v)).trans hi.1)
  rw [dist_zero_right]; exact (m i x hi).trans_lt (hn i e)

lemma glue {G V : ℝ → ℂ} (D : ∀ n, ∀ x ∈ C.tile n,
    HasDerivWithinAt G (V x) (C.tile n) x) (K : ∀ n, ContinuousOn V (C.tile n)) :
    ∀ x ∈ Ioc (0:ℝ) 1, HasDerivWithinAt G (V x) (Ioc 0 1) x ∧
      ContinuousWithinAt V (Ioc 0 1) x := by
  intro x hx
  obtain ⟨i,hi⟩ := C.covers hx
  have endpt (n : ℕ) (j : x = C.T (n+1)) :
      HasDerivWithinAt G (V x) (Ioc 0 1) x ∧ ContinuousWithinAt V (Ioc 0 1) x := by
    have u : x ∈ C.tile n := j.symm ▸ left_mem_Icc.mpr (C.lt n).le
    have v : x ∈ C.tile (n+1) := j.symm ▸ right_mem_Icc.mpr (C.lt (n+1)).le
    have s : C.tile (n+1) ∪ C.tile n ∈ 𝓝[Ioc 0 1] x := by
      unfold tile
      rw [Icc_union_Icc_eq_Icc (C.lt (n+1)).le (C.lt n).le,j]
      exact mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (C.lt _) (C.lt _))
    exact ⟨((D _ _ v).union (D _ _ u)).mono_of_mem_nhdsWithin s,
      ((K _ _ v).union (K _ _ u)).mono_of_mem_nhdsWithin s⟩
  rcases hi.1.eq_or_lt with j|j
  · exact endpt i j.symm
  have localize (s : C.tile i ∈ 𝓝[Ioc 0 1] x) :=
    And.intro ((D i x hi).mono_of_mem_nhdsWithin s) ((K i x hi).mono_of_mem_nhdsWithin s)
  rcases hi.2.eq_or_lt with k|k
  · cases i with
    | zero =>
      apply localize
      apply mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds j)))
      exact fun _ h => ⟨h.2.le,by rw [C.start]; exact h.1.2⟩
    | succ n => exact endpt n k
  exact localize (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds j k))
end Clock

def direction (n : ℕ) : ℝ := (-1)^(n+1)
def RunsThrough (γ : ℝ → ℂ) (r : ℕ → ℝ) (C : Clock) :=
  γ 0 = 0 ∧ ∀ n, ∃ t : ℝ → ℝ, ContinuousOn t (C.tile n) ∧ StrictMonoOn t (C.tile n) ∧
    t (C.T (n+1)) = 0 ∧ t (C.T n) = 2*π ∧
    ∀ x ∈ C.tile n, γ x = circleMap (-(r n:ℂ)) (r n) (direction n * t x)

private def angle (a b x : ℝ) := 2*π*(eased a b x-a)/(b-a)
private def rate (a b x : ℝ) := 2*π*speed a b x/(b-a)
private lemma angleD (a b x : ℝ) : HasDerivAt (angle a b) (rate a b x) x :=
  (((easedD x).sub_const a).const_mul (2*π)).div_const (b-a)

private lemma angleData {a b : ℝ} (l : a < b) :
    StrictMonoOn (angle a b) (Icc a b) ∧ angle a b a = 0 ∧ angle a b b = 2*π ∧
    ∀ x ∈ Icc a b, |rate a b x| ≤ 12*π/(b-a) := by
  have v := sub_pos.mpr l
  refine ⟨strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold angle eased; fun_prop) ?_,
    by simp [angle,eased],by unfold angle eased; field_simp; ring,?_⟩
  · rw [interior_Icc]
    intro x hx
    rw [(angleD _ _ _).deriv]
    have u := sub_pos.mpr hx.1
    have w := sub_pos.mpr hx.2
    unfold rate speed; positivity
  intro x hx
  have h : 0 ≤ (x-a)*(b-x) := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  have k : (x-a)*(b-x) ≤ (b-a)^2 := by nlinarith [sq_nonneg (x-a),sq_nonneg (b-x)]
  have e : 0 ≤ speed a b x := by
    unfold speed; rw [mul_assoc]; positivity
  have j : speed a b x ≤ 6 := by
    unfold speed; rw [div_le_iff₀ (by positivity)]; linarith
  unfold rate
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) v.le

private lemma loopData {r : ℕ → ℝ} (C : Clock) (p : ∀ n, 0 < r n)
    (t : Tendsto r atTop (𝓝 0)) :
    ∃ γ v : ℝ → ℂ, RunsThrough γ r C ∧ ContinuousOn γ (Icc 0 1) ∧
      (∀ x ∈ Ioc (0:ℝ) 1, HasDerivWithinAt γ (v x) (Ioc 0 1) x) ∧
      ContinuousOn v (Ioc 0 1) ∧ ∀ n, ∀ x ∈ C.tile n,
        ‖v x‖ ≤ 12*π*(r n/(C.T n-C.T (n+1))) := by
  let A := fun n => angle (C.T (n+1)) (C.T n)
  let B := fun n => rate (C.T (n+1)) (C.T n)
  let g := fun n x => circleMap (-(r n:ℂ)) (r n) (direction n * A n x)
  let w := fun n x => (direction n * B n x) •
    (circleMap 0 (r n) (direction n * A n x) * I)
  let γ := C.paste g
  let v := C.paste w
  have l (n) : g n (C.T (n+1)) = 0 := by
    simp [g,A,(angleData (C.lt n)).2.1,circleMap]
  have R (n) : g n (C.T n) = 0 := by
    unfold g
    rw [show A n (C.T n) = 2*π from (angleData (C.lt n)).2.2.1]
    unfold direction
    rcases neg_one_pow_eq_or ℝ (n+1) with h|h <;> rw [h] <;>
      simp [circleMap,exp_neg,exp_two_pi_mul_I]
  have E (n) : EqOn γ (g n) (C.tile n) := C.pasteEq g l R n
  have V (n) : EqOn v (w n) (C.tile n) := C.pasteEq w
    (fun i => by simp [w,B,rate,speed]) (fun i => by simp [w,B,rate,speed]) n
  have D (n x) : HasDerivAt (g n) (w n x) x :=
    (hasDerivAt_circleMap _ _ _).scomp x ((angleD _ _ _).const_mul _)
  have H := C.glue (G := γ) (V := v) (fun n x hx => by
    rw [V n hx]; exact (D n x).hasDerivWithinAt.congr_of_mem (E n) hx)
    (fun n => (show ContinuousOn (w n) (C.tile n) by
      unfold w A B angle rate eased speed; fun_prop).congr (V n))
  have z : γ 0 = 0 := by simp [γ,Clock.paste]
  refine ⟨γ,v,⟨z,fun n => ⟨A n,by unfold A angle eased; fun_prop,
    (angleData (C.lt n)).1,(angleData (C.lt n)).2.1,(angleData (C.lt n)).2.2.1,E n⟩⟩,
    ?_,fun x hx => (H x hx).1,fun x hx => (H x hx).2,?_⟩
  · intro x hx
    rcases hx.1.eq_or_lt with j|j
    · subst x
      have u : Tendsto γ (𝓝[>] 0) (𝓝 0) := C.small (b := fun n => 2*r n)
        (by simpa using t.const_mul 2) (by
          intro n y hy
          rw [E n hy]
          have e := norm_add_le (-(r n:ℂ)) (circleMap 0 (r n) (direction n*A n y))
          rw [norm_circleMap_zero] at e
          simpa [g,circleMap_zero,abs_of_pos (p n),two_mul,circleMap] using e)
      exact (continuousWithinAt_Ioi_iff_Ici.mp (by simpa [ContinuousWithinAt,z] using u)).mono
        Icc_subset_Ici_self
    exact (H x ⟨j,hx.2⟩).1.continuousWithinAt.mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (lt_mem_nhds j))) fun _ h => ⟨h.2,h.1.2⟩)
  intro n x hx
  rw [V n hx]
  simp only [w,norm_smul,Real.norm_eq_abs,abs_mul,direction,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,norm_mul,norm_I,mul_one,norm_circleMap_zero,abs_of_pos (p n)]
  exact (mul_le_mul_of_nonneg_right ((angleData (C.lt n)).2.2.2 x hx) (p n).le).trans_eq
    (by ring)

private lemma slowClock {r : ℕ → ℝ} (p : ∀ n, 0 < r n) (s : Summable r) :
    ∃ C : Clock, Tendsto (fun n => r n / (C.T n - C.T (n+1))) atTop (𝓝 0) := by
  let R := fun n => ∑' k : ℕ, r (k+n)
  have q (n) : 0 < R n :=
    ((summable_nat_add_iff n).mpr s).tsum_pos (fun i => (p _).le) 0 (p _)
  have step (n) : R n = r n + R (n+1) := by
    simpa [R,add_assoc,add_comm,add_left_comm] using
      ((summable_nat_add_iff n).mpr s).tsum_eq_zero_add
  have t : Tendsto R atTop (𝓝 0) := tendsto_sum_nat_add r
  let S := fun n => Real.sqrt (R n)
  have h (n) : 0 < S n := Real.sqrt_pos.mpr (q n)
  have l : Tendsto S atTop (𝓝 0) := by simpa [S] using t.sqrt
  have a (n) : S (n+1) < S n :=
    Real.sqrt_lt_sqrt (q _).le (by linarith [step n,p n])
  let C : Clock := ⟨fun n => S n / S 0, div_self (h _).ne',
    fun _ => div_pos (h _) (h _),
    strictAnti_nat_of_succ_lt (fun n => div_lt_div_of_pos_right (a n) (h 0)),
    by simpa using l.div_const (S 0)⟩
  refine ⟨C,?_⟩
  have z := (l.add (l.comp (tendsto_add_atTop_nat 1))).mul_const (S 0)
  rw [zero_add,zero_mul] at z
  refine z.congr' (Eventually.of_forall fun n => ?_)
  have e : S n ^ 2 - S (n+1) ^ 2 = r n := by
    unfold S; rw [Real.sq_sqrt (q _).le,Real.sq_sqrt (q _).le]; linarith [step n]
  change (S n + S (n+1)) * S 0 = r n / (S n / S 0 - S (n+1) / S 0)
  rw [← sub_div,eq_div_iff (div_ne_zero (sub_pos.mpr (a n)).ne' (h 0).ne'),← e]
  have := (h 0).ne'
  field_simp; ring

private lemma extendVelocity {γ v : ℝ → ℂ} (c : ContinuousOn γ (Icc 0 1))
    (D : ∀ x ∈ Ioc (0:ℝ) 1, HasDerivWithinAt γ (v x) (Ioc 0 1) x)
    (k : ContinuousOn v (Ioc 0 1)) {z : ℂ} (l : Tendsto v (𝓝[>] 0) (𝓝 z)) :
    ContDiffOn ℝ 1 γ (Icc 0 1) := by
  let w := fun x => if x = 0 then z else v x
  have m (x) (hx : x ∈ Ioc (0:ℝ) 1) : Ioc (0:ℝ) 1 ∈ 𝓝[Icc 0 1] x :=
    mem_of_superset (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hx.1))) fun _ h => ⟨h.2,h.1.2⟩
  have d (x) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivWithinAt γ (w x) (Icc 0 1) x := by
    rcases hx.1.eq_or_lt with e|e
    · subst x
      simp only [w,if_true]
      have q (y) (hy : y ∈ Ioo (0:ℝ) 1) :=
        (D y ⟨hy.1,hy.2.le⟩).hasDerivAt (Ioc_mem_nhds hy.1 hy.2)
      exact (hasDerivWithinAt_Ici_of_tendsto_deriv
        (fun y hy => (q y hy).differentiableAt.differentiableWithinAt)
        ((c _ (left_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self)
        (Ioo_mem_nhdsGT zero_lt_one)
        (l.congr' ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).mono fun _ hy => (q _ hy).deriv.symm))).mono
          Icc_subset_Ici_self
    rw [show w x = v x by simp [w,e.ne']]
    exact (D x ⟨e,hx.2⟩).mono_of_mem_nhdsWithin (m x ⟨e,hx.2⟩)
  have K : ContinuousOn w (Ioc 0 1) := k.congr fun x hx => if_neg hx.1.ne'
  have W : ContinuousOn w (Icc 0 1) := by
    intro x hx
    rcases hx.1.eq_or_lt with e|e
    · subst x
      have u : ContinuousWithinAt w (Ioi 0) 0 := by
        change Tendsto w _ (𝓝 (w 0))
        rw [show w 0 = z by simp [w]]
        exact l.congr' ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun y hy => (if_neg (ne_of_gt hy)).symm)
      exact (continuousWithinAt_Ioi_iff_Ici.mp u).mono Icc_subset_Ici_self
    exact (K x ⟨e,hx.2⟩).mono_of_mem_nhdsWithin (m x ⟨e,hx.2⟩)
  have u := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num)
  exact (contDiffOn_one_iff_derivWithin u).mpr
    ⟨fun x hx => (d x hx).differentiableWithinAt,W.congr fun x hx => (d x hx).derivWithin (u x hx)⟩

theorem exercise_3_1_8_a {r : ℕ → ℝ} (p : ∀ n, 0 < r n) (s : Summable r) :
    ∃ (C : Clock) (γ : ℝ → ℂ), RunsThrough γ r C ∧ ContDiffOn ℝ 1 γ (Icc 0 1) := by
  obtain ⟨C,l⟩ := slowClock p s
  obtain ⟨γ,v,h,c,D,k,b⟩ := loopData C p s.tendsto_atTop_zero
  exact ⟨C,γ,h,extendVelocity c D k (C.small (by simpa using l.const_mul (12*π)) b)⟩
abbrev SummableTangentCircles := @exercise_3_1_8_a

theorem p056_l38 {γ : ℝ → ℂ} {r : ℕ → ℝ} {C : Clock} (p : ∀ n, 0 < r n)
    (h : RunsThrough γ r C) (d : ContDiffOn ℝ 1 γ (Icc 0 1)) : Summable r := by
  let v := derivWithin γ (Icc 0 1)
  have u := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num)
  obtain ⟨D,k⟩ := (contDiffOn_one_iff_derivWithin u).mp d
  obtain ⟨M,b⟩ := isCompact_Icc.exists_bound_of_continuousOn k
  have m : 0 ≤ M := (norm_nonneg _).trans (b 0 (left_mem_Icc.mpr zero_le_one))
  have bound (n : ℕ) : r n ≤ M * (C.T n - C.T (n+1)) := by
    obtain ⟨t,c,_,a,e,g⟩ := h.2 n
    obtain ⟨x,hx,j⟩ := intermediate_value_Icc (C.lt n).le c
      (show π ∈ Icc (t (C.T (n+1))) (t (C.T n)) by rw [a,e]; constructor <;> linarith [Real.pi_pos])
    have sub : C.tile n ⊆ Icc 0 1 := Icc_subset_Icc (C.pos _).le (C.le _)
    have w := norm_image_sub_le_of_norm_deriv_le_segment' (f := γ) (f' := v)
      (fun y hy => (D y (sub hy)).hasDerivWithinAt.mono sub)
      (fun y hy => b y (sub (Ico_subset_Icc_self hy))) x hx
    rw [g x hx,g _ (left_mem_Icc.mpr (C.lt n).le),a,j] at w
    have eq : circleMap (-(r n:ℂ)) (r n) (direction n*π) = -(2*(r n:ℂ)) := by
      rcases neg_one_pow_eq_or ℝ (n+1) with v|v <;>
        simp [circleMap,direction,v,exp_neg,exp_pi_mul_I] <;> ring
    rw [eq] at w
    simp [circleMap,norm_mul,abs_of_pos (p n)] at w
    nlinarith [p n,hx.2]
  apply summable_of_sum_range_le (c := M) (fun n => (p n).le)
  intro n
  have e : ∑ i ∈ Finset.range n, M * (C.T i - C.T (i+1)) = M * (1-C.T n) := by
    induction n with
    | zero => simp [C.start]
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  exact (Finset.sum_le_sum (fun i _ => bound i)).trans (by rw [e]; nlinarith [C.pos n])
abbrev SmoothTraversalCostsLength := @p056_l38

theorem exercise_3_1_8_b {r : ℕ → ℝ} (p : ∀ n, 0 < r n) (t : Tendsto r atTop (𝓝 0))
    (s : ¬ Summable r) :
    (∃ (C : Clock) (γ : ℝ → ℂ), RunsThrough γ r C ∧ ContinuousOn γ (Icc 0 1) ∧
      ContDiffOn ℝ 1 γ (Ioc 0 1)) ∧
    ∀ (C : Clock) (γ : ℝ → ℂ), RunsThrough γ r C → ContinuousOn γ (Icc 0 1) →
      ContDiffOn ℝ 1 γ (Ioc 0 1) → ¬ ∃ z, Tendsto (deriv γ) (𝓝[>] 0) (𝓝 z) := by
  have u := uniqueDiffOn_Ioc 0 1
  constructor
  · let C : Clock := ⟨fun n => 1 / ((n:ℝ)+1),by norm_num,fun n => by positivity,
      strictAnti_nat_of_succ_lt (fun n => one_div_lt_one_div_of_lt (by positivity)
        (by push_cast; linarith)),tendsto_one_div_add_atTop_nhds_zero_nat⟩
    obtain ⟨γ,v,h,c,D,k,_⟩ := loopData C p t
    exact ⟨C,γ,h,c,(contDiffOn_one_iff_derivWithin u).mpr
      ⟨fun x hx => (D x hx).differentiableWithinAt,k.congr fun x hx =>
        (D x hx).derivWithin (u x hx)⟩⟩
  rintro C γ h c k ⟨z,l⟩
  obtain ⟨D,K⟩ := (contDiffOn_one_iff_derivWithin u).mp k
  apply s
  apply p056_l38 p h
  exact extendVelocity c (fun x hx => (D x hx).hasDerivWithinAt) K
    (l.congr' ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).mono fun y hy =>
      (derivWithin_of_mem_nhds (f := γ) (Ioc_mem_nhds hy.1 hy.2)).symm))
abbrev DivergentTangentCircles := @exercise_3_1_8_b

theorem remark_3_1_6 :
    ∃ α : ℝ → ℂ, ContDiffOn ℝ 1 α (Icc 0 4) ∧
      α '' Icc 0 4 = square '' Icc 0 4 ∧ derivWithin α (Icc 0 4) 0 = 0 := by
  obtain ⟨u,_,_,m,h,d,_⟩ := exercise_3_1_7 example_3_1_2.1.1
  exact ⟨square ∘ u,h,by rw [image_comp,m],d⟩
abbrev SmoothClockKeepsCorners := remark_3_1_6

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
