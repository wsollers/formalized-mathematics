import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Logarithms
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Filter Set Metric Chapter01 Chapter02 Chapter03
open scoped Real
open scoped Topology

variable {a b r : ℝ} {γ L : ℝ → ℂ} {p z : ℂ} {U : Set ℂ}

def poleAt (p w : ℂ) := (w-p)⁻¹

lemma poleContinuous (hp : p ∉ U) : ContinuousOn (poleAt p) U :=
  (continuousOn_id.sub continuousOn_const).inv₀ fun _ h =>
    sub_ne_zero.mpr (ne_of_mem_of_not_mem h hp)

lemma poleHolo (hp : p ∉ U) : Holomorphic (poleAt p) U :=
  fun z hz => ((differentiableAt_id.sub_const p).inv
    (sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hp)))

def follows (γ : ℝ → ℂ) (p : ℂ) (a b : ℝ) (F : ℝ → ℂ) :=
  ContinuousOn F (Icc a b) ∧ ∀ t ∈ Icc a b, exp (F t) = γ t - p

theorem p093_l32 (l : a ≤ b) (c : ContinuousOn γ (Icc a b)) (n : p ∉ γ '' Icc a b)
    (e : exp z = γ a - p) : ∃ F, follows γ p a b F ∧ F a = z := by
  letI := (convex_Icc a b).contractibleSpace (nonempty_Icc.mpr l)
  letI := (convex_Icc a b).locallyPathConnectedSpace
  obtain ⟨F,d,k,h⟩ := liftOn (g := fun t => γ t-p) (c.sub continuousOn_const)
    (fun t ht => sub_ne_zero.mpr (fun E => n ⟨t,ht,E⟩)) (left_mem_Icc.mpr l) e
  exact ⟨F,⟨d,fun _ ht => h ht⟩,k⟩
abbrev FollowFromChosenSheet := @p093_l32

inductive CutUp (P : ℝ → ℝ → Prop) (a : ℝ) : ℝ → Prop
  | start : CutUp P a a
  | step {s t} : CutUp P a s → s < t → P s t → CutUp P a t

theorem exercise_4_1_5 {ι : Type*} {V : ι → Set ℂ} (l : a ≤ b)
    (c : ContinuousOn γ (Icc a b)) (o : ∀ i, IsOpen (V i))
    (cover : γ '' Icc a b ⊆ ⋃ i, V i) :
    CutUp (fun s t => ∃ i, MapsTo γ (Icc s t) (V i)) a b := by
  let W := fun i => (Icc a b).restrict γ ⁻¹' V i
  obtain ⟨u,h₀,m,⟨N,hN⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_Icc l
    (c := W) (fun i => (o i).preimage (continuousOn_iff_continuous_restrict.mp c))
    (fun t _ => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (mem_image_of_mem _ t.property))
      exact mem_iUnion.mpr ⟨i,hi⟩)
  have h (n : ℕ) : CutUp (fun s t => ∃ i, MapsTo γ (Icc s t) (V i)) a (u n) := by
    induction n with
    | zero => rw [h₀]; exact .start
    | succ n ih =>
      rcases (m (Nat.le_succ n)).eq_or_lt with e|e
      · rw [← e]; exact ih
      obtain ⟨i,hi⟩ := sub n
      refine .step ih e ⟨i,?_⟩
      intro x hx
      exact hi (show (⟨x,le_trans (u n).property.1 hx.1,
        le_trans hx.2 (u (n+1)).property.2⟩ : Icc a b) ∈ Icc (u n) (u (n+1)) from hx)
  simpa [hN N le_rfl] using h N
abbrev StrictSubordinatePartition := @exercise_4_1_5

theorem p095_l03 (h : RegularPath γ a b) (n : p ∉ γ '' Icc a b) (F : follows γ p a b L) :
    Line γ a b (poleAt p) = L b - L a := by
  let V := fun z : ℂ => ball z (dist z p)
  have cover : γ '' Icc a b ⊆ ⋃ z, V z := fun z hz =>
    mem_iUnion.mpr ⟨z,mem_ball_self (dist_pos.mpr (ne_of_mem_of_not_mem hz n))⟩
  have k := exercise_4_1_5 h.lt.le (p052_l28 h) (V := V) (fun _ => isOpen_ball) cover
  have aux {t} (q : CutUp (fun s t => ∃ i, MapsTo γ (Icc s t) (V i)) a t)
      (u : t ≤ b) : a ≤ t ∧ Line γ a t (poleAt p) = L t - L a := by
    induction q with
    | start => simp [Line,definition_3_1_3]
    | @step s t _ lt m ih =>
      obtain ⟨le,r⟩ := ih (lt.le.trans u)
      obtain ⟨i,mi⟩ := m
      have j := mi (left_mem_Icc.mpr lt.le)
      have o : IsOpen (V i) := isOpen_ball
      have n' : p ∉ V i := by simp [V,mem_ball,dist_comm p i]
      obtain ⟨B,d,e⟩ := p093_l25 o
        ⟨_,j,(convex_ball i _).starConvex j⟩ n'
      have sub : Icc s t ⊆ Icc a b := Icc_subset_Icc le u
      have C : ContinuousOn B (V i) := fun x hx => (d x hx).continuousAt.continuousWithinAt
      have E := differenceConstant isPreconnected_Icc (F.1.mono sub)
        (C.comp ((p052_l28 h).mono sub) mi)
        (fun x hx => (F.2 x (sub hx)).trans (p092_l14.mp (e _ (mi hx))).symm)
        (right_mem_Icc.mpr lt.le) (left_mem_Icc.mpr lt.le)
      change L t - B (γ t) = L s - B (γ s) at E
      refine ⟨le.trans lt.le,?_⟩
      rw [← lineSplit h (poleContinuous n) (left_mem_Icc.mpr h.lt.le)
        ⟨le,lt.le.trans u⟩ ⟨le.trans lt.le,u⟩,r,
        theorem_3_2_3 (Pieces.sub h le lt u) mi (poleContinuous n') d]
      linear_combination -E
  exact (aux k le_rfl).2
abbrev BranchTelescoping := @p095_l03

def revolutions (p : ℂ) (r : ℝ) (n : ℤ) (t : ℝ) :=
  p + (r:ℂ) * exp ((n:ℂ) * t * I)

lemma revPath (p : ℂ) (hr : 0 < r) {n : ℤ} (hn : n ≠ 0) :
    ClosedPath (revolutions p r n) 0 (2*π) := by
  let v := fun t : ℝ => (r:ℂ) * (exp ((n:ℂ)*t*I) * ((n:ℂ)*I))
  refine ⟨.arc Real.two_pi_pos v (by unfold revolutions; fun_prop)
    (by unfold v; fun_prop) ?_ ?_,?_⟩
  · intro t _
    unfold revolutions
    simpa [v,mul_comm,mul_left_comm,mul_assoc] using!
      ((((((hasDerivAt_id' t).ofReal_comp.const_mul (n:ℂ)).mul_const I).cexp).const_mul
        (r:ℂ)).const_add p)
  · intro _ t _
    exact mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (mul_ne_zero (exp_ne_zero _)
      (mul_ne_zero (Int.cast_ne_zero.mpr hn) I_ne_zero))
  · have e : (n:ℂ)*((2*π : ℝ):ℂ)*I = n*(2*π*I) := by push_cast; ring
    unfold revolutions
    rw [e,exp_int_mul,exp_two_pi_mul_I]; simp

lemma revSphere (p : ℂ) (hr : 0 < r) (n : ℤ) (t : ℝ) :
    revolutions p r n t ∈ sphere p r := by
  simp [mem_sphere,dist_eq_norm,revolutions,norm_mul,norm_exp,abs_of_pos hr]

theorem p096_l63_counterexample (p : ℂ) (r : ℝ) :
    ¬ RegularPath (revolutions p r 0) 0 (2*π) := by
  have k {a b : ℝ} (h : Pieces true (fun _ => p + (r:ℂ)) a b) : False := by
    induction h with
    | arc l v _ _ d n =>
      obtain ⟨t,i,j⟩ := exists_between l
      exact n rfl t ⟨i.le,j.le⟩ ((d t ⟨i,j⟩).unique (hasDerivAt_const t _))
    | join _ _ h _ => exact h
  intro h
  exact k (a := 0) (b := 2*π) (by unfold RegularPath definition_3_1_1 revolutions at h; simpa using h)
abbrev ZeroTurnsNotRegular := p096_l63_counterexample

lemma revIntegral (p : ℂ) (hr : 0 < r) (n : ℤ) :
    Line (revolutions p r n) 0 (2*π) (poleAt p) = n * τ := by
  by_cases hn : n = 0
  · subst n; unfold revolutions; simp [Line,definition_3_1_3]
  have e : p ∉ revolutions p r n '' Icc 0 (2*π) := by
    rintro ⟨t,_,h⟩
    have k := revSphere p hr n t
    simp [h,hr.ne',hr.ne] at k
  have F : follows (revolutions p r n) p 0 (2*π)
      (fun t => log (r:ℂ) + n*t*I) :=
    ⟨by fun_prop,fun t _ => by
      rw [exp_add,exp_log (ofReal_ne_zero.mpr hr.ne')]
      simp [revolutions]⟩
  rw [p095_l03 (revPath p hr hn).1 e F]
  unfold τ
  push_cast
  ring

theorem exercise_4_1_2 (n : ℕ) :
    Line (fun t => exp ((n:ℂ)*t*I)) 0 (2*π) (fun z => z⁻¹) = n * τ := by
  have H := revIntegral 0 one_pos (n:ℤ)
  unfold revolutions poleAt at H
  simpa using H
abbrev RepeatedCircleByBranches := exercise_4_1_2

theorem p093_l03 : (∮ z in C(0,1), z⁻¹) = τ ∧
    follows (circleMap 0 1) 0 0 (2*π) (fun t => t * I) ∧ exp τ = 1 ∧ exp 0 = 1 := by
  refine ⟨by simpa [τ] using circleIntegral.integral_sub_center_inv 0 one_ne_zero,
    ⟨by fun_prop, fun t _ => by simp [circleMap]⟩,exp_two_pi_mul_I,exp_zero⟩
abbrev UnitLoopSheetChange := p093_l03

variable {A : List (ℤ × Track U)}

def definition_4_1_1 (A : List (ℤ × Track U)) (p : ℂ) := τ⁻¹ * Along A (poleAt p)
abbrev Winding {U} := @definition_4_1_1 U

lemma windIntegral (A : List (ℤ × Track U)) (z : ℂ) :
    Along A (poleAt z) = τ * Winding A z := by
  rw [Winding,definition_4_1_1,mul_inv_cancel_left₀ tau_ne]

lemma stopPoints (A : List (ℤ × Track U)) :
    ∃ S : Finset ℂ, ∀ w ∈ A, w.2.curve w.2.start ∈ S ∧ w.2.curve w.2.stop ∈ S := by
  classical
  induction A with
  | nil => exact ⟨∅, by simp⟩
  | cons w A ih =>
    obtain ⟨S,h⟩ := ih
    refine ⟨insert (w.2.curve w.2.start) (insert (w.2.curve w.2.stop) S),?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · simp
    · simp [(h v hv).1,(h v hv).2]

lemma traceSubset (A : List (ℤ × Track U)) : trace A ⊆ U :=
  iUnion₂_subset fun w _ => w.2.inside.image_subset

lemma individualTrace {w} (hw : w ∈ A) : w.2.trace ⊆ trace A :=
  fun _ h => mem_iUnion₂.mpr ⟨w,hw,h⟩

-- A closed representative may pass through the pole. Subtract an exact
-- polynomial differential interpolating the endpoint sheets of this presentation.
theorem proposition_4_1_2 (h : Cycle A) (n : p ∉ trace A) :
    ∃ k : ℤ, Winding A p = k := by
  classical
  obtain ⟨S,m⟩ := stopPoints A
  let P := Lagrange.interpolate S id (fun z => log (z-p))
  let f := fun z => P.derivative.eval z
  have d : Primitive (fun z => P.eval z) f U := fun z _ => P.hasDerivAt z
  have c : ContinuousOn f U := P.derivative.continuous.continuousOn
  have e : Along A f = 0 := corollary_3_2_6 h c d
  have q (w) (hw : w ∈ A) : ∃ k : ℤ, w.2.run (poleAt p) - w.2.run f = k * τ := by
    let T := w.2
    have N : p ∉ T.trace := fun j => n (individualTrace hw j)
    have v (x) (hx : x ∈ T.trace) (i : x ∈ S) : exp (P.eval x) = x-p := by
      have E : P.eval x = log (x-p) := Lagrange.eval_interpolate_at_node
        (fun z => log (z-p)) (injOn_id (s := (S:Set ℂ))) i
      rw [E,exp_log (sub_ne_zero.mpr (ne_of_mem_of_not_mem hx N))]
    have l := Pieces.lt T.path
    obtain ⟨F,H,E⟩ := p093_l32 l.le (p052_l28 T.path) N
      (v _ (mem_image_of_mem _ (left_mem_Icc.mpr l.le)) (m w hw).1)
    obtain ⟨k,K⟩ := exp_eq_exp_iff_exists_int.mp
      ((H.2 _ (right_mem_Icc.mpr l.le)).trans
      (v _ (mem_image_of_mem _ (right_mem_Icc.mpr l.le)) (m w hw).2).symm)
    refine ⟨k,?_⟩
    change Line T.curve T.start T.stop _ - Line T.curve T.start T.stop _ = _
    rw [p095_l03 T.path N H, theorem_3_2_3 T.path T.inside c d,K,E]
    unfold τ; ring
  have aux (B : List (ℤ × Track U)) (sub : B ⊆ A) :
      ∃ k : ℤ, Along B (poleAt p) - Along B f = k * τ := by
    induction B with
    | nil => exact ⟨0,by simp [p058_l113]⟩
    | cons w B ih =>
      obtain ⟨k,hk⟩ := q w (sub (by simp))
      obtain ⟨j,hj⟩ := ih (fun _ u => sub (by simp [u]))
      refine ⟨w.1*k+j,?_⟩
      change (w.1:ℂ)*w.2.run _ + Along B _ - ((w.1:ℂ)*w.2.run _ + Along B _) = _
      push_cast
      linear_combination (w.1:ℂ)*hk + hj
  obtain ⟨k,hk⟩ := aux A (by exact fun _ u => u)
  rw [e,sub_zero] at hk
  exact ⟨k,by rw [Winding,definition_4_1_1,hk,mul_comm _ τ,inv_mul_cancel_left₀ tau_ne]⟩
abbrev IntegerWinding := @proposition_4_1_2

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
