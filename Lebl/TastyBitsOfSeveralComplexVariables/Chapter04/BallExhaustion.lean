import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.BallCuts

/-!
# Exhaustion by concentric Euclidean balls

Exercise 4.4.17 asks for Theorem 4.4.5 on a ball. We isolate the two
steps of Lebl's exhaustion argument on pp. 144–145. At barred degree
one we approximate holomorphic differences. In higher degrees we make
the primitives agree exactly on successively larger open sets.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Set Filter Function Metric
open scoped Topology ContDiff
variable {n q : ℕ} {U : Set (Space n)} {a : Column n}

structure PrimitiveExhaustion (U : Set (Space n)) where
  stage : ℕ → Set (Space n)
  opened : ∀ k, IsOpen (stage k)
  compact : ∀ k, IsCompact (closure (stage k))
  nested : ∀ k, closure (stage k) ⊆ stage (k+1)
  covers : ⋃ k, stage k = U
  solve : ∀ k q (c : Column n), Cycle (stage (k+1)) (q+1) c → Boundary (stage k) (q+1) c
  approximate : ∀ k (f : Space n → ℂ), DifferentiableOn ℂ f (stage (k+1)) →
    ∀ ε : ℝ, 0 < ε → ∃ g, DifferentiableOn ℂ g U ∧ ∀ z ∈ stage k, ‖f z - g z‖ < ε

namespace PrimitiveExhaustion
variable (S : PrimitiveExhaustion U)

lemma mono : Monotone S.stage :=
  monotone_nat_of_le_succ fun k => subset_closure.trans (S.nested k)

lemma sub (k : ℕ) : S.stage k ⊆ U :=
  (subset_iUnion S.stage k).trans S.covers.subset

lemma solveOn (h : Cycle U (q+1) a) (k : ℕ) : ∃ b, primitive (S.stage k) q a b :=
  S.solve k q a (cycle_restrict h (S.sub _))

-- Correct by a holomorphic function with error below 2^(-k).
include S in
lemma first (op : IsOpen U) : Subsingleton (Dolbeault op 0 1) := by
  apply (first_iff op).mpr
  intro g smooth compatible
  obtain ⟨a,degreeOne,coeffs⟩ := one_column smooth
  have cycle := (cycle_one op degreeOne).mpr (by simp_rw [coeffs]; exact compatible)
  have start (k) : ∃ f, Solves (S.stage k) g f := by
    obtain ⟨b,reg,sol⟩ := S.solveOn cycle k
    exact ⟨b ∅,reg.1 _,fun i x hx => by simpa [db_single,coeffs] using sol {i} hx⟩
  let ok (k : ℕ) := Solves (S.stage (k+1)) g
  let small (k : ℕ) (b d : Space n → ℂ) := ∀ z ∈ S.stage k, ‖d z - b z‖ ≤ (1/2:ℝ)^k
  have step (k) (b) (hb : ok k b) : ∃ d, ok (k+1) d ∧ small k b d := by
    obtain ⟨d,hd⟩ := start (k+2)
    have diff := p145_l03 (S.opened (k+1))
      (solve_restrict hd (S.mono (Nat.le_succ _))) hb
    obtain ⟨F,hF,err⟩ := S.approximate k _ diff ((1/2:ℝ)^k) (by positivity)
    obtain ⟨result,bound⟩ := p145_l08 (S.opened (k+2)) hd (hF.mono (S.sub _)) err
    exact ⟨_,result,fun z hz => (bound z hz).le⟩
  obtain ⟨u,valid,close⟩ := iterate_sections (P := ok) (R := small) (start 1) step
  obtain ⟨F,solution,_⟩ := p145_l10 S.opened S.mono
    (fun k => solve_restrict (valid k) (S.mono (Nat.le_succ k))) close
  rw [S.covers] at solution
  exact ⟨F,solution⟩

-- At higher degree, solve for the discrepancy on stage k+1 and
-- multiply that primitive by a cutoff equal to one near stage k.
lemma matchPrevious (k : ℕ) {b d}
    (left : primitive (S.stage (k+2)) (q+1) a b)
    (right : primitive (S.stage (k+3)) (q+1) a d) :
    ∃ e, primitive (S.stage (k+3)) (q+1) a e ∧
      ∀ T, EqOn (e T) (b T) (S.stage k) := by
  have smallRight := restrict_primitive right (S.mono (Nat.le_succ (k+2)))
  have cycle : Cycle (S.stage (k+2)) (q+1) (b - d) := by
    refine ⟨graded_sub left.1 smallRight.1,fun T x hx => ?_⟩
    rw [db_sub (S.opened _) left.1 smallRight.1 T hx,left.2 T hx,smallRight.2 T hx,sub_self]
    rfl
  obtain ⟨correction,reg,eq⟩ := S.solve (k+1) _ _ cycle
  obtain ⟨χ,smooth,_,supportSub,one⟩ := exercise_4_3_1 (S.opened _) (S.compact k) (S.nested k)
  let e : Column n := fun T x => χ x * correction T x
  have degreeE : degree (S.stage (k+3)) q e := by
    refine ⟨fun T => (cutoff_product (S.opened _) (reg.1 T) smooth supportSub).contDiffOn,
      fun T wrong x _ => ?_⟩
    by_cases zero : χ x = 0
    · simp [e,zero]
    have inside := supportSub (subset_closure (show x ∈ support χ from zero))
    simp [e,reg.2 T wrong inside]
  have closed := db_cycle (S.opened _) degreeE
  refine ⟨d + db e,⟨grade_add right.1 closed.1,fun T x hx => ?_⟩,fun T x hx => ?_⟩
  · rw [db_add (S.opened _) right.1 closed.1 T hx,right.2 T hx,closed.2 T hx]; simp
  have localEq (R) : e R =ᶠ[𝓝 x] correction R := by
    filter_upwards [one x (subset_closure hx)] with y hy
    simp [e,hy]
  change d T x + db e T x = _
  rw [db_local localEq T,eq T (S.nested k (subset_closure hx))]
  simp

include S in
lemma higher (op : IsOpen U) : Subsingleton (Dolbeault op 0 (q+2)) := by
  apply (p139_l07 op).mpr
  intro c cycle
  -- The primitive on stage k+2 leaves room for solving the difference
  -- on stage k+1 before taking the cutoff near stage k.
  let good (k : ℕ) := primitive (S.stage (k+2)) (q+1) c
  let equal (k : ℕ) (b e : Column n) := ∀ T, EqOn (e T) (b T) (S.stage k)
  have step (k) (b) (hb : good k b) : ∃ e, good (k+1) e ∧ equal k b e := by
    obtain ⟨d,hd⟩ := S.solveOn cycle (k+3)
    exact S.matchPrevious k hb hd
  obtain ⟨u,valid,agree⟩ := iterate_sections (P := good) (R := equal)
    (S.solveOn cycle 2) step
  have solution := p144_l27 S.opened S.mono
    (fun k => restrict_primitive (valid k) (S.mono (Nat.le_add_right k 2))) agree
  rwa [S.covers] at solution

include S in
lemma vanish (op : IsOpen U) (p : ℕ) (positive : 1 ≤ q) : Subsingleton (Dolbeault op p q) := by
  apply (exercise_4_4_6 op).mp _ p
  match q with
  | 0 => omega
  | 1 => exact S.first op
  | _ + 2 => exact S.higher op

end PrimitiveExhaustion

namespace BallExhaustion
variable {w : Space n} {s r : ℝ}

lemma opened (w : Space n) (r : ℝ) : IsOpen (EuclideanBall w r) := by
  have eq : EuclideanBall w r = euclid n ⁻¹' ball (euclid n w) r := by
    ext z
    simp [EuclideanBall,p014_l09,mem_ball,dist_eq_norm_sub,← map_sub,norm_euclid]
  rw [eq]
  exact isOpen_ball.preimage (euclid n).continuous

lemma closedBallBound (w : Space n) (r : ℝ) :
    closure (EuclideanBall w r) ⊆ euclid n ⁻¹' closedBall (euclid n w) r := by
  apply closure_minimal _ (isClosed_closedBall.preimage (euclid n).continuous)
  intro z hz
  change dist (euclid n z) (euclid n w) ≤ r
  rw [dist_eq_norm_sub,← map_sub,norm_euclid]
  exact (show EuclideanLength (z-w) < r from hz).le

lemma compact (w : Space n) (r : ℝ) : IsCompact (closure (EuclideanBall w r)) :=
  ((euclid n).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (euclid n w) r)
    ).of_isClosed_subset isClosed_closure (closedBallBound w r)

lemma nested (w : Space n) (less : s < r) :
    closure (EuclideanBall w s) ⊆ EuclideanBall w r := by
  intro z hz
  have bound : dist (euclid n z) (euclid n w) ≤ s := closedBallBound w s hz
  rw [dist_eq_norm_sub,← map_sub,norm_euclid] at bound
  exact bound.trans_lt less

-- Enlarge all coordinate radii a little while keeping the corner of
-- the resulting polydisc in the ball.
lemma enclosePoint {x : Space n} (hx : x ∈ EuclideanBall w r) :
    ∃ b : Radius n, x ∈ definition_1_1_1 w b ∧ definition_1_1_1 w b ⊆ EuclideanBall w r := by
  let size (t : ℝ) := Real.sqrt (∑ i, (‖x i - w i‖ + t)^2)
  have start : size 0 < r := by simpa [EuclideanBall,p014_l09,p013_l45,size] using hx
  have cont : Continuous size := by unfold size; fun_prop
  obtain ⟨t,pos,small⟩ := ((eventually_mem_nhdsWithin (s := Ioi 0) (a := (0:ℝ))).and
    (cont.continuousWithinAt.eventually (gt_mem_nhds start))).exists
  have positive : 0 < t := pos
  let b : Radius n := ⟨fun i => ‖x i - w i‖ + t,fun _ => by positivity⟩
  refine ⟨b,fun i => mem_ball_iff_norm.mpr (lt_add_of_pos_right _ positive),fun y hy => ?_⟩
  refine lt_of_le_of_lt (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)) small
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_iff_norm.mp (hy i)).le 2

-- All local polydiscs have center w. Thus one finite Taylor sum
-- works uniformly on the compact closure of the smaller ball.
lemma approximate (less : s < r) {f : Space n → ℂ} (hol : DifferentiableOn ℂ f (EuclideanBall w r))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ P : Space n → ℂ, Differentiable ℂ P ∧ ∀ z ∈ EuclideanBall w s, ‖f z - P z‖ < ε := by
  let poly (J : Finset (MultiIndex n)) (z) := ∑ i ∈ J, p019_l30 (p022_l31 f w) w z i
  let uniform (K : Set (Space n)) := ∀ᶠ J in atTop, ∀ z ∈ K, ‖f z - poly J z‖ < ε
  have cover : uniform (closure (EuclideanBall w s)) := by
    -- A common sufficiently large finite index set works on a finite
    -- union of neighborhoods of the compact set.
    refine (compact w s).induction_on (p := uniform) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun _ _ hz => hz.elim
    · intro A B sub good
      exact good.mono fun _ bound z hz => bound z (sub hz)
    · intro A B left right
      filter_upwards [left,right] with J small big z hz
      exact hz.elim (small z) (big z)
    intro x hx
    obtain ⟨b,member,inside⟩ := enclosePoint (nested w less hx)
    obtain ⟨δ,hδ,fit⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ((box_open w b).mem_nhds member)
    refine ⟨closedBall x δ,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hδ),?_⟩
    have sum := (exercise_1_2_3 (ordinary w b) (of_joint (box_open _ _) (hol.mono inside))
      _ fit (isCompact_closedBall x δ)).1
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (hasSumUniformlyOn_iff_tendstoUniformlyOn.mp sum) ε pos] with J bound z hz
    simpa only [poly,dist_eq_norm] using bound z hz
  obtain ⟨J,good⟩ := cover.exists
  exact ⟨poly J,by unfold poly p019_l30 p018_l35; fun_prop,fun z hz => good z (subset_closure hz)⟩

lemma solve (positive : 0 < s) (less : s < r) (h : Cycle (EuclideanBall w r) (q+1) a) :
    Boundary (EuclideanBall w s) (q+1) a := by
  obtain ⟨b,solution⟩ := exercise_4_4_16 (p := 0) (a := fun _ => a) positive less (fun _ => h)
  let empty : Slot n 0 := ⟨∅,rfl⟩
  exact ⟨b.val empty,b.property empty,solution empty⟩

lemma exhaust (w : Space n) (pos : 0 < r) : Nonempty (PrimitiveExhaustion (EuclideanBall w r)) := by
  obtain ⟨radius,increasing,range,limit⟩ := exists_seq_strictMono_tendsto' pos
  have less (k) := increasing (Nat.lt_succ_self k)
  refine ⟨fun k => EuclideanBall w (radius k),fun k => opened _ _,fun k => compact _ _,
    fun k => nested w (less k),?_,fun k _ _ h => solve (range k).1 (less k) h,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨k,hk⟩ := mem_iUnion.mp hz
      exact (show EuclideanLength (z-w) < radius k from hk).trans (range k).2
    intro hz
    exact mem_iUnion.mpr (limit.eventually (lt_mem_nhds (show EuclideanLength (z-w) < r from hz))).exists
  intro k f d ε hε
  obtain ⟨P,hol,bound⟩ := approximate (less k) d hε
  exact ⟨P,hol.differentiableOn,bound⟩

end BallExhaustion

/-- Exercise 4.4.17. Every positive barred degree has zero Dolbeault
cohomology on a Euclidean ball, with arbitrary center and positive radius. -/
theorem exercise_4_4_17 (w : Space n) {r : ℝ} (pos : 0 < r) (p : ℕ) (positive : 1 ≤ q) :
    ∃ o : IsOpen (EuclideanBall w r), Subsingleton (Dolbeault o p q) := by
  obtain ⟨S⟩ := BallExhaustion.exhaust w pos
  exact ⟨BallExhaustion.opened w r,S.vanish _ p positive⟩

abbrev DolbeaultVanishingOnBalls := @exercise_4_4_17

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
