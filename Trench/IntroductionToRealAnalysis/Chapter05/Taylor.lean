import Trench.IntroductionToRealAnalysis.Chapter05.Chain
import Trench.IntroductionToRealAnalysis.Chapter02.EndpointTaylor

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Metric Real
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial)
variable {n k r : ℕ} {f : E n → ℝ} {x y : E n}

def slice (f : E n → ℝ) (i : Fin n) (z : E n) := part f z i

-- A branch at depth j represents an ordered derivative of order j.
def through : ℕ → (E n → ℝ) → E n → Prop
  | 0, f, x => DifferentiableAt ℝ f x
  | j+1, f, x => DifferentiableAt ℝ f x ∧ ∀ i, through j (slice f i) x

def leaves (P : (E n → ℝ) → Prop) : ℕ → (E n → ℝ) → Prop
  | 0, f => P f
  | j+1, f => ∀ i, leaves P j (slice f i)

theorem through.down (h : through k f x) (a : r ≤ k) : through r f x := by
  induction k generalizing r f with
  | zero => rwa [Nat.eq_zero_of_le_zero a]
  | succ k ih =>
    cases r with
    | zero => exact h.1
    | succ r => exact ⟨h.1,fun i => ih (h.2 i) (by omega)⟩

def definition_5_4_7 : ℕ → (E n → ℝ) → E n → E n → ℝ
  | 0, f, x, _ => f x
  | j+1, f, x, v => ∑ i, definition_5_4_7 j (slice f i) x v * v i

theorem p358_l69 (d : DifferentiableAt ℝ f x) (v : E n) :
    definition_5_4_7 1 f x v = fderiv ℝ f x v :=
  (expand d v).symm

theorem p358_l08 (x v : E n) (t : ℝ) (h : through k f (path x v t)) :
    HasDerivAt (fun z => definition_5_4_7 k f (path x v z) v)
      (definition_5_4_7 (k+1) f (path x v t) v) t := by
  induction k generalizing f with
  | zero => exact p356_l103 (pathDeriv x v t) h
  | succ k ih =>
    simp only [definition_5_4_7]
    exact HasDerivAt.fun_sum fun i _ => (ih (h.2 i)).mul_const _

def p361_l57 (f : E n → ℝ) (k : ℕ) (x y : E n) :=
  ∑ j ∈ Finset.range (k+1), definition_5_4_7 j f x (y-x)/(j.factorial:ℝ)

theorem endpointJet {F : ℕ → ℝ → ℝ}
    (h : ∀ j ≤ k, ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (F j) (F (j+1) t) t) :
    ∃ t ∈ Ioo (0:ℝ) 1, F 0 1 = (∑ j ∈ Finset.range (k+1), F j 0/(j.factorial:ℝ)) +
      F (k+1) t/((k+1).factorial:ℝ) := by
  have d (j) (a : j ≤ k) (t) (ht : t ∈ uIcc (0:ℝ) 1) :=
    h j a t (by simpa [uIcc_of_le zero_le_one] using ht)
  obtain ⟨t,ht,e⟩ := Chapter02.theorem_2_5_5 (F := F) (n := k) (a := 0) (b := 1)
    zero_ne_one (fun t ht => (d 0 (Nat.zero_le k) t ht).continuousAt.continuousWithinAt)
    (fun j a => (d j a _ left_mem_uIcc).continuousAt.continuousWithinAt)
    (fun j a t ht => d j a t (uIoo_subset_uIcc_self ht))
  refine ⟨t,by simpa [uIoo_of_lt zero_lt_one] using ht,?_⟩
  simpa [Chapter02.partialJet,Chapter02.p107_l35,add_comm] using sub_eq_iff_eq_add.mp e

theorem theorem_5_4_8_corrected (h : ∀ t ∈ Icc (0:ℝ) 1, through k f (path x (y-x) t)) :
    ∃ t ∈ Ioo (0:ℝ) 1, f y = p361_l57 f k x y +
      definition_5_4_7 (k+1) f (path x (y-x) t) (y-x)/((k+1).factorial:ℝ) := by
  let F := fun j t => definition_5_4_7 j f (path x (y-x) t) (y-x)
  obtain ⟨t,ht,e⟩ := endpointJet (k := k) (F := F)
    (fun j a t ht => p358_l08 x (y-x) t ((h t ht).down a))
  refine ⟨t,ht,?_⟩
  simpa [F,path,p361_l57,definition_5_4_7] using e

theorem theorem_5_4_8_counterexample :
    let f := fun x : E 2 => x 0
    let v : E 2 := !₂[1,0]
    (∀ x, through 1 f x) ∧ ∀ z, f v ≠ f 0 + definition_5_4_7 1 f 0 (v-v) +
      definition_5_4_7 2 f z v/2 := by
  intro f v
  have q (i : Fin 2) : slice f i = fun _ => axis i 0 := by
    funext x; exact (show HasLineDerivAt ℝ f (axis i 0) x (axis i) from
      ray x (axis i) 0).lineDeriv
  have w (i j : Fin 2) (x) : slice (slice f i) j x = 0 := by
    rw [q]; exact (show HasPartial (fun _ : E 2 => axis i 0) 0 x j from
      hasDerivAt_const _ _).lineDeriv
  constructor
  · intro x; refine ⟨by unfold f; fun_prop,fun i => ?_⟩
    rw [q]; exact differentiableAt_const _
  · intro z; simp only [definition_5_4_7,w]; norm_num [f,v]

theorem leafBounds {ε : ℝ} (e : 0 < ε)
    (c : leaves (fun g => ContinuousAt g x) k f) :
    ∀ᶠ y in 𝓝 x, leaves (fun g => |g y-g x| < ε) k f := by
  induction k generalizing f with
  | zero =>
    change ContinuousAt f x at c
    simpa [leaves,mem_ball,Real.dist_eq] using c.tendsto.eventually (ball_mem_nhds _ e)
  | succ k ih =>
    simp only [leaves] at *
    exact eventually_all.mpr fun i => ih (c i)

theorem exercise_5_4_17_corrected [NeZero n] {ε : ℝ} {v : E n} (e : 0 < ε) (p : v ≠ 0)
    (h : leaves (fun g => |g y-g x| < ε) k f) :
    |definition_5_4_7 k f y v-definition_5_4_7 k f x v| < (n:ℝ)^k*ε*‖v‖^k := by
  have a := norm_pos_iff.mpr p
  induction k generalizing f with
  | zero => simpa [definition_5_4_7,leaves] using h
  | succ k ih =>
    haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne n))
    simp only [definition_5_4_7,← Finset.sum_sub_distrib,← sub_mul]
    apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
    calc
      _ < ∑ _i : Fin n, ((n:ℝ)^k*ε*‖v‖^k)*‖v‖ := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _; rw [abs_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (boundCoord v i) (abs_nonneg _))
          (mul_lt_mul_of_pos_right (ih (h i)) a)
      _ = _ := by simp [pow_succ]; ring

theorem theorem_5_4_9 [NeZero n] (h : ∀ᶠ z in 𝓝 x, through k f z)
    (c : leaves (fun g => ContinuousAt g x) (k+1) f) :
    Tendsto (fun y => (f y-p361_l57 f (k+1) x y)/‖y-x‖^(k+1)) (𝓝[≠] x) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε e
  have np : 0 < (n:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))
  let η := ε*((k+1).factorial:ℝ)/(n:ℝ)^(k+1)
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨δ,d,u⟩ := Metric.mem_nhds_iff.mp (h.and (leafBounds hp c))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ d),self_mem_nhdsWithin] with y hy ne
  have w := sub_ne_zero.mpr (show y ≠ x from ne)
  have b (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : path x (y-x) t ∈ ball x δ := by
    rw [mem_ball,dist_eq_norm,path,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2)
      (by simpa [mem_ball,dist_eq_norm] using hy)
  obtain ⟨t,ht,q⟩ := theorem_5_4_8_corrected (x := x) (y := y) (k := k) (f := f)
    (fun t a => (u (b t a)).1)
  have a := exercise_5_4_17_corrected hp w (u (b t (Ioo_subset_Icc_self ht))).2
  have r : (n:ℝ)^(k+1)*η = ε*((k+1).factorial:ℝ) := by unfold η; field_simp
  rw [r] at a
  rw [Real.dist_eq,sub_zero,q,p361_l57,p361_l57,Finset.sum_range_succ _ (k+1),
    add_sub_add_left_eq_sub,← sub_div,abs_div,abs_div,abs_of_nonneg (by positivity :
      0 ≤ ((k+1).factorial:ℝ)),abs_of_nonneg (by positivity : 0 ≤ ‖y-x‖^(k+1)),
    div_lt_iff₀ (pow_pos (norm_pos_iff.mpr w) _),div_lt_iff₀ (by positivity)]
  exact a.trans_eq (by ring)

theorem p362_l41_counterexample (ε : ℝ) (e : 0 < ε) :
    let g := fun _ : E 2 => (0:ℝ)
    (∀ x, through 0 g x) ∧ leaves (fun h => ContinuousAt h 0) 1 g ∧
    leaves (fun h => |h 0-h 0| < ε) 1 g ∧
    ¬ |definition_5_4_7 1 g 0 (0-0)-definition_5_4_7 1 g 0 (0-0)| <
      (2:ℝ)^1*ε*‖(0:E 2)-0‖^1 := by
  intro g
  have z (i : Fin 2) : slice g i = fun _ => 0 := by
    funext x
    exact (show HasPartial g 0 x i from hasDerivAt_const _ _).lineDeriv
  exact ⟨fun _ => differentiableAt_const _,fun i => by rw [z]; exact continuousAt_const,
    fun i => by simpa [leaves] using e,by simp⟩

abbrev OrderedHigherDifferential := @definition_5_4_7 -- 358:51-68
abbrev FirstOrderIsTheTotalDifferential := @p358_l69 -- 358:69-70
abbrev AllOrdersAlongOneLine := @p358_l08 -- 358:8-50
abbrev TaylorPolynomialAtTheBase := @p361_l57 -- 361:57-72
abbrev ChordTaylorWithCorrectDisplacement := @theorem_5_4_8_corrected -- 360:33-361:7
abbrev ZeroDisplacementLosesLinearTerm := @theorem_5_4_8_counterexample -- 360:33-49
abbrev OrderedEntryBoundAwayFromZero := @exercise_5_4_17_corrected -- 368:58-59
abbrev PeanoRemainderFromTopPartials := @theorem_5_4_9 -- 362:3-54
abbrev StrictEstimateAtTheCenterFails := @p362_l41_counterexample -- 362:41-54

end Trench.IntroductionToRealAnalysis.Chapter05
