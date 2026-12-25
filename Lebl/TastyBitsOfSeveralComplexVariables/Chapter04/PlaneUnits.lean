import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.PlaneExhaustion
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Logarithms
import Mathlib.Analysis.Complex.Tietze

/-!
# Factoring plane units for Exercise 4.6.6

A holomorphic unit near a compact plane set can be written there as
a quotient of continuous units on two prescribed sets if each linear
factor with zero outside the compact set admits such a factorization.
Use Runge approximation (Theorem B.30) and extend the logarithm of the
small error by Tietze. The two applications are pasting compact pieces
and extending transition functions along an exhaustion.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.PlaneUnits
open Chapter01 PlaneExhaustion AppendixB AppendixB.Runge Complex Set Filter Metric
open scoped Topology
open Polynomial
variable {K L S V : Set ℂ} {f g : ℂ → ℂ}

def UnitOn (K : Set ℂ) (f : ℂ → ℂ) := ContinuousOn f K ∧ ∀ z ∈ K, f z ≠ 0

def Splits (K L S : Set ℂ) (f : ℂ → ℂ) :=
  ∃ a b, UnitOn K a ∧ UnitOn L b ∧ EqOn f (fun z => a z / b z) S

lemma left (hf : UnitOn K f) : Splits K L S f :=
  ⟨f,fun _ => 1,hf,⟨continuousOn_const,fun _ _ => one_ne_zero⟩,fun _ _ => (div_one _).symm⟩

lemma right (hf : UnitOn L f) : Splits K L S f :=
  ⟨fun _ => 1,fun z => (f z)⁻¹,⟨continuousOn_const,fun _ _ => one_ne_zero⟩,
    ⟨hf.1.inv₀ hf.2,fun z h => inv_ne_zero (hf.2 z h)⟩,fun _ _ => by simp⟩

lemma multiply (hf : Splits K L S f) (hg : Splits K L S g) :
    Splits K L S (fun z => f z * g z) := by
  obtain ⟨a,b,da,db,ratioF⟩ := hf
  obtain ⟨c,d,dc,dd,ratioG⟩ := hg
  refine ⟨fun z => a z * c z,fun z => b z * d z,
    ⟨da.1.mul dc.1,fun z h => mul_ne_zero (da.2 z h) (dc.2 z h)⟩,
    ⟨db.1.mul dd.1,fun z h => mul_ne_zero (db.2 z h) (dd.2 z h)⟩,fun z h => ?_⟩
  dsimp only
  rw [ratioF h,ratioG h,div_mul_div_comm]

lemma inverse (hf : Splits K L S f) : Splits K L S (fun z => (f z)⁻¹) := by
  obtain ⟨a,b,da,db,e⟩ := hf
  refine ⟨fun z => (a z)⁻¹,fun z => (b z)⁻¹,
    ⟨da.1.inv₀ da.2,fun z h => inv_ne_zero (da.2 z h)⟩,
    ⟨db.1.inv₀ db.2,fun z h => inv_ne_zero (db.2 z h)⟩,fun z h => ?_⟩
  simp [e h,div_eq_mul_inv,mul_comm]

lemma congr (hf : Splits K L S f) (e : EqOn g f S) : Splits K L S g := by
  obtain ⟨a,b,da,db,h⟩ := hf
  exact ⟨a,b,da,db,e.trans h⟩

-- On the unit disc about one the principal logarithm is continuous.
lemma near_one (closed : IsClosed S) (cont : ContinuousOn f S)
    (near : ∀ z ∈ S, ‖f z - 1‖ < 1) : Splits K L S f := by
  have slit (z) (hz : z ∈ S) : f z ∈ slitPlane :=
    ball_one_subset_slitPlane (mem_ball.mpr (by rw [dist_eq_norm]; exact near z hz))
  let F : C(S,ℂ) := ⟨_,continuousOn_iff_continuous_restrict.mp (cont.clog slit)⟩
  obtain ⟨g,extendsLog⟩ := ContinuousMap.exists_restrict_eq closed F
  refine congr (left (f := fun z => exp (g z)) ⟨g.continuous.cexp.continuousOn,
    fun _ _ => exp_ne_zero _⟩) ?_
  intro z hz
  have h : g z = log (f z) := DFunLike.congr_fun extendsLog ⟨z,hz⟩
  exact (h ▸ exp_log (slitPlane_ne_zero (slit z hz))).symm

lemma polynomial (nonempty : S.Nonempty)
    (linear : ∀ a ∉ S, Splits K L S (fun z => z - a))
    (P : ℂ[X]) (nz : ∀ z ∈ S, P.eval z ≠ 0) :
    Splits K L S (fun z => P.eval z) := by
  have product (m : Multiset ℂ) (c : ℂ)
      (unit : ∀ z ∈ S, (C c * (m.map (fun a => X - C a)).prod).eval z ≠ 0) :
      Splits K L S (fun z => (C c * (m.map (fun a => X - C a)).prod).eval z) := by
    induction m using Multiset.induction_on with
    | empty =>
      obtain ⟨z,hz⟩ := nonempty
      simp only [Multiset.map_zero,Multiset.prod_zero,mul_one,eval_C] at unit ⊢
      exact left ⟨continuousOn_const,fun _ _ => unit z hz⟩
    | @cons a m ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,mul_left_comm (C c) (X - C a),
        eval_mul,eval_sub,eval_X,eval_C] at unit ⊢
      apply multiply
      · apply linear a
        intro ha
        exact unit a ha (by simp)
      simp only [eval_mul,eval_C] at ih
      exact ih fun z hz => right_ne_zero_of_mul (unit z hz)
  have eq := (IsAlgClosed.splits P).eq_prod_roots
  nth_rw 1 [eq] at nz
  conv => arg 4; ext; rw [eq]
  exact product _ _ nz

lemma fraction {R : ℂ → ℂ} (r : RationalWithPoles (outside V) R) :
    ∃ P Q : ℂ[X], (∀ z ∈ V, Q.eval z ≠ 0) ∧ ∀ z ∈ V, R z = P.eval z / Q.eval z := by
  induction r with
  | constant c => exact ⟨C c,1,by simp,by simp⟩
  | variableTerm => exact ⟨X,1,by simp,by simp⟩
  | fraction b hb =>
    refine ⟨1,C b - X,fun z hz => ?_,by simp⟩
    rw [eval_sub,eval_C,eval_X]
    exact sub_ne_zero.mpr fun e => hb ⟨z,hz,congrArg _ e.symm⟩
  | add _ _ first second =>
    obtain ⟨P,Q,nonzeroQ,firstRatio⟩ := first
    obtain ⟨A,B,nonzeroB,secondRatio⟩ := second
    refine ⟨P * B + A * Q,Q * B,fun z hz => ?_,fun z hz => ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero (nonzeroQ z hz) (nonzeroB z hz)
    dsimp only
    rw [firstRatio z hz,secondRatio z hz,eval_add,eval_mul,eval_mul,eval_mul]
    field_simp [nonzeroQ z hz,nonzeroB z hz]
  | mul _ _ first second =>
    obtain ⟨P,Q,nonzeroQ,firstRatio⟩ := first
    obtain ⟨A,B,nonzeroB,secondRatio⟩ := second
    refine ⟨P*A,Q*B,fun z hz => ?_,fun z hz => ?_⟩
    · rw [eval_mul]
      exact mul_ne_zero (nonzeroQ z hz) (nonzeroB z hz)
    dsimp only
    rw [firstRatio z hz,secondRatio z hz,eval_mul,eval_mul,div_mul_div_comm]

lemma split (compact : IsCompact S)
    (linear : ∀ a ∉ S, Splits K L S (fun z => z - a))
    (op : IsOpen V) (sub : S ⊆ V) (hol : DifferentiableOn ℂ f V)
    (nonzero : ∀ z ∈ V, f z ≠ 0) : Splits K L S f := by
  rcases S.eq_empty_or_nonempty with empty|nonempty
  · exact congr (left (f := fun _ => 1) ⟨continuousOn_const,fun _ _ => one_ne_zero⟩)
      (by simp [empty])
  obtain ⟨a,ha,minimum⟩ := compact.exists_isMinOn nonempty (hol.continuousOn.norm.mono sub)
  obtain ⟨R,poles,errorBound⟩ := theorem_B_30 op (A := outside V) Subset.rfl
    (fun x hx => ⟨x,mem_connectedComponentIn hx,hx⟩) hol (norm_pos_iff.mpr (nonzero a (sub ha))) compact sub
  have close (z) (hz : z ∈ S) : ‖R z - f z‖ < ‖f z‖ := (errorBound _ hz).trans_le (minimum hz)
  have nonzeroR (z) (hz : z ∈ S) : R z ≠ 0 := by
    intro zero
    have h := close z hz
    simp [zero] at h
  have relativeError : Splits K L S (fun z => R z / f z) := by
    refine near_one compact.isClosed (((rational_hol poles).continuousOn.mono sub).div
      (hol.continuousOn.mono sub) (fun z hz => nonzero z (sub hz))) ?_
    intro z hz
    rw [div_sub_one (nonzero z (sub hz)),norm_div,div_lt_iff₀ (norm_pos_iff.mpr (nonzero z (sub hz))),one_mul]
    exact close z hz
  obtain ⟨P,Q,nonzeroQ,eq⟩ := fraction poles
  have nonzeroP (z) (hz : z ∈ S) : P.eval z ≠ 0 := by
    intro zero
    apply nonzeroR z hz
    rw [eq _ (sub hz),zero,zero_div]
  have rational : Splits K L S R := by
    apply congr (multiply (polynomial nonempty linear P nonzeroP)
      (inverse (polynomial nonempty linear Q fun z hz => nonzeroQ z (sub hz))))
    intro z hz
    rw [eq _ (sub hz),div_eq_mul_inv]
  apply congr (multiply rational (inverse relativeError))
  intro z hz
  dsimp only
  field_simp [nonzeroR z hz,nonzero z (sub hz)]

-- Closed stages for every open V, including the entire plane.
def core (V : Set ℂ) (k : ℕ) : Set ℂ :=
  {z | ‖z‖ ≤ radius k ∧ ∀ w ∉ V, (radius k)⁻¹ ≤ dist z w}

lemma compact_core (V : Set ℂ) (k) : IsCompact (core V k) := by
  apply (isCompact_closedBall (0 : ℂ) (radius k)).of_isClosed_subset
  · unfold core
    simp only [setOf_and,setOf_forall]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_id.dist continuous_const))
  exact fun _ h => mem_closedBall_zero_iff.mpr h.1

lemma in_domain (V : Set ℂ) (k) : core V k ⊆ V := by
  intro z hz
  by_contra h
  have wrong := hz.2 z h
  rw [dist_self] at wrong
  exact (inv_pos.mpr (positive k)).not_ge wrong

lemma nested_core (V : Set ℂ) (k) : core V k ⊆ core V (k + 1) := by
  have lt : radius k < radius (k+1) := by simp [radius]
  exact fun _ h => ⟨h.1.trans lt.le,fun w hw =>
    (inv_strictAnti₀ (positive k) lt).le.trans (h.2 w hw)⟩

lemma covers_core (o : IsOpen V) (z) (hz : z ∈ V) : ∃ k, core V k ∈ 𝓝 z := by
  by_cases h : Vᶜ.Nonempty
  · obtain ⟨k,hk⟩ := mem_iUnion.mp (show z ∈ ⋃ k, stage V k by rw [covers o h]; exact hz)
    refine ⟨k,mem_of_superset ((opened V k).mem_nhds hk) ?_⟩
    exact fun _ hy => ⟨hy.1.le,fun _ hw => hy.2.le.trans (infDist_le_dist_of_mem
      (show _ ∈ Vᶜ from hw))⟩
  obtain ⟨k,large⟩ := exists_nat_gt ‖z‖
  exact ⟨k,mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
    (large.trans (lt_add_one _)))) fun _ hy => ⟨(mem_ball_zero_iff.mp hy).le,
      fun w hw => (h ⟨w,hw⟩).elim⟩⟩

-- Move an exterior zero to infinity or into the complement of V.
-- In either case the discrepancy has a continuous logarithm on the core.
lemma linear_core (V : Set ℂ) (k) (a : ℂ) (ha : a ∉ core V k) :
    Splits V V (core V k) (fun z => z - a) := by
  by_cases beyond : radius k < ‖a‖
  · have na := norm_pos_iff.mp ((positive k).trans beyond)
    apply congr (multiply (left (f := fun _ => -a) ⟨continuousOn_const, fun _ _ => neg_ne_zero.mpr na⟩)
      (near_one (compact_core V k).isClosed
        (f := fun z => 1 - z / a) (by fun_prop) ?_))
    · intro z _
      dsimp only
      field_simp
      ring
    intro z hz
    rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_div,div_lt_one (norm_pos_iff.mpr na)]
    exact hz.1.trans_lt beyond
  have close : ¬ ∀ w ∉ V, (radius k)⁻¹ ≤ dist a w := fun h => ha ⟨le_of_not_gt beyond,h⟩
  push Not at close
  obtain ⟨b,hb,distanceBound⟩ := close
  have nonzeroOnV (z) (hz : z ∈ V) : z - b ≠ 0 := sub_ne_zero.mpr (fun e => hb (e ▸ hz))
  have nonzeroOnCore (z) (hz : z ∈ core V k) := nonzeroOnV z (in_domain V k hz)
  apply congr (multiply (left (f := fun z => z - b) ⟨by fun_prop,nonzeroOnV⟩)
    (near_one (compact_core V k).isClosed
      (f := fun z => 1 - (a-b) / (z-b))
      (continuousOn_const.sub (continuousOn_const.div (by fun_prop) nonzeroOnCore)) ?_))
  · intro z hz
    dsimp only
    field_simp [nonzeroOnCore z hz]
    ring
  intro z hz
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_div,div_lt_one (norm_pos_iff.mpr (nonzeroOnCore z hz)),
    ← dist_eq_norm,← dist_eq_norm]
  exact distanceBound.trans_le (hz.2 b hb)

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.PlaneUnits
