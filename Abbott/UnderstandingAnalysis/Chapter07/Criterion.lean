import Abbott.UnderstandingAnalysis.Chapter07.Darboux
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

theorem sumBounds (h : RiemannIntegrable f a b) (hp : IntervalPartition a b n p) :
    (∫ z in a..b, f z) ∈ Icc (LowerSum f n p) (UpperSum f n p) := by
  obtain ⟨ha,hb,_⟩ := riemannFacts h
  obtain ⟨l,_,u⟩ := exercise_7_2_1 ha hb hp
  obtain ⟨e,v⟩ := darbouxValues h
  rw [e,v] at u; exact ⟨l.trans_eq v,u⟩

theorem exercise_7_2_3_a (hab : a < b) (hb : GloballyBoundedOn f (Icc a b)) :
    RiemannIntegrable f a b ↔ ∃ (N : ℕ → ℕ) (P : ℕ → ℕ → ℝ),
    (∀ k, IntervalPartition a b (N k) (P k)) ∧
    Tendsto (fun k => UpperSum f (N k) (P k) - LowerSum f (N k) (P k)) atTop (𝓝 0) := by
  rw [theorem_7_2_8 hab hb]
  constructor
  · intro h
    choose N P r s using fun k : ℕ => h (1/(k+1:ℝ)) (by positivity)
    exact ⟨N,P,r,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k => sub_nonneg.mpr
        (definition_7_2_1 hb (r k)).2) (fun k => (s k).le)⟩
  rintro ⟨N,P,r,s⟩ e he
  obtain ⟨k,hk⟩ := (s.eventually (gt_mem_nhds he)).exists
  exact ⟨_,_,r k,hk⟩
abbrev SequentialCriterion := @exercise_7_2_3_a

theorem exercise_7_2_3_a_limits (h : RiemannIntegrable f a b) {N : ℕ → ℕ} {P : ℕ → ℕ → ℝ}
    (r : ∀ k, IntervalPartition a b (N k) (P k))
    (s : Tendsto (fun k => UpperSum f (N k) (P k) - LowerSum f (N k) (P k)) atTop (𝓝 0)) :
    Tendsto (fun k => UpperSum f (N k) (P k)) atTop (𝓝 (∫ z in a..b, f z)) ∧
    Tendsto (fun k => LowerSum f (N k) (P k)) atTop (𝓝 (∫ z in a..b, f z)) := by
  have v := fun k => sumBounds h (r k)
  constructor <;> rw [Metric.tendsto_nhds] <;> intro e he <;>
    filter_upwards [s.eventually (gt_mem_nhds he)] with k hk <;>
    rw [Real.dist_eq,abs_lt] <;> constructor <;> linarith [(v k).1,(v k).2]
abbrev SumLimits := @exercise_7_2_3_a_limits

theorem exercise_7_2_3_c : HasRiemannIntegral id 0 1 (1/2) :=
  (riemannIntegral_iff (continuousPiece zero_lt_one continuousOn_id)).mpr (by
    simp only [id_eq]; rw [integral_id]; norm_num)
abbrev IdentityIntegral := @exercise_7_2_3_c

theorem exercise_7_2_4 (hb : GloballyBoundedOn f (Icc a b)) (hp : IntervalPartition a b n p)
    (e : LowerSum f n p = UpperSum f n p) :
    HasRiemannIntegral f a b (LowerSum f n p) ∧ ∀ z ∈ Icc a b, f z = f a := by
  have ab : a < b := by
    have k (i : ℕ) (hi : i ≤ n) : a ≤ p i := by
      induction i with
      | zero => exact hp.2.1.ge
      | succ i ih => exact (ih (by omega)).trans (hp.2.2.2 i hi).le
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hp.1.ne'
    exact (k j (by omega)).trans_lt ((hp.2.2.2 j (by omega)).trans_eq (by change p j.succ = b; rw [← hj,hp.2.2.1]))
  have h := (theorem_7_2_8 ab hb).mpr (fun ε he => ⟨n,p,hp,by rwa [← e,sub_self]⟩)
  have v := sumBounds h hp
  refine ⟨(riemannIntegral_iff h).mpr (le_antisymm v.1 (v.2.trans_eq e.symm)),?_⟩
  have eq (i : ℕ) (hi : i < n) (z : ℝ) (hz : z ∈ Icc (p i) (p (i+1))) :
      f z = f (p i) := by
    have k := hp.2.2.2 i hi
    have l (z : ℝ) (hz : z ∈ Icc (p i) (p (i+1))) :
        TaggedSum f n p (Function.update p i z) = LowerSum f n p := by
      have t : TagsOn n p (Function.update p i z) := by
        intro j hj
        by_cases q : j = i
        · subst j; simpa
        simp [Function.update_of_ne q,(hp.2.2.2 j hj).le]
      have w := taggedBetween hb hp t
      exact le_antisymm (w.2.trans_eq e.symm) w.1
    have w := (l z hz).trans (l _ (left_mem_Icc.mpr k.le)).symm
    unfold TaggedSum at w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi),
        ← Finset.add_sum_erase (Finset.range n) (fun j => (p (j+1)-p j)*f (Function.update p i (p i) j)) (Finset.mem_range.mpr hi)] at w
    simp only [Function.update_self] at w
    apply mul_left_cancel₀ (sub_ne_zero.mpr k.ne')
    apply add_right_cancel (b := ∑ j ∈ (Finset.range n).erase i, (p (j+1)-p j)*f (Function.update p i z j))
    rw [w]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have aux (i : ℕ) (hi : i ≤ n) : ∀ z ∈ Icc a (p i), f z = f a := by
    induction i with
    | zero => simp [hp.2.1]
    | succ i ih =>
      intro z hz
      rcases le_total z (p i) with k|k
      · exact ih (by omega) z ⟨hz.1,k⟩
      exact (eq i hi z ⟨k,hz.2⟩).trans (ih (by omega) _ ⟨by
        have u (j : ℕ) (hj : j ≤ n) : a ≤ p j := by
          induction j with
          | zero => exact hp.2.1.ge
          | succ j ij => exact (ij (by omega)).trans (hp.2.2.2 j hj).le
        exact u i (by omega),le_rfl⟩)
  simpa [hp.2.2.1] using aux n le_rfl
abbrev ExactPartition := @exercise_7_2_4

end Abbott.UnderstandingAnalysis.Chapter07
