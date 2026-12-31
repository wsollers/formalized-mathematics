import Wilansky.TopologyForAnalysis.Chapter09.Category
import Wilansky.TopologyForAnalysis.Chapter10.Summable
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Data.Finset.Max

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology Chapter09 Chapter10

-- Row n has n+1 places. The width bound may depend on the vector,
-- but not on the row.
abbrev RowIndex := Σ n : ℕ, Fin (n+1)

private def active (x : SummableSpace RowIndex) (n : ℕ) : Finset (Fin (n+1)) := by
  classical
  exact Finset.univ.filter fun j => x ⟨n,j⟩ ≠ 0

private theorem active_iff (x : SummableSpace RowIndex) (n : ℕ) (j : Fin (n+1)) :
    j ∈ active x n ↔ x ⟨n,j⟩ ≠ 0 := by simp [active]

def boundedRowWidth : Submodule ℝ (SummableSpace RowIndex) where
  carrier := {x | ∃ k : ℕ, ∀ n, (active x n).card ≤ k}
  zero_mem' := ⟨0,fun n => by simp [active]⟩
  add_mem' := by
    rintro x y ⟨k,hx⟩ ⟨l,hy⟩
    refine ⟨k+l,fun n => ?_⟩
    have sub : active (x+y) n ⊆ active x n ∪ active y n := by
      intro j hit
      rw [Finset.mem_union,active_iff,active_iff]
      by_contra! zero
      exact (active_iff _ _ _).mp hit (by simp [zero.1,zero.2])
    exact (Finset.card_le_card sub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (hx n) (hy n)))
  smul_mem' := by
    rintro a x ⟨k,hx⟩
    refine ⟨k,fun n => (Finset.card_le_card ?_).trans (hx n)⟩
    intro j hit
    exact (active_iff _ _ _).mpr fun zero => (active_iff _ _ _).mp hit (by simp [zero])

private def unitEntry (i : RowIndex) : boundedRowWidth :=
  ⟨lp.single 1 i 1,by
    refine ⟨1,fun n => Finset.card_le_one.mpr ?_⟩
    have atIndex (j : Fin (n+1)) (hit : j ∈ active (lp.single 1 i 1) n) :
        (⟨n,j⟩ : RowIndex) = i :=
      Classical.byContradiction fun ne => (active_iff _ _ _).mp hit (lp.single_apply_ne _ _ _ ne)
    intro j hj k hk
    simpa using (atIndex j hj).trans (atIndex k hk).symm⟩

private theorem rowsMeagre : IsMeagre (univ : Set boundedRowWidth) := by
  let H := fun i : RowIndex => {x : boundedRowWidth | x.val i = 0}
  have thin (i : RowIndex) : IsNowhereDense (H i) := by
    have closed : IsClosed (H i) := isClosed_eq
      ((lp.lipschitzWith_one_eval (E := fun _ : RowIndex => ℝ) 1 i).continuous.comp
        continuous_subtype_val) continuous_const
    rw [closed.isNowhereDense_iff]
    apply eq_empty_iff_forall_notMem.mpr
    intro x hit
    have zero : x.val i = 0 := show x ∈ H i from interior_subset hit
    have path : Tendsto (fun t : ℝ => x + t • unitEntry i) (𝓝[≠] 0) (𝓝 x) := by
      have cont : Continuous (fun t : ℝ => x + t • unitEntry i) := by fun_prop
      exact (show Tendsto (fun t : ℝ => x + t • unitEntry i) (𝓝 0) (𝓝 x) by
        simpa using cont.tendsto 0).mono_left nhdsWithin_le_nhds
    have insideEventually : ∀ᶠ t : ℝ in 𝓝[≠] 0, x + t • unitEntry i ∈ H i :=
      path.eventually_mem (mem_interior_iff_mem_nhds.mp hit)
    obtain ⟨t,inside,ne⟩ := (insideEventually.and (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from
      self_mem_nhdsWithin)).exists
    change x.val i + t * (unitEntry i).val i = 0 at inside
    exact ne (by simpa [zero,unitEntry,lp.single_apply_self] using inside)
  apply (isMeagre_iUnion fun i => (thin i).isMeagre).mono
  intro x _
  obtain ⟨k,bound⟩ := x.property
  by_contra missed
  have all : active x.val k = Finset.univ := by
    refine Finset.eq_univ_of_forall fun j => (active_iff _ _ _).mpr fun zero => ?_
    exact missed (mem_iUnion.mpr ⟨⟨k,j⟩,zero⟩)
  have impossible := bound k
  rw [all,Finset.card_univ,Fintype.card_fin] at impossible
  exact Nat.not_succ_le_self _ impossible

-- A selector supports a closed copy of a Banach space inside boundedRowWidth.
private def selectedRows (pick : ∀ n : ℕ, Fin (n+1)) : Submodule ℝ (SummableSpace RowIndex) where
  carrier := {x | ∀ n j, j ≠ pick n → x ⟨n,j⟩ = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro x y hx hy n j ne
    simp [hx n j ne,hy n j ne]
  smul_mem' := fun _ _ hx n j ne => by simp [hx n j ne]

private theorem spikeBound (p : Seminorm ℝ boundedRowWidth) (lower : LowerSemicontinuous p) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, p (unitEntry i) ≤ M := by
  have best (n : ℕ) : ∃ k : Fin (n+1), ∀ j : Fin (n+1),
      p (unitEntry ⟨n,j⟩) ≤ p (unitEntry ⟨n,k⟩) := by
    obtain ⟨k,_,maximum⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin (n+1) => p (unitEntry ⟨n,j⟩)) Finset.univ_nonempty
    exact ⟨k,fun j => maximum j (Finset.mem_univ j)⟩
  choose pick maximal using best
  let S := selectedRows pick
  have selected (x : SummableSpace RowIndex) :
      x ∈ S ↔ ∀ n j, j ≠ pick n → x ⟨n,j⟩ = 0 := Iff.rfl
  have closed : IsClosed (S : Set (SummableSpace RowIndex)) := by
    apply isClosed_of_closure_subset
    intro x near
    apply (selected x).mpr
    intro n j ne
    exact closure_minimal (t := {y : SummableSpace RowIndex | y ⟨n,j⟩ = 0})
      (fun y hy => (selected y).mp hy n j ne)
      (isClosed_eq (lp.lipschitzWith_one_eval (E := fun _ : RowIndex => ℝ) 1
        ⟨n,j⟩).continuous continuous_const) near
  haveI : CompleteSpace S := closed.isComplete.completeSpace_coe
  have sub : S ≤ boundedRowWidth := by
    intro x hx
    refine ⟨1,fun n => Finset.card_le_one.mpr ?_⟩
    have eq (j : Fin (n+1)) (hit : j ∈ active x n) : j = pick n :=
      Classical.byContradiction fun ne => (active_iff _ _ _).mp hit ((selected x).mp hx n j ne)
    exact fun j hj k hk => (eq j hj).trans (eq k hk).symm
  let includeRow : S →ₗ[ℝ] boundedRowWidth := Submodule.inclusion sub
  have cont : Continuous includeRow :=
    continuous_subtype_val.subtype_mk (fun x : S => sub x.property)
  let q : Seminorm ℝ S := p.comp includeRow
  have continuous : Continuous q := by
    apply q.continuous_of_lowerSemicontinuous
    exact lowerSemicontinuous_iff_isClosed_preimage.mpr fun b => (lower.isClosed_preimage b).preimage cont
  obtain ⟨δ,positive,small⟩ := Metric.mem_nhds_iff.mp
    ((Seminorm.continuous_iff (p := q) zero_lt_one).mp continuous)
  let t := δ / 2
  have pos : 0 < t := half_pos positive
  refine ⟨1 / t,by positivity,?_⟩
  rintro ⟨n,j⟩
  apply (maximal n j).trans
  let e : S := ⟨lp.single 1 ⟨n,pick n⟩ 1,by
    apply (selected _).mpr
    intro m k ne
    apply lp.single_apply_ne
    intro equal
    have same : m = n := congrArg Sigma.fst equal
    subst m
    exact ne (by simpa using equal)⟩
  have unit : ‖e‖ = 1 := by
    change ‖(lp.single 1 ⟨n,pick n⟩ 1 : SummableSpace RowIndex)‖ = 1
    rw [lp.norm_single zero_lt_one,norm_one]
  have within : t • e ∈ Metric.ball (0 : S) δ := by
    rw [Metric.mem_ball,dist_zero_right,norm_smul,unit,mul_one,Real.norm_eq_abs,abs_of_pos pos]
    exact half_lt_self positive
  have estimate := q.mem_ball_zero.mp (small within)
  rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos pos,mul_comm] at estimate
  exact (le_div_iff₀ pos).mpr estimate.le

private theorem rowsBarrelled : BarrelledSpace ℝ boundedRowWidth := by
  constructor
  intro p lower
  obtain ⟨M,positive,bound⟩ := spikeBound p lower
  have estimate (x : boundedRowWidth) : p x ≤ ‖x‖ * M := by
    let term (i : RowIndex) := x.val i • unitEntry i
    have finiteBound (s : Finset RowIndex) : p (∑ i ∈ s, term i) ≤ (∑ i ∈ s, |x.val i|) * M := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s fresh ih =>
        rw [Finset.sum_insert fresh,Finset.sum_insert fresh,add_mul]
        apply (map_add_le_add p _ _).trans
        refine add_le_add ?_ ih
        rw [show term i = x.val i • unitEntry i from rfl,map_smul_eq_mul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _)
    have limit : HasSum term x := by
      change Tendsto (fun s : Finset RowIndex => ∑ i ∈ s, term i) atTop (𝓝 x)
      apply tendsto_subtype_rng.mpr
      have same (i : RowIndex) : (term i).val = lp.single 1 i (x.val i) := by
        change x.val i • (lp.single 1 i 1 : SummableSpace RowIndex) = _
        rw [← lp.single_smul,smul_eq_mul,mul_one]
      change Tendsto (fun s : Finset RowIndex => boundedRowWidth.subtype (∑ i ∈ s, term i))
        atTop (𝓝 x.val)
      simp only [map_sum,Submodule.subtype_apply,same]
      exact lp.hasSum_single (by simp) x.val
    refine (lower.isClosed_preimage (‖x‖ * M)).mem_of_tendsto limit (Eventually.of_forall fun s => ?_)
    have sums := ((p218_l09_iff _).mp (lp.memℓp x.val)).2
    have total : ∑ i ∈ s, |x.val i| ≤ ‖x.val‖ := by
      rw [p218_l10]
      exact sums.sum_le_tsum s (fun _ _ => abs_nonneg _)
    exact (finiteBound s).trans (mul_le_mul_of_nonneg_right total positive)
  apply Seminorm.continuous' (r := 1)
  have near : ∀ᶠ x : boundedRowWidth in 𝓝 0, ‖x‖ * M < 1 := by
    have cont : Continuous (fun x : boundedRowWidth => ‖x‖ * M) := continuous_norm.mul continuous_const
    exact (cont.tendsto 0).eventually (gt_mem_nhds (by simp))
  exact near.mono fun x small => p.mem_closedBall_zero.mpr ((estimate x).trans small.le)

theorem p354_l29 : BarrelledSpace ℝ boundedRowWidth ∧ ¬ SecondInItself boundedRowWidth :=
  ⟨rowsBarrelled,fun large => large.elim (fun empty => empty.false 0) (fun h => h rowsMeagre)⟩
abbrev MeagreBarrelledNormedSpace := p354_l29

end Wilansky.TopologyForAnalysis.Appendix
