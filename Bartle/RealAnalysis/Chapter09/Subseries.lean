import Bartle.RealAnalysis.Chapter09.Rearrangements

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Filter Topology Finset
variable {x : SeqR}

-- 268:59-60 Subseries
def p268_l59 (x y : SeqR) := ∃ k : ℕ → ℕ, StrictMono k ∧ terms y = terms x ∘ k
-- 385:53-54 SubseriesBound
theorem hint_9_1_14 {M : ℝ} {y : SeqR} (h : ∀ n, ps (fun i => |x i|) n ≤ M)
    (g : p268_l59 x y) (n : ℕ) : |ps y n| ≤ M := by
  obtain ⟨k,m,e⟩ := g
  change |∑ i ∈ range n, terms y i| ≤ M
  rw [e]; refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h (k n)))
  have s : (range n).image k ⊆ range (k n) := by
    intro j hj; obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (m (mem_range.mp hi))
  simpa [sum_image m.injective.injOn,ps,definition_3_7_1,terms] using
    (sum_le_sum_of_subset_of_nonneg (f := fun i => |terms x i|) s (fun _ _ _ => abs_nonneg _))

-- 268:59-60 SubseriesCriterion
theorem exercise_9_1_14 : Absolute x ↔ ∀ y, p268_l59 x y → ordered y := by
  constructor
  · rintro h y ⟨k,m,e⟩
    apply theorem_9_1_2
    rw [absTerms,e]
    exact (absTerms.mp h).comp_injective m.injective
  intro h
  by_contra f
  have c : Conditional x := ⟨h x ⟨id,strictMono_id,rfl⟩,f⟩
  have u : {n | pos x n}.Infinite := (p267_l38 c).1
  have s := h (pad (credits x)) ⟨_,Nat.nth_strictMono u,terms_pad _⟩
  obtain ⟨r,t⟩ := s
  change Tendsto (total (terms (pad (credits x)))) atTop (𝓝 r) at t
  rw [terms_pad] at t
  exact not_tendsto_atTop_of_tendsto_nhds t (queues c).1

-- 385:55-57 AbsoluteSubseriesConverse
theorem p385_l55 (h : ∀ y, p268_l59 x y → ordered y) {y} (k : p268_l59 x y) : Absolute y := by
  obtain ⟨j,l,e⟩ := k
  rw [absTerms,e]
  exact (absTerms.mp (exercise_9_1_14.mpr h)).comp_injective l.injective

-- 268:62-65 IteratedSum
def p268_l62 (a : ℕ → ℕ → ℝ) (s : ℝ) :=
  ∃ r : SeqR, (∀ i, Lim (total (a i)) (r i)) ∧ Lim (total r) s

theorem positiveSum {f : SeqR} {s : ℝ} (h : ∀ i, 0 ≤ f i) :
    Lim (total f) s ↔ HasSum f s := by
  refine ⟨fun t => ?_,HasSum.tendsto_sum_nat⟩
  have g := (summable_iff_not_tendsto_nat_atTop_of_nonneg h).mpr
    (not_tendsto_atTop_of_tendsto_nhds t)
  rw [← tendsto_nhds_unique g.hasSum.tendsto_sum_nat t]; exact g.hasSum

-- 268:67-75 DistinctValueEnumeration
theorem exercise_9_1_15_counterexample :
    ∃ (a : ℕ → ℕ → ℝ) (c : SeqR), (∀ i j, 0 ≤ a i j) ∧ Function.Injective c ∧
      Set.range c = Set.range (Function.uncurry a) ∧ Lim (total c) 2 ∧ ¬ ∃ s, p268_l62 a s := by
  let c : SeqR := fun i => (1/2:ℝ)^i
  refine ⟨fun i _ => c i,c,fun _ _ => by unfold c; positivity,
    (pow_right_strictAnti₀ (by norm_num : (0:ℝ)<1/2) (by norm_num)).injective,?_,?_,?_⟩
  · exact Set.Subset.antisymm (by rintro _ ⟨i,rfl⟩; exact ⟨(i,0),rfl⟩)
      (by rintro _ ⟨⟨i,j⟩,rfl⟩; exact ⟨i,rfl⟩)
  · have g := (hasSum_geometric_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).tendsto_sum_nat
    norm_num at g
    exact g
  · rintro ⟨s,r,h,_⟩
    apply not_tendsto_atTop_of_tendsto_nhds (h 0)
    change Tendsto (fun n : ℕ => ∑ _i ∈ range n, (1/2:ℝ)^0) atTop atTop
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ))

-- 268:67-75 NonnegativeDoubleSum
theorem exercise_9_1_15_corrected (a : ℕ → ℕ → ℝ) (p : ∀ i j, 0 ≤ a i j)
    (e : ℕ ≃ ℕ × ℕ) (s : ℝ) :
    p268_l62 a s ↔ Lim (total (Function.uncurry a ∘ e)) s := by
  let f := Function.uncurry a
  have h : 0 ≤ f := fun _ => p _ _
  change _ ↔ Lim (total (f ∘ e)) s
  rw [positiveSum (f := f ∘ e) (fun n => h (e n)),e.hasSum_iff]
  constructor
  · rintro ⟨r,t,u⟩
    have g (i) := (positiveSum (p i)).mp (t i)
    have z : r = fun i => ∑' j, a i j := funext fun i => (g i).tsum_eq.symm
    rw [z] at u
    have b := (positiveSum (fun i => tsum_nonneg (p i))).mp u
    have l := (summable_prod_of_nonneg h).mpr ⟨fun i => (g i).summable,b.summable⟩
    have eq : ∑' i, f i = s := l.tsum_prod.trans b.tsum_eq
    rw [← eq]; exact l.hasSum
  · intro g
    have l := (summable_prod_of_nonneg h).mp g.summable
    exact ⟨_,fun i => (l.1 i).hasSum.tendsto_sum_nat,by
      rw [← g.tsum_eq,g.summable.tsum_prod]; exact l.2.hasSum.tendsto_sum_nat⟩

def band (i j : ℕ) : ℝ := (if i = j+1 then 1 else 0) - (if j = i+1 then 1 else 0)
theorem bandRows (i : ℕ) : HasSum (band i) (if i = 0 then -1 else 0) := by
  cases i with
  | zero =>
    rw [show band 0 = fun j => if j = 1 then -1 else 0 by funext j; unfold band; split_ifs <;> simp_all <;> omega]
    simpa using (hasSum_ite_eq (1:ℕ) (-1:ℝ))
  | succ i =>
    change HasSum (fun j => (if i+1 = j+1 then 1 else 0) - (if j = (i+1)+1 then 1 else 0)) _
    simpa [Pi.sub_def,eq_comm] using
      (hasSum_ite_eq i (1:ℝ)).sub (hasSum_ite_eq (i+2) (1:ℝ))
-- 269:3-13 OppositeDiagonalSums
theorem exercise_9_1_16 : p268_l62 band (-1) ∧ p268_l62 (flip band) 1 ∧ (-1:ℝ) ≠ 1 := by
  refine ⟨⟨_,fun i => (bandRows i).tendsto_sum_nat,?_⟩,
    ⟨fun i => -(if i = 0 then -1 else 0),fun i => ?_,?_⟩,by norm_num⟩
  · exact (hasSum_ite_eq 0 (-1:ℝ)).tendsto_sum_nat
  · have e : flip band i = fun j => -band i j := by ext; simp [flip,band]
    rw [e]; exact (bandRows i).neg.tendsto_sum_nat
  · simpa only [neg_neg] using (hasSum_ite_eq 0 (-1:ℝ)).neg.tendsto_sum_nat

abbrev Subseries := @p268_l59
abbrev SubseriesBound := @hint_9_1_14
abbrev SubseriesCriterion := @exercise_9_1_14
abbrev AbsoluteSubseriesConverse := @p385_l55
abbrev IteratedSum := @p268_l62
abbrev DistinctValueEnumeration := @exercise_9_1_15_counterexample
abbrev NonnegativeDoubleSum := @exercise_9_1_15_corrected
abbrev OppositeDiagonalSums := @exercise_9_1_16

end
end Bartle.RealAnalysis.Chapter09
