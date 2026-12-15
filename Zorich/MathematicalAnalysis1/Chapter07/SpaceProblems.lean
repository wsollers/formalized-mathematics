import Zorich.MathematicalAnalysis1.Chapter07.Compact
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Topology.Sequences

namespace Zorich.MathematicalAnalysis1.Chapter07
noncomputable section
open Set Filter Topology Module
open scoped RealInnerProductSpace
variable {m n k : ℕ}

-- 435:20-24 definition SetDistance | Infimum of the pairwise distances; use on nonempty sets.
def p435_l20 (E F : Set (Point m)) := sInf (Set.image2 dist E F)

private lemma escapingClosed (i : Fin m) (u : ℕ → ℝ) (hu : ∀ n : ℕ, (n : ℝ) ≤ u n) :
    IsClosed (range fun n => EuclideanSpace.single i (u n)) := by
  refine isClosed_range_of_not_tendsto fun x φ hφ hx => ?_
  have t : Tendsto (u ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hu tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  have c : Continuous (fun z : Point m => z i) := by fun_prop
  apply not_tendsto_nhds_of_tendsto_atTop t (x i)
  simpa [Function.comp_def] using (c.tendsto x).comp hx

-- 435:25-26 exercise AsymptoticClosedSets | On one axis use n and n+1/(n+2); both sequences escape, the ranges are disjoint and their distance is zero.
theorem exercise_7_1_1 (m : ℕ) [NeZero m] : ∃ E F : Set (Point m),
    E.Nonempty ∧ F.Nonempty ∧ IsClosed E ∧ IsClosed F ∧ Disjoint E F ∧ p435_l20 E F = 0 := by
  let i : Fin m := 0
  let u (n : ℕ) := (n : ℝ) + 1 / (n + 2 : ℝ)
  let x (n : ℕ) := EuclideanSpace.single i (n : ℝ)
  let y (n : ℕ) := EuclideanSpace.single i (u n)
  refine ⟨range x,range y,range_nonempty _,range_nonempty _,
    escapingClosed i (fun n : ℕ => (n:ℝ)) (fun _ => le_rfl),escapingClosed i u (fun n => le_add_of_nonneg_right (by positivity : 0 ≤ 1/(n+2:ℝ))), ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨j,rfl⟩ ⟨n,h⟩
    have e : u n = (j : ℝ) := by
      simpa [x,y] using congrArg (fun z : Point m => z i) h
    have a : (n : ℝ) < j := e ▸ (show (n : ℝ) < u n from
      lt_add_of_pos_right _ (by positivity))
    have b : (j : ℝ) < n + 1 := by
      rw [← e]
      have t : 1 / (n + 2 : ℝ) < 1 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp [u]
      linarith
    have : n < j := by exact_mod_cast a
    exact (not_lt_of_ge (show (n : ℝ) + 1 ≤ j by
      exact_mod_cast (show n+1 ≤ j from this))) b
  let S := Set.image2 dist (range x) (range y)
  have mem (n) : dist (x n) (y n) ∈ S := ⟨_,mem_range_self n,_,mem_range_self n,rfl⟩
  have lo : (0 : ℝ) ∈ lowerBounds S := by
    rintro _ ⟨_,_,_,_,rfl⟩
    exact dist_nonneg
  change sInf S = 0
  refine le_antisymm (le_of_not_gt fun hε => ?_) (le_csInf ⟨_,mem 0⟩ lo)
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  apply (csInf_le ⟨0,lo⟩ (mem n)).not_gt
  rw [dist_comm]
  have H : dist (y n) (x n) = 1 / (n + 2 : ℝ) := by
    simp [x,y,u,PiLp.dist_single_same, Real.dist_eq, abs_of_pos (show 0 < 1 / (n + 2 : ℝ) by positivity)] <;> positivity
  rw [H]
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by linarith)) hn

-- 435:27-28 exercise ClosureClosed | The closure of any set is closed.
theorem exercise_7_1_2_a (E : Set (Point m)) : IsClosed (closure E) := isClosed_closure

-- 435:29-29 exercise BoundaryClosed | Every boundary is closed.
theorem exercise_7_1_2_b (E : Set (Point m)) : IsClosed (frontier E) := isClosed_frontier

-- 435:30-30 exercise OpenMinusClosed | Removing a closed set from an open set leaves an open set.
theorem exercise_7_1_2_c {G F : Set (Point m)} (g : IsOpen G) (f : IsClosed F) :
    IsOpen (G \ F) := g.inter f.isOpen_compl

-- 435:31-33 exercise NestedCompactIntersection | Every decreasing sequence of inhabited compact sets has a common point.
theorem exercise_7_1_3 (K : ℕ → Set (Point m)) (s : ∀ i, K (i+1) ⊆ K i)
    (h : ∀ i, (K i).Nonempty) (c : ∀ i, IsCompact (K i)) : (⋂ i, K i).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K s h (c 0)
    fun i => (c i).isClosed

def fixedCrossDistance (m n k : ℕ) (r s : ℝ) :=
  ∃ (V W : Submodule ℝ (Point k)) (a b : Point k) (d : ℝ),
    finrank ℝ V = m+1 ∧ finrank ℝ W = n+1 ∧
    ∀ u ∈ V, ‖u‖ = r → ∀ v ∈ W, ‖v‖ = s → dist (a+u) (b+v) = d

private lemma chooseFlat {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    {j : ℕ} (h : j ≤ finrank ℝ X) : ∃ V : Submodule ℝ X, finrank ℝ V = j := by
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank h
  exact ⟨Submodule.span ℝ (range f), by rw [finrank_span_eq_card hf,Fintype.card_fin]⟩

private lemma fourDistances (a b u v : Point k) (d : ℝ)
    (h : dist (a+u) (b+v) = d) (i : dist (a+u) (b+ -v) = d)
    (j : dist (a+ -u) (b+v) = d) (l : dist (a+ -u) (b+ -v) = d) :
    ⟪u,v⟫ = 0 := by
  have H (x y : Point k) (e : dist (a+x) (b+y) = d) :
      ‖a+x‖^2 - 2 * (⟪a,b⟫ + ⟪a,y⟫ + (⟪x,b⟫ + ⟪x,y⟫)) + ‖b+y‖^2 = d^2 := by
    rw [← e,dist_eq_norm,norm_sub_sq_real,inner_add_left,inner_add_right,inner_add_right]
  have p := H _ _ h
  have q := H _ _ i
  have t := H _ _ j
  have w := H _ _ l
  simp only [inner_neg_left,inner_neg_right] at q t w
  linarith

-- 435:37-38 exercise EquidistantSpheres | With any prescribed positive radii, constant cross distance is possible exactly when the two direction dimensions fit independently.
theorem exercise_7_1_4_b (m n k : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    fixedCrossDistance m n k r s ↔ m+n+2 ≤ k := by
  constructor
  · rintro ⟨V,W,a,b,d,hV,hW,D⟩
    have dis : Disjoint V W := by
      refine Submodule.disjoint_def.mpr fun z hz hw => ?_
      by_contra h
      let u := (r * ‖z‖⁻¹) • z
      let v := (s * ‖z‖⁻¹) • z
      have U : u ∈ V := V.smul_mem _ hz
      have T : v ∈ W := W.smul_mem _ hw
      have R : ‖u‖ = r := norm_smul_inv_norm' (𝕜 := ℝ) hr.le h
      have S : ‖v‖ = s := norm_smul_inv_norm' (𝕜 := ℝ) hs.le h
      have P := D u U R
      have Q := D (-u) (V.neg_mem U) (by rwa [norm_neg])
      have Z := fourDistances a b u v d (P v T S) (P (-v) (W.neg_mem T) (by rwa [norm_neg]))
        (Q v T S) (Q (-v) (W.neg_mem T) (by rwa [norm_neg]))
      simp only [u,v,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at Z
      have hn := norm_pos_iff.mpr h
      exact (ne_of_gt (by positivity : 0 < s * ‖z‖⁻¹ * (r * ‖z‖⁻¹ * ‖z‖^2))) Z
    have B := Submodule.finrank_add_finrank_le_of_disjoint dis
    rw [hV,hW,finrank_euclideanSpace_fin] at B
    omega
  intro h
  obtain ⟨V,hV⟩ := chooseFlat (show m+1 ≤ finrank ℝ (Point k) by
    rw [finrank_euclideanSpace_fin]; omega)
  have B := V.finrank_add_finrank_orthogonal
  rw [hV,finrank_euclideanSpace_fin] at B
  obtain ⟨W,hW⟩ := chooseFlat (show n+1 ≤ finrank ℝ Vᗮ by omega)
  refine ⟨V,W.map Vᗮ.subtype,0,0,Real.sqrt (r^2+s^2),hV,by simpa using hW,?_⟩
  rintro u hu R v ⟨w,_,rfl⟩ S
  have o : ⟪u,Vᗮ.subtype w⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hu w.property
  rw [zero_add,zero_add,dist_eq_norm,← R,← S]
  have e := norm_sub_sq_real u (Vᗮ.subtype w)
  rw [o,mul_zero,sub_zero] at e
  rw [← e,Real.sqrt_sq (norm_nonneg _)]

-- 435:34-36 exercise SphereAndCircle | A two-sphere and a circle can be placed this way in dimension five and higher, but not below.
theorem exercise_7_1_4_a (k : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    fixedCrossDistance 2 1 k r s ↔ 5 ≤ k := exercise_7_1_4_b 2 1 k hr hs

abbrev SetDistance := @p435_l20
abbrev AsymptoticClosedSets := @exercise_7_1_1
abbrev ClosureClosed := @exercise_7_1_2_a
abbrev BoundaryClosed := @exercise_7_1_2_b
abbrev OpenMinusClosed := @exercise_7_1_2_c
abbrev NestedCompactIntersection := @exercise_7_1_3
abbrev EquidistantSpheres := @exercise_7_1_4_b
abbrev SphereAndCircle := @exercise_7_1_4_a

end
end Zorich.MathematicalAnalysis1.Chapter07
