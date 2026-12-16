import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Cover
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Simplex
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Metric Function
open scoped ContDiff
variable {ι : Type*}

theorem exercise_10_5 {X : Type*} [MetricSpace X] {K : Set X} {V : ι → Set X} (h : IsCompact K) (o : ∀ i, IsOpen (V i)) (v : K ⊆ ⋃ i, V i) :
    ∃ (s : ℕ) (ψ : ℕ → X → ℝ),
      (∀ i < s, Continuous (ψ i) ∧ (∀ x, ψ i x ∈ Icc (0:ℝ) 1) ∧
        ∃ a, tsupport (ψ i) ⊆ V a) ∧
      ∀ x ∈ K, ∑ i ∈ Finset.range s, ψ i x = 1 :=
  theorem_10_8 h o v
noncomputable abbrev MetricPartitionOfUnity := @exercise_10_5

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {K : Set X} {V : ι → Set X}

theorem helper_smooth_cutoff {x : X} {r R : ℝ} (a : closure (ball x r) ⊆ ball x R) :
    ∃ φ : X → ℝ, ContDiff ℝ ∞ φ ∧ (∀ y, φ y ∈ Icc (0:ℝ) 1) ∧ EqOn φ 1 (ball x r) ∧
      tsupport φ ⊆ closure (ball x R) := by
  obtain ⟨f,h,c,u⟩ := (isOpen_ball (x := x) (ε := R)).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g,k,d,v⟩ := (isClosed_closure (s := ball x r)).isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have b (y : X) : 0 < f y + g y := by
    have p := (u (mem_range_self y)).1
    have q := (v (mem_range_self y)).1
    by_cases e : y ∈ closure (ball x r)
    · have n : f y ≠ 0 := show y ∈ support f by rw [h]; exact a e
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne p n.symm) q
    have n : g y ≠ 0 := show y ∈ support g by rw [k]; exact e
    exact add_pos_of_nonneg_of_pos p (lt_of_le_of_ne q n.symm)
  refine ⟨f / (f + g),c.div (c.add d) (fun y => (b y).ne'),?_,?_,?_⟩
  · intro y
    exact ⟨div_nonneg (u (mem_range_self y)).1 (b y).le,
      (div_le_one (b y)).mpr (le_add_of_nonneg_right (v (mem_range_self y)).1)⟩
  · intro y hy
    have z : g y = 0 := by
      by_contra e
      have w : y ∈ support g := e
      rw [k] at w
      exact w (subset_closure hy)
    have p := b y
    simp [z] at p
    simp [z,p.ne']
  · apply closure_mono
    rw [← h]
    intro y hy e
    exact hy (by simp [e])
noncomputable abbrev SmoothNestedCutoff := @helper_smooth_cutoff

theorem exercise_10_6 (h : IsCompact K) (o : ∀ i, IsOpen (V i)) (v : K ⊆ ⋃ i, V i) :
    ∃ (s : ℕ) (ψ : ℕ → X → ℝ),
      (∀ i < s, ContDiff ℝ ∞ (ψ i) ∧ (∀ x, ψ i x ∈ Icc (0:ℝ) 1) ∧
        ∃ a, tsupport (ψ i) ⊆ V a) ∧
      ∀ x ∈ K, ∑ i ∈ Finset.range s, ψ i x = 1 := by
  classical
  choose a ha using fun x : K => mem_iUnion.mp (v x.property)
  choose r R hr lt b w using fun x : K => theorem_10_8_balls (o (a x)) (ha x)
  choose f c u e t using fun x : K => helper_smooth_cutoff (b x)
  obtain ⟨s,l⟩ := theorem_10_8_finite h r hr
  let E := Fintype.equivFin ↥s
  let z (i : Fin (Fintype.card ↥s)) : K := (E.symm i).val
  let φ (i : ℕ) : X → ℝ := if b : i < Fintype.card ↥s then f (z ⟨i,b⟩) else 0
  have C (i : ℕ) : ContDiff ℝ ∞ (φ i) := by
    unfold φ
    split
    · exact c _
    exact contDiff_const
  have U (x : X) (i : ℕ) : φ i x ∈ Icc (0:ℝ) 1 := by
    unfold φ
    split
    · exact u _ _
    simp
  refine ⟨Fintype.card ↥s,theorem_10_8_weight φ,?_,?_⟩
  · intro i hi
    refine ⟨(C i).mul ?_,?_,a (z ⟨i,hi⟩),tsupport_mul_subset_left.trans ?_⟩
    · change ContDiff ℝ ∞ (fun y => ∏ j ∈ Finset.range i, (1 - φ j y))
      generalize Finset.range i = t
      induction t using Finset.induction_on with
      | empty => simp; exact contDiff_const
      | @insert j t hj ih =>
        simp only [Finset.prod_insert hj]
        exact (contDiff_const.sub (C j)).mul ih
    · intro x
      have q := helper_prod_bounds (Finset.range i) (fun j => φ j x) (U x)
      exact ⟨mul_nonneg (U x i).1 q.1,mul_le_one₀ (U x i).2 q.1 q.2⟩
    simp only [φ,dif_pos hi]
    exact (t _).trans (w _)
  intro x hx
  obtain ⟨y,hy,m⟩ := l x hx
  let j := E ⟨y,hy⟩
  apply theorem_10_8_one
  refine ⟨j.val,j.isLt,?_⟩
  simp only [φ,dif_pos j.isLt,Fin.eta,z,j,Equiv.symm_apply_apply]
  exact e _ m
noncomputable abbrev SmoothPartitionOfUnity := @exercise_10_6

theorem exercise_10_7 (n : ℕ) :
    IsLeast {s | Convex ℝ s ∧ insert 0 (Set.range fun i : Fin n =>
      (Pi.single i 1 : Fin n → ℝ)) ⊆ s} (example_10_4_simplex n) := by
  rw [example_10_4_tetrahedron]
  exact ⟨⟨convex_convexHull _ _,subset_convexHull _ _⟩,fun s h => convexHull_min h.2 h.1⟩
noncomputable abbrev SimplexConvexHull := @exercise_10_7

theorem exercise_10_7_b (T : X →ᵃ[ℝ] X) (c : Convex ℝ K) : Convex ℝ (T '' K) :=
  c.affine_image T
noncomputable abbrev ConvexAffineImage := @exercise_10_7_b

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
