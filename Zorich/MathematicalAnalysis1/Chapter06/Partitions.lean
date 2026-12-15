import Zorich.MathematicalAnalysis1.Chapter05.Primitives
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology Real MeasureTheory Finset
variable {a b c d e I : ℝ} {f g : ℝ → ℝ}

-- 353:10-12 definition Division | Consecutive cells i = 0,…,n−1 use nodes i and i+1; the tail beyond n is immaterial.
structure definition_6_1_1 (a b : ℝ) where
  n : ℕ
  pos : 0 < n
  x : ℕ → ℝ
  first : x 0 = a
  last : x n = b
  inc : ∀ i < n, x i < x (i+1)

abbrev Division := definition_6_1_1
def cell (p : Division a b) (i : ℕ) := Set.Icc (p.x i) (p.x (i+1))
def dx (p : Division a b) (i : ℕ) := p.x (i+1) - p.x i

-- 353:13-14 definition Mesh | Maximum cell width, not the average width.
def p353_l13 (p : Division a b) := (range p.n).sup' (nonempty_range_iff.mpr p.pos.ne') (dx p)
abbrev Mesh := @p353_l13

-- 353:15-18 definition Tagged | Independent closed-cell tags may coincide at a cut.
structure definition_6_1_2 (a b : ℝ) where
  p : Division a b
  t : ℕ → ℝ
  mem : ∀ i < p.n, t i ∈ cell p i
abbrev Tagged := definition_6_1_2

lemma width_pos (p : Division a b) {i} (hi : i < p.n) : 0 < dx p i := sub_pos.mpr (p.inc i hi)
lemma width_le (p : Division a b) {i} (hi : i < p.n) : dx p i ≤ p353_l13 p :=
  le_sup' (dx p) (mem_range.mpr hi)
lemma mesh_pos (p : Division a b) : 0 < p353_l13 p := (width_pos p p.pos).trans_le (width_le p p.pos)
lemma nodes (p : Division a b) {i j} (h : i ≤ j) (hj : j ≤ p.n) : p.x i ≤ p.x j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (p.inc j hj).le
lemma inside (p : Division a b) {i} (hi : i < p.n) : cell p i ⊆ Set.Icc a b := by
  exact Set.Icc_subset_Icc (by simpa [p.first] using nodes p (Nat.zero_le i) hi.le)
    (by simpa [p.last] using nodes p hi le_rfl)
lemma telescope (p : Division a b) (F : ℝ → ℝ) :
    ∑ i ∈ range p.n, (F (p.x (i+1)) - F (p.x i)) = F b - F a := by
  simpa [p.first,p.last] using sum_range_sub (fun i => F (p.x i)) p.n
lemma widths (p : Division a b) : ∑ i ∈ range p.n, dx p i = b-a := telescope p id
def leftTags (p : Division a b) : Tagged a b := ⟨p,p.x,fun i hi => ⟨le_rfl,(p.inc i hi).le⟩⟩

-- 353:19-23 definition FineFilter | Pull back the neighborhoods of zero by the mesh.
def p353_l19 (a b : ℝ) := comap (fun q : Tagged a b => p353_l13 q.p) (𝓝 0)
abbrev FineFilter := p353_l19
lemma fine_basis : (p353_l19 a b).HasBasis (fun r : ℝ => 0 < r)
    (fun r => {q : Tagged a b | p353_l13 q.p < r}) := by
  simpa [p353_l19,Metric.ball,Real.dist_eq,abs_of_pos (mesh_pos _),Set.preimage_setOf_eq] using
    (Metric.nhds_basis_ball (x := (0:ℝ))).comap (fun q : Tagged a b => p353_l13 q.p)

-- 353:24-27 claim ArbitrarilyFine | Choose n strictly larger than (b−a)/d and tag equal cells on the left.
theorem p353_l24 (h : a < b) (hd : 0 < d) : ∃ q : Tagged a b, p353_l13 q.p < d := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d)
  have hn' : 0 < (n:ℝ) := (div_pos (sub_pos.mpr h) hd).trans hn
  let w := (b-a)/n
  have hw : 0 < w := div_pos (sub_pos.mpr h) hn'
  have wd : w < d := (div_lt_iff₀ hn').mpr (by nlinarith [(div_lt_iff₀ hd).mp hn])
  let p : Division a b :=
    ⟨n, by exact_mod_cast hn', fun i => a+i*w, by simp,
     by dsimp [w]; field_simp; ring, by intros; push_cast; linarith⟩
  refine ⟨leftTags p, ?_⟩
  unfold p353_l13
  rw [Finset.sup'_lt_iff]
  intro i _; dsimp [dx,leftTags,p]; push_cast; linarith

lemma fine_ne (h : a < b) : (p353_l19 a b).NeBot :=
  fine_basis.neBot_iff.mpr fun {_} hd => p353_l24 h hd

-- 353:28-30 claim FineIntersection | Intersect two mesh constraints by taking their minimum.
theorem p353_l28 : {q : Tagged a b | p353_l13 q.p < d} ∩ {q | p353_l13 q.p < e} =
    {q | p353_l13 q.p < min d e} := by ext; simp

-- 353:32-354:10 definition RiemannSum | (6.3), with one independent value per cell.
def definition_6_1_3 (f : ℝ → ℝ) (q : Tagged a b) :=
  ∑ i ∈ range q.p.n, f (q.t i) * dx q.p i
abbrev RiemannSum := @definition_6_1_3

-- 354:13-22 definition HasRiemann | Uniform over all tagged partitions satisfying the strict mesh bound.
def definition_6_1_4 (f : ℝ → ℝ) (a b I : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ q : Tagged a b,
    p353_l13 q.p < δ → |I - definition_6_1_3 f q| < ε
abbrev HasRiemann := definition_6_1_4

-- 354:23-56 claim MeshLimit | (6.4–5) Limit notation and the epsilon test coincide.
theorem p354_l23 : HasRiemann f a b I ↔
    Tendsto (definition_6_1_3 f) (FineFilter a b) (𝓝 I) := by
  rw [Metric.tendsto_nhds]
  simp only [HasRiemann,definition_6_1_4,FineFilter,fine_basis.eventually_iff,
    Real.dist_eq,abs_sub_comm I,Set.mem_setOf_eq]

-- 355:4-11 definition Proper | Existence of a finite tagged limit on a nondegenerate ordered segment.
def definition_6_1_5 (f : ℝ → ℝ) (a b : ℝ) := a < b ∧ ∃ I, HasRiemann f a b I
abbrev Proper := definition_6_1_5

-- 355:13-64 claim TwoSumTest | (6.6) The two partitions need not be related by refinement.
theorem p355_l13 (hab : a < b) : Proper f a b ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ p q : Tagged a b,
    p353_l13 p.p < δ → p353_l13 q.p < δ →
      |definition_6_1_3 f p - definition_6_1_3 f q| < ε := by
  haveI := fine_ne hab
  simp only [Proper,definition_6_1_5,hab,true_and,p354_l23,FineFilter,
    ← cauchy_map_iff_exists_tendsto,cauchy_map_iff',Metric.uniformity_basis_dist.tendsto_right_iff,
    (fine_basis.prod_self).eventually_iff,Set.mem_prod,Set.mem_setOf_eq,Prod.forall,Real.dist_eq]
  aesop

abbrev FineIntersection := @p353_l28
abbrev ArbitrarilyFine := @p353_l24
abbrev MeshLimit := @p354_l23
abbrev TwoSumTest := @p355_l13
end
end Zorich.MathematicalAnalysis1.Chapter06
