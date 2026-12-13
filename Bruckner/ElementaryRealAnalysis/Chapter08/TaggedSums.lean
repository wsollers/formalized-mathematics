import Bruckner.ElementaryRealAnalysis.Chapter05.UniformCore
import Mathlib.Tactic.Linarith

/-! §§8.1–8.2 and 8.6. The kth tag in the book has index k − 1 here.
The first method and the ordinary Riemann integral test exactly the same
sums, but only the former stipulates continuity. The partitions of §4.5
are strictly increasing, so we work on nondegenerate intervals. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04

noncomputable section

abbrev p510_l14 := Chapter04.IntervalPartition
abbrev OrderedPartition := p510_l14

abbrev p510_l19 (f : ℝ → ℝ) (n : ℕ) (x t : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (x (i + 1) - x i) * f (t i)

abbrev TaggedSum := p510_l19

abbrev p510_l25 (n : ℕ) (x t : ℕ → ℝ) : Prop :=
  ∀ i < n, t i ∈ Icc (x i) (x (i + 1))

abbrev TagsOn := p510_l25

abbrev p511_l38 (n : ℕ) (x : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ i < n, x (i + 1) - x i < δ

abbrev MeshBelow := p511_l38

def definition_8_12 (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  a < b ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (n : ℕ) (x t : ℕ → ℝ), IntervalPartition a b n x →
      MeshBelow n x δ → TagsOn n x t → |TaggedSum f n x t - I| < ε

abbrev HasRiemannIntegral := definition_8_12

abbrev definition_8_12_exists (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ I, HasRiemannIntegral f a b I

abbrev RiemannIntegrable := definition_8_12_exists

def p492_l15 (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  if a < b then HasRiemannIntegral f a b I
  else if b < a then HasRiemannIntegral f b a (-I)
  else I = 0

abbrev OrientedRiemannIntegral := p492_l15

def definition_8_2 (f : ℝ → ℝ) (a b I : ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧ HasRiemannIntegral f a b I

abbrev HasCauchyIntegral := definition_8_2

def p517_l23 (f : ℝ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (x (i + 1) - x i) * sSup (f '' Icc (x i) (x (i + 1)))

abbrev UpperSum := p517_l23

def p517_l29 (f : ℝ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (x (i + 1) - x i) * sInf (f '' Icc (x i) (x (i + 1)))

abbrev LowerSum := p517_l29

variable {a b I J : ℝ} {n : ℕ} {x t : ℕ → ℝ} {f : ℝ → ℝ}

theorem cellSubset (hp : IntervalPartition a b n x) {i : ℕ} (hi : i < n) :
    Icc (x i) (x (i + 1)) ⊆ Icc a b := by
  rw [(p268_l06 hp).1]
  exact fun _ hy => mem_iUnion₂.mpr ⟨i, hi, hy⟩

theorem leftTags (hp : IntervalPartition a b n x) : TagsOn n x x :=
  fun i hi => left_mem_Icc.mpr (hp.2.2.2 i hi).le

theorem rightTags (hp : IntervalPartition a b n x) : TagsOn n x (fun i => x (i + 1)) :=
  fun i hi => right_mem_Icc.mpr (hp.2.2.2 i hi).le

theorem sumWidths (hp : IntervalPartition a b n x) :
    ∑ i ∈ Finset.range n, (x (i + 1) - x i) = b - a := by
  rw [Finset.sum_range_sub x, hp.2.2.1, hp.2.1]

theorem exercise_8_2_2 (hI : HasRiemannIntegral f a b I) (hJ : HasRiemannIntegral f a b J) :
    I = J := by
  by_contra hne
  have hε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨δ, hδ, h⟩ := hI.2 _ hε
  obtain ⟨η, hη, k⟩ := hJ.2 _ hε
  obtain ⟨n, x, hp, hm⟩ := Chapter05.p344_l24 hI.1 (lt_min hδ hη)
  have hi := h n x x hp (fun i h => (lt_min_iff.mp (hm i h)).1) (leftTags hp)
  have hj := k n x x hp (fun i h => (lt_min_iff.mp (hm i h)).2) (leftTags hp)
  rw [abs_sub_comm] at hi
  have ht := dist_triangle I (TaggedSum f n x x) J
  simp only [Real.dist_eq] at ht
  linarith

abbrev OrdinaryTaggedLimitsAreUnique := @exercise_8_2_2

theorem exercise_8_2_3 (hab : a < b) (c : ℝ) :
    HasCauchyIntegral (fun _ => c) a b (c * (b - a)) := by
  refine ⟨continuousOn_const, hab, fun ε hε => ⟨1, zero_lt_one, ?_⟩⟩
  intro n x t hp _ _
  rw [TaggedSum, p510_l19, ← Finset.sum_mul, sumWidths hp, mul_comm, sub_self, abs_zero]
  exact hε

abbrev IntegralOfAConstantByTelescoping := @exercise_8_2_3

end

end Bruckner.ElementaryRealAnalysis.Chapter08
