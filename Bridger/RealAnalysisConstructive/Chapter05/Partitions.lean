import Bridger.RealAnalysisConstructive.Chapter04.Mesh

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Finset Chapter04

abbrev p182_l12 := (ℝ → ℝ) → ℝ → ℝ → ℝ
abbrev IntegralRule := p182_l12

def p182_l19 (f : ℝ → ℝ) (a b L U : ℝ) :=
  ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc L U
abbrev BetweenBounds := p182_l19

-- Fix the integrand; only ordered subsegments inside S are tested.
def condition_5_1_1 (J : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (S : Set ℝ) :=
  ∀ ⦃u v L U⦄, u ≤ v → Set.Icc u v ⊆ S → BetweenBounds f u v L U →
    J u v ∈ Set.Icc (L*(v-u)) (U*(v-u))
abbrev RectangleLaw := condition_5_1_1

def condition_5_1_2 (J : ℝ → ℝ → ℝ) (S : Set ℝ) :=
  ∀ ⦃u v c⦄, c ∈ Set.Icc u v → Set.Icc u v ⊆ S → J u c + J c v = J u v
abbrev CutLaw := condition_5_1_2

variable {a b c d e u v : ℝ} {f : ℝ → ℝ} {J : ℝ → ℝ → ℝ} {S : Set ℝ}
  {p L U x : ℕ → ℝ} {n : ℕ}

theorem remark_5_1_3 (h : RectangleLaw J f S) (i : a ∈ S) : J a a = 0 := by
  have t := h (L := f a) (U := f a) (le_refl a) (by simpa using i)
    (by simp [BetweenBounds,p182_l19])
  simpa using t
abbrev SingletonIntegral := @remark_5_1_3

def definition_5_1_4 (J : ℝ → ℝ → ℝ) (u v : ℝ) := J (min u v) v - J (min u v) u
abbrev Oriented := definition_5_1_4

theorem remark_5_1_5 (h : RectangleLaw J f S) (i : u ∈ S) (j : v ∈ S) :
    (u ≤ v → Oriented J u v = J u v) ∧ (v ≤ u → Oriented J u v = -J v u) := by
  constructor
  · intro k; simp [Oriented,definition_5_1_4,min_eq_left k,remark_5_1_3 h i]
  · intro k; simp [Oriented,definition_5_1_4,min_eq_right k,remark_5_1_3 h j]
abbrev OrientedCases := @remark_5_1_5

def definition_5_1_6 (a b : ℝ) (n : ℕ) (p : ℕ → ℝ) :=
  p 0 = a ∧ p n = b ∧ ∀ i < n, p i ≤ p (i+1)
abbrev Partition := definition_5_1_6

def stepSize (p : ℕ → ℝ) (i : ℕ) := p (i+1)-p i
def Tags (p x : ℕ → ℝ) (n : ℕ) := ∀ i < n, x i ∈ Set.Icc (p i) (p (i+1))
def Short (p : ℕ → ℝ) (n : ℕ) (d : ℝ) := ∀ i < n, stepSize p i < d
def Bounds (f : ℝ → ℝ) (p L U : ℕ → ℝ) (n : ℕ) :=
  ∀ i < n, BetweenBounds f (p i) (p (i+1)) (L i) (U i)
def weighted (p L : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, L i * stepSize p i

def definition_5_1_8 (f : ℝ → ℝ) (p x : ℕ → ℝ) (n : ℕ) :=
  weighted p (fun i => f (x i)) n
abbrev RiemannSum := definition_5_1_8

lemma nodeOrder (P : Partition a b n p) {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) :
    p i ≤ p j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (P.2.2 j (by omega))

lemma node (P : Partition a b n p) {i : ℕ} (k : i ≤ n) : p i ∈ Set.Icc a b :=
  ⟨P.1.ge.trans (nodeOrder P (Nat.zero_le i) k),(nodeOrder P k le_rfl).trans P.2.1.le⟩

lemma cell (P : Partition a b n p) {i : ℕ} (k : i < n) :
    Set.Icc (p i) (p (i+1)) ⊆ Set.Icc a b :=
  Icc_subset_Icc (node P k.le).1 (node P k).2

theorem p183_l15 (P : Partition a b n p) (h : CutLaw J (Set.Icc a b)) :
    J a b = ∑ i ∈ range n, J (p i) (p (i+1)) := by
  have t (k : ℕ) (hk : k ≤ n) :
      J a (p k) = ∑ i ∈ range k, J (p i) (p (i+1)) := by
    induction k with
    | zero =>
      rw [P.1,sum_range_zero]
      have r := h (u := a) (v := a) (c := a) ⟨le_rfl,le_rfl⟩
        (Icc_subset_Icc le_rfl ((node P hk).1.trans (node P hk).2))
      linarith
    | succ k ih =>
      rw [sum_range_succ,← ih (by omega)]
      exact (h ⟨(node P (by omega : k ≤ n)).1,P.2.2 k hk⟩
        (Icc_subset_Icc le_rfl (node P hk).2)).symm
  simpa only [P.2.1] using t n le_rfl
abbrev IntegralOverPartition := @p183_l15

theorem p183_l26 (P : Partition a b n p) (B : Bounds f p L U n)
    (h : RectangleLaw J f (Set.Icc a b)) (k : CutLaw J (Set.Icc a b)) :
    J a b ∈ Set.Icc (weighted p L n) (weighted p U n) := by
  rw [p183_l15 P k]
  exact ⟨sum_le_sum fun i t => (h (P.2.2 i (mem_range.mp t)) (cell P (mem_range.mp t))
    (B i (mem_range.mp t))).1,
    sum_le_sum fun i t => (h (P.2.2 i (mem_range.mp t)) (cell P (mem_range.mp t))
      (B i (mem_range.mp t))).2⟩
abbrev PartitionRectangleBounds := @p183_l26

theorem p183_l68 (P : Partition a b n p) (X : Tags p x n)
    (r : Radius f (Set.Icc a b) e d) (m : Short p n d) :
    Bounds f p (fun i => f (x i)-e) (fun i => f (x i)+e) n := by
  intro i k y j
  have t := X i k
  have z := m i k
  unfold stepSize at z
  obtain ⟨l,u⟩ := abs_le.mp (r.2 y (cell P k j) _ (cell P k t)
    (abs_lt.mpr ⟨by linarith [t.2,j.1],by linarith [j.2,t.1]⟩))
  exact ⟨by linarith,by linarith⟩
abbrev SampleOscillation := @p183_l68

theorem p183_l70 (P : Partition a b n p) : ∑ i ∈ range n, stepSize p i = b-a := by
  simpa only [stepSize,P.1,P.2.1] using sum_range_sub p n
abbrev PartitionLength := @p183_l70

lemma offsetSums (P : Partition a b n p) (L : ℕ → ℝ) (e : ℝ) :
    weighted p (fun i => L i-e) n = weighted p L n-e*(b-a) ∧
    weighted p (fun i => L i+e) n = weighted p L n+e*(b-a) := by
  constructor <;> simp only [weighted,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,
    ← mul_sum,p183_l70 P]

theorem proposition_5_1_7 (P : Partition a b n p) (X : Tags p x n)
    (r : Radius f (Set.Icc a b) e d) (m : Short p n d)
    (h : RectangleLaw J f (Set.Icc a b)) (k : CutLaw J (Set.Icc a b)) :
    J a b ∈ Set.Icc (RiemannSum f p x n-e*(b-a)) (RiemannSum f p x n+e*(b-a)) ∧
    |J a b-RiemannSum f p x n| ≤ e*(b-a) := by
  have t := p183_l26 P (p183_l68 P X r m) h k
  rw [(offsetSums P (fun i => f (x i)) e).1,(offsetSums P (fun i => f (x i)) e).2] at t
  refine ⟨t,?_⟩
  unfold RiemannSum definition_5_1_8
  exact abs_le.mpr ⟨by linarith [t.1],by linarith [t.2]⟩
abbrev TaggedErrorEstimate := @proposition_5_1_7

theorem p186_l04 (P : Partition a b n p) (X : Tags p x n) (B : Bounds f p L U n) :
    RiemannSum f p x n ∈ Set.Icc (weighted p L n) (weighted p U n) := by
  unfold RiemannSum definition_5_1_8 weighted
  constructor <;> apply sum_le_sum <;> intro i j <;> have k := mem_range.mp j
  · exact mul_le_mul_of_nonneg_right (B i k _ (X i k)).1 (sub_nonneg.mpr (P.2.2 i k))
  · exact mul_le_mul_of_nonneg_right (B i k _ (X i k)).2 (sub_nonneg.mpr (P.2.2 i k))
abbrev TaggedSumEnclosed := @p186_l04

end
end Bridger.RealAnalysisConstructive.Chapter05
