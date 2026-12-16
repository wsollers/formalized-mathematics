import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Domination
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.FinePartitions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open Chapter06 MeasureTheory
variable {a b x y t : ℝ} {f : ℝ → ℝ} {P Q : List ℝ}

def theorem_11_33_notation (f : ℝ → ℝ) (a b : ℝ) := ∫ x in Icc a b, f x
noncomputable abbrev LebesgueIntervalNotation := @theorem_11_33_notation

def helper_region (P : List ℝ) (a b x : ℝ) :=
  {y | y ∈ Icc a b ∧ ∀ t ∈ P, (x ≤ t → y ≤ t) ∧ (t < x → t ≤ y)}
noncomputable abbrev PartitionRegion := @helper_region

def helper_step (P : List ℝ) (a b : ℝ) (Φ : Set ℝ → ℝ) :=
  (Ioc a b).indicator fun x => Φ (helper_region P a b x)
noncomputable abbrev InteriorStep := @helper_step

theorem helper_step_sum (P : List ℝ) (ab : a ≤ b) (Φ : Set ℝ → ℝ) :
    Measurable (helper_step P a b Φ) ∧ Integrable (helper_step P a b Φ) ∧
    (∫ x, helper_step P a b Φ x) =
      CellSum P (fun x y => Φ (Icc x y) * (y-x)) a b := by
  induction P generalizing a b with
  | nil =>
    have e : helper_step [] a b Φ = (Ioc a b).indicator (fun _ => Φ (Icc a b)) := by
      have r (x : ℝ) : helper_region [] a b x = Icc a b := by ext; simp [helper_region]
      simp only [helper_step,r]
    rw [e]
    refine ⟨measurable_const.indicator measurableSet_Ioc,
      (integrableOn_const (measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc,?_⟩
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc_of_le ab,
      smul_eq_mul,mul_comm]
    rfl
  | cons t P ih =>
    rw [helper_cons]
    by_cases h : a < t ∧ t < b
    · rw [if_pos h]
      have e : helper_step (t::P) a b Φ =
          helper_step P a t Φ + helper_step P t b Φ := by
        funext x
        simp only [helper_step,Pi.add_apply,indicator,mem_Ioc]
        by_cases l : x ≤ t
        · have r : helper_region (t::P) a b x = helper_region P a t x := by
            ext y
            simp only [helper_region,mem_setOf_eq,mem_Icc,List.forall_mem_cons]
            grind
          rw [r]
          split_ifs <;> grind
        · have r : helper_region (t::P) a b x = helper_region P t b x := by
            ext y
            simp only [helper_region,mem_setOf_eq,mem_Icc,List.forall_mem_cons]
            grind
          rw [r]
          split_ifs <;> grind
      obtain ⟨m,i,u⟩ := ih h.1.le
      obtain ⟨n,j,v⟩ := ih h.2.le
      rw [e]
      exact ⟨m.add n,i.add j,by rw [integral_add' i j,u,v]⟩
    · have e : helper_step (t::P) a b Φ = helper_step P a b Φ := by
        funext x
        by_cases k : x ∈ Ioc a b
        · have r : helper_region (t::P) a b x = helper_region P a b x := by
            ext y
            rw [mem_Ioc] at k
            simp only [helper_region,mem_setOf_eq,mem_Icc,List.forall_mem_cons]
            grind
          simp [helper_step,k,r]
        · simp [helper_step,k]
      rw [if_neg h,e]
      exact ih ab
noncomputable abbrev StepSumFormula := @helper_step_sum

def helper_good (a b : ℝ) (f : ℝ → ℝ) (S : ℕ → List ℝ) :=
  (∀ i j, i ≤ j → S i ⊆ S j) ∧
  (∀ n x y, a ≤ x → x ≤ y → y ≤ b → Uncut (S n) x y → y-x < 1 / ((n:ℝ)+1)) ∧
  Tendsto (fun n => LowerSum f id (S n) a b) atTop (𝓝 (LowerIntegral f id a b)) ∧
  Tendsto (fun n => UpperSum f id (S n) a b) atTop (𝓝 (UpperIntegral f id a b))
noncomputable abbrev DarbouxSequence := @helper_good

theorem theorem_11_33_partitions (ab : a ≤ b) (B : BoundedOnInterval f a b) :
    ∃ S, helper_good a b f S := by
  have mi : MonotoneOn id (Icc a b) := monotone_id.monotoneOn _
  obtain ⟨l,u⟩ := definition_6_2_exists ab mi B
  obtain ⟨p,_,_,t,h⟩ := l.exists_seq_monotone_tendsto (range_nonempty _)
  obtain ⟨q,_,_,v,k⟩ := u.exists_seq_antitone_tendsto (range_nonempty _)
  choose P hp using h
  choose Q hq using k
  choose R r using fun n : ℕ => Chapter06.helper_fine a b
    (show 0 < 1 / ((n:ℝ)+1) by positivity)
  let F := fun n => P n ++ Q n ++ R n
  let S := fun n => (List.range (n+1)).flatMap F
  have d (n : ℕ) : F n ⊆ S n := fun _ a => List.mem_flatMap.mpr
    ⟨n,List.mem_range.mpr (Nat.lt_succ_self n),a⟩
  have z (n : ℕ) (W : List ℝ) (j : W ⊆ F n) : Refines a b (S n) W := by
    intro x hx
    simp only [PartitionVertices,definition_6_1,mem_insert_iff,mem_setOf_eq] at *
    exact hx.imp_right (fun g => g.imp_right fun l => ⟨d n (j l.1),l.2⟩)
  refine ⟨S,?_,?_,?_,?_⟩
  · intro i j ij x hx
    obtain ⟨n,g,w⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨n,List.mem_range.mpr
      ((List.mem_range.mp g).trans_le (Nat.succ_le_succ ij)),w⟩
  · intro n x y ax xy yb e
    exact r n x y ax xy yb fun t ht => e t (d n (by simp [F,ht]))
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le t tendsto_const_nhds _ (fun n => l.1 ⟨S n,rfl⟩)
    intro n
    rw [← hp n]
    exact (theorem_6_4 mi B (z n (P n) (fun x hx => by simp [F,hx]))).1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v (fun n => u.1 ⟨S n,rfl⟩)
    intro n
    rw [← hq n]
    exact (theorem_6_4 mi B (z n (Q n) (fun x hx => by simp [F,hx]))).2
noncomputable abbrev ApproachingPartitions := @theorem_11_33_partitions

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
