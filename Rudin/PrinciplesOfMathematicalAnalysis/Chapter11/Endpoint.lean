import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.SetAdditivity
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory
open scoped ENNReal
open Classical

def exercise_11_15 (A : Set ℝ) : ℝ :=
  volume.real A + if A ∈ Ultrafilter.of (𝓝[>] (0:ℝ)) then 1 else 0
noncomputable abbrev EndpointCharge := @exercise_11_15

local notation "J" => exercise_11_15
local notation "U" => Ultrafilter.of (𝓝[>] (0:ℝ))

theorem exercise_11_15_add {A B : Set ℝ} (a : A ⊆ Ioc 0 1) (b : B ⊆ Ioc 0 1)
    (m : MeasurableSet B) (h : Disjoint A B) : J (A ∪ B) = J A + J B := by
  have z : ¬ (A ∈ U ∧ B ∈ U) := by
    rintro ⟨p,q⟩
    have t := inter_mem p q
    rw [disjoint_iff_inter_eq_empty.mp h] at t
    exact empty_notMem _ t
  simp only [exercise_11_15,measureReal_union h m
    (measure_ne_top_of_subset a measure_Ioc_lt_top.ne)
    (measure_ne_top_of_subset b measure_Ioc_lt_top.ne),Ultrafilter.union_mem_iff]
  split_ifs <;> grind
noncomputable abbrev EndpointAdditive := @exercise_11_15_add

theorem exercise_11_15_values {a b : ℝ} (l : 0 < a) (k : a ≤ b) :
    J (Icc a b) = b-a ∧ J (Ico a b) = b-a ∧ J (Ioc a b) = b-a ∧ J (Ioo a b) = b-a ∧
      J (Ioc 0 b) = 1+b ∧ J (Ioo 0 b) = 1+b := by
  have r (A : Set ℝ) (h : A ⊆ Ici a) : A ∉ U := by
    intro u
    obtain ⟨x,hx,y⟩ := Filter.nonempty_of_mem (inter_mem
      (show A ∈ (U:Filter ℝ) from u) (Ultrafilter.of_le _ (Ioo_mem_nhdsGT l)))
    exact y.2.not_ge (h hx)
  have p := l.trans_le k
  have u : Ioo 0 b ∈ U := Ultrafilter.of_le _ (Ioo_mem_nhdsGT p)
  have v : Ioc 0 b ∈ U := mem_of_superset u Ioo_subset_Ioc_self
  simp only [exercise_11_15,if_neg (r _ Icc_subset_Ici_self),if_neg (r _ Ico_subset_Ici_self),
    if_neg (r _ (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)),
    if_neg (r _ (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)),if_pos u,if_pos v,
    measureReal_def,Real.volume_Icc,Real.volume_Ioc,Real.volume_Ico,Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr k),sub_zero,ENNReal.toReal_ofReal p.le]
  simp [add_comm]
noncomputable abbrev EndpointIntervals := @exercise_11_15_values

theorem exercise_11_15_nonregular {F : Set ℝ} (c : IsClosed F) (s : F ⊆ Ioc 0 1) :
    J F + 1/2 < J (Ioc 0 1) := by
  have p : F ∉ U := by
    have z : Fᶜ ∈ U := Ultrafilter.of_le _ (mem_nhdsWithin_of_mem_nhds
      (c.isOpen_compl.mem_nhds (fun h => (lt_irrefl (0:ℝ)) (s h).1)))
    intro h
    obtain ⟨x,hx,n⟩ := Filter.nonempty_of_mem (inter_mem h z)
    exact n hx
  rw [(exercise_11_15_values zero_lt_one le_rfl).2.2.2.2.1,exercise_11_15,if_neg p]
  have l := measureReal_mono (μ := volume) s measure_Ioc_lt_top.ne
  rw [Real.volume_real_Ioc_of_le zero_le_one] at l
  linarith
noncomputable abbrev NotInnerRegular := @exercise_11_15_nonregular

theorem exercise_11_15_no_extension (C : Set (Set ℝ)) (r : definition_11_1_sigma C)
    (φ : Set ℝ → EReal) (u : definition_11_2 C φ) (h : definition_11_2_countable C φ)
    (e : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → Ioc a 1 ∈ C ∧ φ (Ioc a 1) = ↑(J (Ioc a 1))) :
    False := by
  let d := fun n : ℕ => 1 / ((n:ℝ)+1)
  have p (n) : 0 < d n := by unfold d; positivity
  have l (n) : d n ≤ 1 := by unfold d; exact div_le_one_of_le₀ (by simp) (by positivity)
  let S := fun n => Ioc (d n) 1
  have m : Monotone S := fun i j k => Ioc_subset_Ioc_left
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ k))
  have a : (⋃ n, S n) = Ioc 0 1 := by
    apply Subset.antisymm (iUnion_subset fun n => Ioc_subset_Ioc_left (p n).le)
    intro x hx
    obtain ⟨n,t⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hx.1)).exists
    exact mem_iUnion.mpr ⟨n,t,hx.2⟩
  have t := theorem_11_3 r.1 u h (s := S) (fun n => (e _ (p n).le (l n)).1)
    m (by rw [a];exact (e 0 le_rfl zero_le_one).1)
  rw [a,(e 0 le_rfl zero_le_one).2,(exercise_11_15_values zero_lt_one le_rfl).2.2.2.2.1] at t
  have b : (↑(1+1:ℝ):EReal) ≤ 1 := le_of_tendsto t (Eventually.of_forall fun n => by
    unfold S
    rw [(e _ (p n).le (l n)).2,(exercise_11_15_values (p n) (l n)).2.2.1]
    exact_mod_cast sub_le_self (1:ℝ) (p n).le)
  exact (show ¬ (1+1:ℝ) ≤ 1 by norm_num) (by exact_mod_cast b)
noncomputable abbrev NoSigmaExtension := @exercise_11_15_no_extension

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
