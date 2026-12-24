import Tao.Analysis2.Chapter06.PartialDerivatives
import Tao.Analysis1.Chapter10.MeanValue

/-! Theorem 6.3.8, PDF 138–139. Apply the one-variable mean
value theorem of Volume I to each component on a single coordinate
segment. Either order of the endpoints and zero increments are
allowed. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter10

theorem intervalSlope {g d : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt g (d t) t) :
    ∃ t ∈ Ioo a b, g b - g a = d t * (b-a) := by
  have hc : ContinuousOn g (Icc a b) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hm : DomainDifferentiable (Ioo a b) g := by
    intro t ht ha
    exact ⟨d t,definition_10_1_1_iff.mpr
      ⟨ht,ha,(hd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt⟩⟩
  obtain ⟨t,ht,he⟩ := corollary_10_2_9 h hc hm
  have hh := (withinD he).hasDerivAt (isOpen_Ioo.mem_nhds ht)
  exact ⟨t,ht,(div_eq_iff (sub_pos.mpr h).ne').mp (hh.unique (hd t (Ioo_subset_Icc_self ht)))⟩

theorem orientedSlope {g d : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ uIcc a b, HasDerivAt g (d t) t) :
    ∃ t ∈ uIcc a b, g b - g a = d t * (b-a) := by
  rcases lt_trichotomy a b with h|h|h
  · rw [uIcc_of_le h.le] at hd ⊢
    obtain ⟨t,ht,he⟩ := intervalSlope h hd
    exact ⟨t,Ioo_subset_Icc_self ht,he⟩
  · subst b
    exact ⟨a,by simp,by ring⟩
  · rw [uIcc_of_ge h.le] at hd ⊢
    obtain ⟨t,ht,he⟩ := intervalSlope h hd
    exact ⟨t,Ioo_subset_Icc_self ht,by linarith⟩

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {E : Set (RowVector n)} {f : RowVector n → RowVector m} {y : RowVector n}
variable {j : Fin n} {v t : ℝ} {a : RowVector m}

theorem translatedPartial (hp : HasPartial E f (y+t • basisRow j) j a) (i : Fin m) :
    HasDerivAt (fun s : ℝ => f (y+s • basisRow j) i) (a i) t := by
  have h := (p136_l52 hp.1).mp hp i
  rw [hasDerivAt_iff_tendsto_slope_zero] at h ⊢
  simpa only [zero_add,zero_smul,add_zero,add_smul,add_assoc] using h

theorem p138_l55 {D : RowVector n → RowVector m}
    (hp : ∀ t ∈ uIcc 0 v, HasPartial E f (y+t • basisRow j) j (D (y+t • basisRow j)))
    (i : Fin m) :
    ∃ t ∈ uIcc 0 v, f (y+v • basisRow j) i - f y i = D (y+t • basisRow j) i * v := by
  obtain ⟨t,ht,he⟩ := orientedSlope (a := 0) (b := v)
    (g := fun s : ℝ => f (y+s • basisRow j) i)
    (d := fun s : ℝ => D (y+s • basisRow j) i) (fun s hs => translatedPartial (hp s hs) i)
  exact ⟨t,ht,by simpa using he⟩

abbrev ComponentCoordinateSlope := @p138_l55

theorem p139_l04 {D : RowVector n → RowVector m} {x : RowVector n} {η : ℝ}
    (hp : ∀ t ∈ uIcc 0 v, HasPartial E f (y+t • basisRow j) j (D (y+t • basisRow j)))
    (hu : ∀ t ∈ uIcc 0 v, ‖D (y+t • basisRow j) - D x‖ ≤ η) (i : Fin m) :
    |(f (y+v • basisRow j) - f y - v • D x) i| ≤ η * |v| := by
  obtain ⟨s,hs,he⟩ := p138_l55 hp i
  have h := (coordinateLeNorm _ i).trans (hu s hs)
  rw [PiLp.sub_apply] at h
  rw [PiLp.sub_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,he,
    mul_comm v,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

abbrev CoordinateComponentError := @p139_l04

theorem p139_l23 {D : RowVector n → RowVector m} {x : RowVector n} {ε : ℝ}
    (hp : ∀ t ∈ uIcc 0 v, HasPartial E f (y+t • basisRow j) j (D (y+t • basisRow j)))
    (hu : ∀ t ∈ uIcc 0 v, ‖D (y+t • basisRow j) - D x‖ ≤ ε / (n * (m:ℝ))) :
    ‖f (y+v • basisRow j) - f y - v • D x‖ ≤ ε * |v| / n := by
  apply le_trans (normLeTaxicab _)
  apply le_trans (Finset.sum_le_sum (fun i _ => p139_l04 hp hu i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact le_of_eq (by field_simp)

abbrev CoordinateStepError := @p139_l23

end

end Tao.Analysis2.Chapter06
