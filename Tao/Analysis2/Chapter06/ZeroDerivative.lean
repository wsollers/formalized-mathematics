import Tao.Analysis2.Chapter06.AxisMeanValue
import Tao.Analysis2.Chapter02.Connectedness

/-! Exercise 6.3.4 (PDF 141). Along a segment each component
has zero ordinary derivative. Apply the mean value theorem of
Volume I. In an open set this proves local constancy, and a
partition into two open sets would contradict connectedness. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology Chapter02

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {E : Set (RowVector n)} {f : RowVector n → RowVector m}
variable {x y v : RowVector n} {t : ℝ}

theorem zeroAlongLine (hx : x+t • v ∈ interior E)
    (hd : HasTotalDerivative E f (x+t • v) 0) :
    HasDerivAt (fun s : ℝ => f (x+s • v)) 0 t := by
  have hp := (lemma_6_3_5 hx hd v).2
  have hm := (lemma_6_3_5 hx hd (-v)).2
  have he : HasDerivAt (fun s : ℝ => f (x+t • v+s • v)) 0 0 := by
    rw [lineDerivative,← nhdsLT_sup_nhdsGT,tendsto_sup]
    refine ⟨?_,hp⟩
    simpa only [Function.comp_def,oppositeRay,neg_neg,Pi.zero_apply,neg_zero] using
      (hm.comp negativeLeft).neg
  rw [hasDerivAt_iff_tendsto_slope_zero] at he ⊢
  simpa only [zero_add,zero_smul,add_zero,add_smul,add_assoc] using he

theorem constantAlongSegment (ho : IsOpen E) (hd : ∀ x ∈ E, HasTotalDerivative E f x 0)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, x+t • (y-x) ∈ E) : f y = f x := by
  ext i
  have h (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt (fun s : ℝ => f (x+s • (y-x)) i) 0 t :=
    rowDerivative.mp (zeroAlongLine (x := x) (v := y-x) (t := t)
      (by rw [ho.interior_eq]; exact hs t ht) (hd _ (hs t ht))) i
  obtain ⟨t,ht,he⟩ := intervalSlope (d := fun _ => 0) zero_lt_one h
  simpa [sub_eq_zero] using he

theorem exercise_6_3_4 (hd : ∀ x, HasTotalDerivative univ f x 0) :
    ∃ c, ∀ x, f x = c :=
  ⟨f 0,fun x => constantAlongSegment (y := x) isOpen_univ (fun y _ => hd y) (fun _ _ => mem_univ _)⟩

abbrev ZeroDerivativeConstant := @exercise_6_3_4

theorem locallyConstantFiber (ho : IsOpen E) (hd : ∀ x ∈ E, HasTotalDerivative E f x 0)
    (P : RowVector m → Prop) : IsOpen {x | x ∈ E ∧ P (f x)} := by
  apply Metric.isOpen_iff.mpr
  rintro x ⟨hx,hP⟩
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨r,hr,fun y hy => ⟨hs hy,?_⟩⟩
  have h (t : ℝ) (ht : t ∈ Icc 0 1) : x+t • (y-x) ∈ E := by
    apply hs
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    rw [Metric.mem_ball,dist_eq_norm] at hy
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy
  rw [constantAlongSegment ho hd h]
  exact hP

theorem exercise_6_3_4_connected (ho : IsOpen E) (hc : ConnectedSubset dist E)
    (hd : ∀ x ∈ E, HasTotalDerivative E f x 0) : ∃ c, ∀ x ∈ E, f x = c := by
  obtain ⟨⟨x,hx⟩,h⟩ := (connectedBridge E).mp hc
  refine ⟨f x,fun y hy => ?_⟩
  by_contra hn
  have hu := locallyConstantFiber ho hd (fun a => a = f x)
  have hv := locallyConstantFiber ho hd (fun a => a ≠ f x)
  obtain ⟨z,_,⟨_,hz⟩,_,hz'⟩ := h _ _ hu hv
    (fun z hz => by
      by_cases he : f z = f x
      · exact Or.inl ⟨hz,he⟩
      · exact Or.inr ⟨hz,he⟩)
    ⟨x,hx,hx,rfl⟩ ⟨y,hy,hy,hn⟩
  exact hz' hz

abbrev ZeroDerivativeConstantOnConnectedOpenSet := @exercise_6_3_4_connected

end

end Tao.Analysis2.Chapter06
