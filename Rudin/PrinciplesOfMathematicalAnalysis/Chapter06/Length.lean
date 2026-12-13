import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Curves
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.VectorNorm
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.VectorMeanValue

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u v : ℝ → V}

theorem theorem_6_27_chord (C : ContinuousOn u (Icc a b))
    (D : ∀ t ∈ Ioo a b, HasDerivAt u (v t) t)
    (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b)
    (H : ∀ s ∈ Icc x y, ∀ t ∈ Icc x y, dist (v s) (v t) < ε) (t : ℝ) (ht : t ∈ Icc x y) :
    |‖u y-u x‖ - ‖v t‖*(y-x)| ≤ ε*(y-x) := by
  rcases l.eq_or_lt with e|p
  · subst y; simp
  have E (s : ℝ) (hs : s ∈ Ioo x y) :
      HasDerivAt (fun r => u r-r • v t) (v s-v t) s := by
    simpa using! (D s ⟨hx.trans_lt hs.1,hs.2.trans_le hy⟩).sub
      ((hasDerivAt_id' s).smul_const (v t))
  obtain ⟨s,hs,A⟩ := Chapter05.theorem_5_19 (v := fun r => v r-v t) p
    ((C.mono (Icc_subset_Icc hx hy)).sub (continuousOn_id.smul continuousOn_const)) E
  have T := H s (Ioo_subset_Icc_self hs) t ht
  rw [dist_eq_norm] at T
  have K := abs_norm_sub_norm_le (u y-u x) ((y-x) • v t)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr p),mul_comm (y-x),
    sub_smul,show u y-u x-(y • v t-x • v t) = u y-y • v t-(u x-x • v t) by abel] at K
  exact K.trans (A.trans (by rw [mul_comm ε]; exact mul_le_mul_of_nonneg_left T.le (sub_nonneg.mpr p.le)))
noncomputable abbrev ChordSpeedError := @theorem_6_27_chord

theorem theorem_6_27_approx (hab : a ≤ b) (C : ContinuousOn u (Icc a b))
    (D : ∀ t ∈ Ioo a b, HasDerivAt u (v t) t) (K : ContinuousOn v (Icc a b))
    (he : 0 < ε) (P : List ℝ) :
    ∃ Q, Refines a b Q P ∧
      |PolygonalLength u a b Q - RiemannIntegral (fun t => ‖v t‖) a b| < ε := by
  obtain ⟨η,hη,U⟩ := helper_budget (b-a) he
  obtain ⟨δ,hδ,T⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous K) η hη
  obtain ⟨R,J⟩ := helper_fine a b hδ
  let Q := P++R
  refine ⟨Q,(definition_6_3_common P R a b).1,?_⟩
  have A (x y : ℝ) (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b) (h : Uncut Q x y) :
      ‖u y-u x‖-η*(y-x) ≤ CellInf (fun t => ‖v t‖) x y*(y-x) ∧
      CellSup (fun t => ‖v t‖) x y*(y-x) ≤ ‖u y-u x‖+η*(y-x) := by
    have L := J x y hx l hy (fun t ht => h t (List.mem_append_right P ht))
    have F (s : ℝ) (hs : s ∈ Icc x y) (t : ℝ) (ht : t ∈ Icc x y) :=
      T s (Icc_subset_Icc hx hy hs) t (Icc_subset_Icc hx hy ht)
        (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hs.1,hs.2,ht.1,ht.2])
    apply helper_weighted_extrema l (sub_nonneg.mpr l)
    intro t ht
    have E := abs_le.mp (theorem_6_27_chord C D hx l hy F t ht)
    constructor <;> linarith
  have L : PolygonalLength u a b Q - η*(b-a) ≤ LowerSum (fun t => ‖v t‖) id Q a b := by
    unfold PolygonalLength definition_6_26_polygon
    have Z := helper_telescoping Q id η a b
    simp only [id_eq] at Z
    rw [← Z,← helper_subtract]
    exact helper_local_compare hab fun x y hx l hy h => (A x y hx l hy h).1
  have B : UpperSum (fun t => ‖v t‖) id Q a b ≤ PolygonalLength u a b Q + η*(b-a) := by
    unfold PolygonalLength definition_6_26_polygon
    have Z := helper_telescoping Q id η a b
    simp only [id_eq] at Z
    rw [← Z,← helper_add_sum]
    exact helper_local_compare hab fun x y hx l hy h => (A x y hx l hy h).2
  obtain ⟨Y,Z⟩ := helper_sandwich (theorem_6_8 hab (monotone_id.monotoneOn _) K.norm) Q
  unfold RiemannIntegral definition_6_1_value
  rw [abs_lt]
  constructor <;> linarith
noncomputable abbrev FinePolygonApproximatesSpeedIntegral := @theorem_6_27_approx

theorem theorem_6_27 (hab : a ≤ b) (C : ContinuousOn u (Icc a b))
    (D : ∀ t ∈ Ioo a b, HasDerivAt u (v t) t) (K : ContinuousOn v (Icc a b)) :
    Rectifiable u a b ∧ CurveLength u a b = RiemannIntegral (fun t => ‖v t‖) a b := by
  let L := RiemannIntegral (fun t => ‖v t‖) a b
  have U : L ∈ upperBounds (range (PolygonalLength u a b)) := by
    rintro _ ⟨P,rfl⟩
    by_contra! h
    obtain ⟨Q,R,A⟩ := theorem_6_27_approx hab C D K (sub_pos.mpr h) P
    exact (not_lt.mpr (definition_6_26_refine u R)) (by
      unfold L at A; linarith [(abs_lt.mp A).2])
  have H : Rectifiable u a b := ⟨⟨hab,C⟩,L,U⟩
  have B := definition_6_26_lub H
  refine ⟨H,le_antisymm (B.2 U) ?_⟩
  by_contra! h
  obtain ⟨Q,_,A⟩ := theorem_6_27_approx hab C D K (sub_pos.mpr h) []
  have J : PolygonalLength u a b Q ≤ CurveLength u a b := B.1 (mem_range_self Q)
  linarith [(abs_lt.mp A).1]
noncomputable abbrev LengthEqualsIntegralOfSpeed := @theorem_6_27

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
