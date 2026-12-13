import Rudin.PrinciplesOfMathematicalAnalysis.Chapter06.Composition

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
open Filter Topology Set
noncomputable section
variable {a b c x y z m M ε : ℝ} {f g α β : ℝ → ℝ}
  {P Q : List ℝ} {W V : ℝ → ℝ → ℝ}

theorem helper_bracket (hab : a ≤ b) (hα : MonotoneOn α (Icc a b))
    (B : BoundedOnInterval f a b) (v : ℝ)
    (H : ∀ ε > 0, ∃ P, UpperSum f α P a b ≤ v+ε ∧ v-ε ≤ LowerSum f α P a b) :
    RSIntegrable f α a b ∧ RSIntegral f α a b = v := by
  have A : UpperIntegral f α a b ≤ v := by
    by_contra! h
    obtain ⟨P,U,_⟩ := H _ (half_pos (sub_pos.mpr h))
    linarith [(theorem_6_6_sandwich hab hα B P).2]
  have D : v ≤ LowerIntegral f α a b := by
    by_contra! h
    obtain ⟨P,_,L⟩ := H _ (half_pos (sub_pos.mpr h))
    linarith [(theorem_6_6_sandwich hab hα B P).1]
  have E := theorem_6_5 hab hα B
  exact ⟨⟨hab,hα,B,le_antisymm E (A.trans D)⟩,le_antisymm (E.trans A) D⟩
noncomputable abbrev IdentifyIntegralByDarbouxBounds := @helper_bracket

def helper_close (P : List ℝ) (f α : ℝ → ℝ) (a b ε : ℝ) : Prop :=
  UpperSum f α P a b ≤ RSIntegral f α a b+ε ∧
    RSIntegral f α a b-ε ≤ LowerSum f α P a b
noncomputable abbrev ApproximatesIntegral := @helper_close

theorem helper_approx (H : RSIntegrable f α a b) (he : 0 < ε) :
    ∃ P, ApproximatesIntegral P f α a b ε := by
  obtain ⟨P,U,L⟩ := theorem_6_6_approx H.1 H.2.1 H.2.2.1 he
  rw [← H.2.2.2] at U
  exact ⟨P,U.le,L.le⟩
noncomputable abbrev ApproximationByDarbouxSums := @helper_approx

theorem helper_pair (H : RSIntegrable f α a b) (K : RSIntegrable g β a b) (he : 0 < ε) :
    ∃ P, ApproximatesIntegral P f α a b ε ∧ ApproximatesIntegral P g β a b ε := by
  obtain ⟨P,U,L⟩ := helper_approx H he
  obtain ⟨Q,V,D⟩ := helper_approx K he
  have J := definition_6_3_common P Q a b
  obtain ⟨A,B⟩ := theorem_6_4 H.2.1 H.2.2.1 J.1
  obtain ⟨C,E⟩ := theorem_6_4 K.2.1 K.2.2.1 J.2
  exact ⟨P++Q,⟨B.trans U,L.trans A⟩,E.trans V,D.trans C⟩
noncomputable abbrev SimultaneousDarbouxApproximation := @helper_pair

theorem helper_add_sum (P : List ℝ) (W V : ℝ → ℝ → ℝ) (a b : ℝ) :
    CellSum P (fun x y => W x y + V x y) a b = CellSum P W a b + CellSum P V a b := by
  simpa using helper_linear P W V 1 1 a b
noncomputable abbrev AddCellSums := @helper_add_sum

theorem helper_scale_sum (P : List ℝ) (W : ℝ → ℝ → ℝ) (k a b : ℝ) :
    CellSum P (fun x y => k*W x y) a b = k*CellSum P W a b := by
  simpa using helper_linear P W W k 0 a b
noncomputable abbrev ScaleCellSums := @helper_scale_sum

theorem theorem_6_12_sums (H : RSIntegrable f α a b) (K : RSIntegrable g α a b)
    (P : List ℝ) :
    LowerSum f α P a b + LowerSum g α P a b ≤ LowerSum (fun t => f t+g t) α P a b ∧
    UpperSum (fun t => f t+g t) α P a b ≤ UpperSum f α P a b + UpperSum g α P a b := by
  have E (x y : ℝ) (hx : a ≤ x) (l : x ≤ y) (hy : y ≤ b) :=
    helper_cell_bounds (f := fun t => f t + g t) l
      (fun t ht => add_le_add (helper_extrema H.2.2.1 hx hy ht).1 (helper_extrema K.2.2.1 hx hy ht).1)
      (fun t ht => add_le_add (helper_extrema H.2.2.1 hx hy ht).2 (helper_extrema K.2.2.1 hx hy ht).2)
  unfold LowerSum UpperSum definition_6_2_lower definition_6_2_upper
  rw [← helper_add_sum,← helper_add_sum]
  constructor
  · apply helper_compare P H.1
    intro x y hx l hy
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (E x y hx l hy).1 (definition_6_2_bounds H.2.1 hx l hy).2.1
  apply helper_compare P H.1
  intro x y hx l hy
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (E x y hx l hy).2.2 (definition_6_2_bounds H.2.1 hx l hy).2.1
noncomputable abbrev DarbouxSumsOfAddition := @theorem_6_12_sums

theorem theorem_6_12 (H : RSIntegrable f α a b) (K : RSIntegrable g α a b) :
    RSIntegrable (fun t => f t + g t) α a b ∧
    RSIntegral (fun t => f t + g t) α a b = RSIntegral f α a b + RSIntegral g α a b := by
  obtain ⟨A,U⟩ := H.2.2.1
  obtain ⟨B,V⟩ := K.2.2.1
  apply helper_bracket H.1 H.2.1 ⟨A+B,fun t ht => (abs_add_le _ _).trans (add_le_add (U t ht) (V t ht))⟩
  intro ε he
  obtain ⟨P,⟨u,l⟩,v,k⟩ := helper_pair H K (half_pos he)
  obtain ⟨L,S⟩ := theorem_6_12_sums H K P
  exact ⟨P,by linarith,by linarith⟩
noncomputable abbrev IntegralOfSum := @theorem_6_12

theorem helper_scale_enclosure (H : RSIntegrable f α a b) (c : ℝ) (P : List ℝ) :
    let l := if 0 ≤ c then CellInf f else CellSup f
    let u := if 0 ≤ c then CellSup f else CellInf f
    c * CellSum P (fun x y => l x y * (α y-α x)) a b ≤ LowerSum (fun t => c*f t) α P a b ∧
    UpperSum (fun t => c*f t) α P a b ≤ c * CellSum P (fun x y => u x y * (α y-α x)) a b := by
  intro l u
  have E (x y : ℝ) (hx : a ≤ x) (h : x ≤ y) (hy : y ≤ b) :
      c*l x y ≤ CellInf (fun t => c*f t) x y ∧
      CellSup (fun t => c*f t) x y ≤ c*u x y := by
    have B (t : ℝ) (ht : t ∈ Icc x y) : c*l x y ≤ c*f t ∧ c*f t ≤ c*u x y := by
      obtain ⟨L,U⟩ := helper_extrema H.2.2.1 hx hy ht
      unfold l u
      split
      next hc => exact ⟨mul_le_mul_of_nonneg_left L hc,mul_le_mul_of_nonneg_left U hc⟩
      next hc => exact ⟨mul_le_mul_of_nonpos_left U (le_of_not_ge hc),mul_le_mul_of_nonpos_left L (le_of_not_ge hc)⟩
    have A := helper_cell_bounds (f := fun t => c*f t) h (fun t ht => (B t ht).1) (fun t ht => (B t ht).2)
    exact ⟨A.1,A.2.2⟩
  rw [← helper_scale_sum,← helper_scale_sum]
  constructor
  · apply helper_compare P H.1
    intro x y hx h hy
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (E x y hx h hy).1 (definition_6_2_bounds H.2.1 hx h hy).2.1
  apply helper_compare P H.1
  intro x y hx h hy
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (E x y hx h hy).2 (definition_6_2_bounds H.2.1 hx h hy).2.1
noncomputable abbrev SignedScalingOfDarbouxBounds := @helper_scale_enclosure

theorem theorem_6_12_scale (H : RSIntegrable f α a b) (c : ℝ) :
    RSIntegrable (fun t => c*f t) α a b ∧
    RSIntegral (fun t => c*f t) α a b = c*RSIntegral f α a b := by
  obtain ⟨K,U⟩ := H.2.2.1
  apply helper_bracket H.1 H.2.1 ⟨|c| * K,fun t ht => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (U t ht) (abs_nonneg _)⟩
  intro ε he
  obtain ⟨η,hη,D⟩ := helper_budget |c| he
  obtain ⟨P,u,l⟩ := helper_approx H hη
  have A := helper_scale_enclosure H c P
  by_cases hc : 0 ≤ c
  · simp only [if_pos hc,abs_of_nonneg hc] at A D
    change c*LowerSum f α P a b ≤ _ ∧ _ ≤ c*UpperSum f α P a b at A
    exact ⟨P,by nlinarith [A.2],by nlinarith [A.1]⟩
  simp only [if_neg hc,abs_of_neg (not_le.mp hc)] at A D
  change c*UpperSum f α P a b ≤ _ ∧ _ ≤ c*LowerSum f α P a b at A
  exact ⟨P,by nlinarith [A.2],by nlinarith [A.1]⟩
noncomputable abbrev IntegralOfScalarMultiple := @theorem_6_12_scale


theorem theorem_6_12_b (H : RSIntegrable f α a b) (K : RSIntegrable g α a b)
    (h : ∀ t ∈ Icc a b, f t ≤ g t) :
    RSIntegral f α a b ≤ RSIntegral g α a b := by
  have A := (definition_6_2_exists H.1 H.2.1 H.2.2.1).1
  apply A.2
  refine forall_mem_range.mpr fun P => le_trans ?_ (theorem_6_6_sandwich K.1 K.2.1 K.2.2.1 P).1
  apply helper_compare P H.1
  intro x y hx l hy
  apply mul_le_mul_of_nonneg_right _ (definition_6_2_bounds H.2.1 hx l hy).2.1
  apply le_csInf ((nonempty_Icc.mpr l).image g)
  rintro _ ⟨t,ht,rfl⟩
  exact (helper_extrema H.2.2.1 hx hy ht).1.trans (h t (Icc_subset_Icc hx hy ht))
noncomputable abbrev IntegralPreservesOrder := @theorem_6_12_b

theorem helper_sandwich (H : RSIntegrable f α a b) (P : List ℝ) :
    LowerSum f α P a b ≤ RSIntegral f α a b ∧ RSIntegral f α a b ≤ UpperSum f α P a b := by
  obtain ⟨L,U⟩ := theorem_6_6_sandwich H.1 H.2.1 H.2.2.1 P
  exact ⟨L,H.2.2.2.trans_le U⟩
noncomputable abbrev IntegralBetweenSums := @helper_sandwich

theorem theorem_6_12_d (H : RSIntegrable f α a b) (B : ∀ t ∈ Icc a b, |f t| ≤ M) :
    |RSIntegral f α a b| ≤ M*(α b-α a) := by
  obtain ⟨l,u⟩ := helper_sandwich H []
  obtain ⟨p,_,q⟩ := definition_6_2_sum_bounds (f := f) H.1 H.2.1
    (fun t ht => abs_le.mp (B t ht)) []
  exact abs_le.mpr ⟨by linarith,u.trans q⟩
noncomputable abbrev IntegralBoundByUniformBound := @theorem_6_12_d

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter06
