import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.CompactPrimitives

/-!
# Finite graphs and approximation on compact sets

Suppose K is compact and equal to its hull for holomorphic functions
on U. Choose a compact neighborhood A inside U. Finitely many functions
separate its boundary from K. Appending them to the ordinary coordinates
gives a graph which misses the boundary of A even over the closed box.

First take U to be all of complex space. The graph equations are then
entire, so we may cut out a small tube by finitely many inequalities.
Extend across one cut at a time, agreeing where the equation vanishes.
We can now approximate on K by pulling back a Taylor sum as on p. 145.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cartan
open Chapter01 Chapter02 Set Filter Function Metric Complex
open scoped Topology ContDiff
open BallCuts
variable {n k : ℕ} {U V K : Set (Space n)} {f : Space n → ℂ}

lemma encloseGraph (op : IsOpen U) (full : Full U K) {A : Set (Space n)}
    (compact : IsCompact A) (sub : A ⊆ U) (inside : K ⊆ interior A) :
    ∃ (m : ℕ) (r : Radius m) (F : Space n → Space m) (L : Space m → Space n),
      DifferentiableOn ℂ F U ∧ Differentiable ℂ L ∧ LeftInverse L F ∧
      MapsTo F K (definition_1_1_1 0 r) ∧
      ∀ z ∈ A, F z ∈ closure (definition_1_1_1 0 r) → z ∈ interior A := by
  classical
  let shell := A \ interior A
  choose g hol keep exclude using fun x : shell =>
    exercise_2_6_14 (sub x.property.1) (mt (fun h => inside (full.saturated h)) x.property.2)
      (show (0:ℝ) < 1/2 by norm_num) 2
  let outside (i : shell) := U ∩ {z | 1 < ‖g i z‖}
  have cover : shell ⊆ ⋃ i, outside i := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩,sub hz.1,(show (1:ℝ) < 2 by norm_num).trans_le (exclude ⟨z,hz⟩)⟩
  obtain ⟨indices,finite⟩ := (compact.diff isOpen_interior).elim_finite_subcover outside
    (fun i => (hol i).continuousOn.norm.isOpen_inter_preimage op isOpen_Ioi) cover
  obtain ⟨R,pos,bound⟩ := full.compact.isBounded.exists_pos_norm_lt
  let ι := Fin n ⊕ ↥indices
  let m := Fintype.card ι
  let e : ι ≃ Fin m := Fintype.equivFin _
  let radii : ι → ℝ := Sum.elim (fun _ => R) (fun _ => 1)
  let r : Radius m := ⟨radii ∘ e.symm,fun i => by
    rw [comp_apply]
    cases e.symm i <;> simp [radii,pos]⟩
  let coord : ι → Space n → ℂ := Sum.elim (fun i z => z i) (fun j => g j.val)
  let F (x : Space n) : Space m := fun i => coord (e.symm i) x
  let L (z : Space m) : Space n := fun i => z (e (.inl i))
  refine ⟨m,r,F,L,differentiableOn_pi.mpr ?_,by unfold L; fun_prop,?_,?_,?_⟩
  · intro i
    change DifferentiableOn ℂ (coord (e.symm i)) U
    cases e.symm i with
    | inl j => exact (show Differentiable ℂ (fun z : Space n => z j) by fun_prop).differentiableOn
    | inr j => exact hol j.val
  · intro z
    funext i
    simp [L,F,coord]
  · intro z hz i
    apply mem_ball_zero_iff.mpr
    change ‖coord (e.symm i) z‖ < radii (e.symm i)
    cases e.symm i with
    | inl j => exact (norm_le_pi_norm z j).trans_lt (bound z hz)
    | inr j => exact (keep j.val z hz).trans_lt (by change (1:ℝ)/2 < 1; norm_num)
  intro z hz incoming
  by_contra out
  obtain ⟨i,hi,large⟩ := mem_iUnion₂.mp (finite (show z ∈ shell from ⟨hz,out⟩))
  rw [closed_box] at incoming
  have small := mem_closedBall_zero_iff.mp (incoming (e (.inr ⟨i,hi⟩)))
  exact (show 1 < ‖g i z‖ from large.2).not_ge (by simpa [r,radii,F,coord] using small)

-- The extra disc parameter turns the inequality into a coordinate
-- section after a shear. At a zero of f both sections coincide.
lemma liftCut (valid : Region k U) (hol : Differentiable ℂ f)
    (a : Space n → ℂ) (da : DifferentiableOn ℂ a (cut U f)) :
    ∃ b, DifferentiableOn ℂ b U ∧ ∀ x ∈ U, f x = 0 → b x = a x := by
  let T := shear f ⁻¹' cylinder U
  have inverse (z) : shear f (shear (-f) z) = z := by simpa using (shear_inverse (f := -f) z)
  have back : MapsTo (shear (-f)) (cylinder U) T := by
    intro z hz
    change shear f (shear (-f) z) ∈ cylinder U
    rwa [inverse]
  obtain ⟨opened,vanishing⟩ := valid.cylinder.vanish 0
  have openT : IsOpen T := opened.preimage (shear_diff hol).continuous
  let e := Pullback.equivalence openT opened (shear_diff hol).differentiableOn
    (shear_diff hol.neg).differentiableOn (mapsTo_preimage _ _) back
    (fun z _ => shear_inverse z) (fun z _ => inverse z) 0 1
  have van : Subsingleton (Dolbeault openT 0 1) :=
    ⟨fun x y => e.symm.injective (vanishing.elim _ _)⟩
  have sectionEq : face 0 ⁻¹' T = cut U f := by
    ext x
    simp [T,cylinder,shear,face,cut]
  rw [← sectionEq] at da
  obtain ⟨H,dH,eq⟩ := p148_l03 openT 0 van da
  have into : MapsTo (face 0) U (cylinder U) := by
    intro x hx
    simp [cylinder,face,hx]
  refine ⟨_,dH.comp ((shear_diff hol.neg).comp (face_diff 0)).differentiableOn
    (back.comp into),?_⟩
  intro x hx zero
  have fixed : shear (-f) (face 0 x) = face 0 x := by simp [shear,face,zero]
  rw [comp_apply,comp_apply,fixed]
  exact eq (show x ∈ face 0 ⁻¹' T by rw [sectionEq]; exact ⟨hx,by simp [zero]⟩)

def tube {ι : Type*} (D : Set (Space n)) (g : ι → Space n → ℂ) (s : Finset ι) :=
  {z ∈ D | ∀ i ∈ s, ‖g i z‖ < 1}

lemma liftTube {ι : Type*} {g : ι → Space n → ℂ} (hol : ∀ i, Differentiable ℂ (g i))
    (s : Finset ι) (poly : Region k U) (a : Space n → ℂ)
    (da : DifferentiableOn ℂ a (tube U g s)) :
    ∃ b, DifferentiableOn ℂ b U ∧ ∀ z ∈ U, (∀ i ∈ s, g i z = 0) → b z = a z := by
  classical
  induction s using Finset.induction_on generalizing U k with
  | empty =>
    have same : tube U g ∅ = U := by ext; simp [tube]
    rw [same] at da
    exact ⟨a,da,fun _ _ _ => rfl⟩
  | @insert i s fresh ih =>
    have eq : tube U g (insert i s) = tube (cut U (g i)) g s := by
      ext z
      simp [tube,cut,and_assoc]
    rw [eq] at da
    have inner : Region (k+1) (cut U (g i)) :=
      ⟨_,_,poly,hol i,rfl⟩
    obtain ⟨c,dc,ec⟩ := ih inner da
    obtain ⟨b,db,eb⟩ := liftCut poly (hol i) c dc
    refine ⟨b,db,fun z hz zero => ?_⟩
    have first := zero i (Finset.mem_insert_self _ _)
    rw [eb z hz first]
    exact ec z ⟨hz,by simp [first]⟩ (fun j hj => zero j (Finset.mem_insert_of_mem hj))

lemma graphEntire {m : ℕ} (A : Set (Space n)) (compact : IsCompact A)
    (v : IsOpen V) (sub : A ⊆ V)
    (r : Radius m) (F : Space n → Space m) (dF : Differentiable ℂ F)
    (L : Space m → Space n) (dL : Differentiable ℂ L) (left : LeftInverse L F)
    (edge : ∀ z ∈ A, F z ∈ closure (definition_1_1_1 0 r) → z ∈ interior A)
    (a : Space n → ℂ) (da : DifferentiableOn ℂ a V) :
    ∃ H : Space m → ℂ, DifferentiableOn ℂ H (definition_1_1_1 0 r) ∧
      ∀ z ∈ A, F z ∈ definition_1_1_1 0 r → H (F z) = a z := by
  classical
  let D := definition_1_1_1 0 r
  -- Compactness gives a positive lower bound on the size of the
  -- graph defect over the boundary of A.
  let B := closure D ∩ L ⁻¹' (A \ interior A)
  have cb : IsCompact B := (compact_box 0 r).inter_right
    ((compact.diff isOpen_interior).isClosed.preimage dL.continuous)
  let defect (x : Space m) := x - F (L x)
  have smooth : Differentiable ℂ defect := differentiable_id.sub (dF.comp dL)
  have gap : 0 ∉ defect '' B := by
    rintro ⟨z,hz,eq⟩
    have same : z = F (L z) := sub_eq_zero.mp eq
    exact hz.2.2 (edge _ hz.2.1 (same ▸ hz.1))
  obtain ⟨ε,pos,outside⟩ := Metric.isOpen_iff.mp
    (cb.image smooth.continuous).isClosed.isOpen_compl _ gap
  let g (i : Fin m) (x) := defect x i / (ε : ℂ)
  have hol (i) : Differentiable ℂ (g i) := by
    unfold g
    simp only [div_eq_mul_inv]
    fun_prop
  let T := tube D g Finset.univ
  have avoids (x) (hx : x ∈ T) (mem : L x ∈ A) : L x ∈ interior A := by
    by_contra missing
    have close : ‖defect x‖ < ε := by
      apply (pi_norm_lt_iff pos).mpr
      intro i
      have small := hx.2 i (Finset.mem_univ i)
      unfold g at small
      rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos pos,div_lt_iff₀ pos,one_mul] at small
      exact small
    exact outside (mem_ball_zero_iff.mpr close) ⟨x,⟨subset_closure hx.1,mem,missing⟩,rfl⟩
  -- The tube misses that boundary, so the pullback on A and zero
  -- elsewhere define a holomorphic function on the whole tube.
  let h := A.indicator a ∘ L
  have regular : DifferentiableOn ℂ h T := by
    intro x hx
    by_cases hit : L x ∈ A
    · have good := avoids x hx hit
      apply DifferentiableAt.differentiableWithinAt
      refine ((da.differentiableAt (v.mem_nhds (sub hit))).comp x (dL x)).congr_of_eventuallyEq ?_
      filter_upwards [dL.continuous.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds good)] with y hy
      exact indicator_of_mem (interior_subset hy) _
    apply DifferentiableAt.differentiableWithinAt
    refine (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [dL.continuous.continuousAt.preimage_mem_nhds
      (compact.isClosed.isOpen_compl.mem_nhds hit)] with y hy
    exact indicator_of_notMem hy _
  obtain ⟨b,db,agree⟩ := liftTube hol Finset.univ (show Region 0 D from ⟨r,rfl⟩) h regular
  refine ⟨b,db,fun z hz bound => ?_⟩
  rw [agree _ bound (fun i _ => by simp [g,defect,left z])]
  simp [h,left z,hz]

lemma entireApproximation : Approximation (univ : Set (Space n)) := by
  intro K compact sub V opened inside f df ε pos
  rcases K.eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · exact ⟨0,by fun_prop,by simp [empty]⟩
  have full := fullHull (p100_l03 n).2 compact sub
  obtain ⟨A,ca,hit,smallA⟩ := exists_compact_between full.compact opened inside
  obtain ⟨m,r,F,L,dF,dL,left,small,edge⟩ :=
    encloseGraph isOpen_univ full ca (subset_univ _) hit
  obtain ⟨G,analytic,agree⟩ := graphEntire A ca opened smallA r F
    (differentiableOn_univ.mp dF) L dL left edge f df
  have shrink (i : Fin m) : ∃ s : ℝ, 0 < s ∧ s < r.val i ∧ ∀ y ∈ K, ‖F y i‖ < s := by
    have c : ContinuousOn (fun y => ‖F y i‖) K :=
      ((continuous_apply i).comp_continuousOn (dF.continuousOn.mono sub)).norm
    obtain ⟨y,hy,maximal⟩ := compact.exists_isMaxOn ⟨x,hx⟩ c
    have bound : ‖F y i‖ < r.val i := mem_ball_zero_iff.mp (small (subsetHull sub hy) i)
    obtain ⟨s,lower,upper⟩ := exists_between bound
    exact ⟨s,(norm_nonneg _).trans_lt lower,upper,fun _ ht => lt_of_le_of_lt (maximal ht) lower⟩
  choose s sp less fit using shrink
  obtain ⟨J,polynomial,error⟩ := p145_l04 (s := ⟨s,sp⟩) less analytic pos
  refine ⟨_,polynomial.comp_differentiableOn dF,fun y hy => ?_⟩
  have nearby := error (F y) (fun i => mem_ball_zero_iff.mpr (fit i y hy))
  have equal : G (F y) = f y := agree y (interior_subset (hit (subsetHull sub hy)))
    (small (subsetHull sub hy))
  rw [equal] at nearby
  exact nearby

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cartan
