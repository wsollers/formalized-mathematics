import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Borel
import Mathlib.Topology.TietzeExtension

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
open scoped ENNReal Function
variable {X : Type*}

theorem helper_vitali {K : Set ℝ} (b : K ⊆ Icc 0 1) (p : volume K ≠ 0) :
    ∃ V ⊆ K, ¬ NullMeasurableSet V volume := by
  let R : Setoid ℝ := {
    r := fun x y => ∃ q : ℚ, x + q = y
    iseqv := {
      refl := fun x => ⟨0,by simp⟩
      symm := by
        rintro x y ⟨q,rfl⟩
        exact ⟨-q,by simp⟩
      trans := by
        rintro x y z ⟨q,rfl⟩ ⟨r,rfl⟩
        exact ⟨q+r,by simp [add_assoc]⟩ } }
  let f := Quotient.mk R
  obtain ⟨V,v,i,e⟩ := (show SurjOn f K (f '' K) from Subset.rfl).exists_subset_injOn_image_eq
  let T := fun q : ℚ => (fun x : ℝ => x + q) ⁻¹' V
  have m (q : ℚ) : volume (T q) = volume V := measure_preimage_add_right _ _ _
  have n : volume V ≠ 0 := by
    intro z
    apply p
    apply measure_mono_null (t := ⋃ q, T q) _ (measure_iUnion_null fun q => (m q).trans z)
    intro x xK
    have hx : f x ∈ f '' V := e.symm ▸ mem_image_of_mem f xK
    obtain ⟨y,yV,eq⟩ := hx
    obtain ⟨q,hq⟩ : ∃ q : ℚ, x + q = y := Quotient.exact eq.symm
    exact mem_iUnion.mpr ⟨q,show x + (q:ℝ) ∈ V from hq.symm ▸ yV⟩
  refine ⟨V,v,fun h => ?_⟩
  let I := Icc (0 : ℚ) 1
  haveI : Infinite I := Set.infinite_coe_iff.mpr (Set.Icc_infinite (by norm_num : (0 : ℚ) < 1))
  have d : Pairwise (Disjoint on fun q : I => T q) := by
    intro q r ne
    apply disjoint_left.mpr
    intro x hx hy
    change x + (q.val:ℝ) ∈ V at hx
    change x + (r.val:ℝ) ∈ V at hy
    have eq := i hx hy (Quotient.sound (s := R) (show ∃ a : ℚ,
      x + (q.val:ℝ) + a = x + (r.val:ℝ) from ⟨r.val-q.val,by push_cast; ring⟩))
    apply ne
    apply Subtype.ext
    exact_mod_cast add_left_cancel eq
  have u : (⋃ q : I, T q) ⊆ Icc (-1:ℝ) 1 := by
    intro x hx
    obtain ⟨q,t⟩ := mem_iUnion.mp hx
    obtain ⟨l,g⟩ := b (v (show x + (q.val:ℝ) ∈ V from t))
    have q0 : (0:ℝ) ≤ q.val := by exact_mod_cast q.property.1
    have q1 : (q.val:ℝ) ≤ 1 := by exact_mod_cast q.property.2
    constructor <;> linarith
  have a := measure_mono u (μ := volume)
  rw [measure_iUnion₀ (fun _ _ h => (d h).aedisjoint)
    (fun q => h.preimage (measurePreserving_add_right volume (q.val:ℝ)).quasiMeasurePreserving)] at a
  simp only [m, ENNReal.tsum_const_eq_top_of_ne_zero n, Real.volume_Icc] at a
  exact ENNReal.ofReal_ne_top (top_unique a)
noncomputable abbrev VitaliSubset := @helper_vitali

open Chapter02

theorem helper_compact_code :
    ∃ K : Set ℝ, K ⊆ Icc 0 1 ∧ IsCompact K ∧ volume K ≠ 0 ∧
      ∃ g : ℝ → ℝ, Continuous g ∧ InjOn g K ∧ MapsTo g K cantorSet := by
  obtain ⟨q,s⟩ := exists_surjective_nat ℚ
  let A := Icc (0:ℝ) 1 \ range (fun n => (q n:ℝ))
  have z : volume A = 1 := by
    unfold A
    rw [measure_sdiff_null ((countable_range _).measure_zero _), Real.volume_Icc]
    norm_num
  have a : MeasurableSet A := measurableSet_Icc.diff (countable_range _).measurableSet
  obtain ⟨K,k,c,p⟩ := a.exists_isCompact_sdiff_lt (μ := volume) (by simp [z])
    (one_ne_zero : (1:ℝ≥0∞) ≠ 0)
  refine ⟨K,fun _ t => (k t).1,c,fun h => ?_,?_⟩
  · rw [measure_sdiff_null h,z] at p
    exact lt_irrefl _ p
  let U := fun n => {x : K | (q n:ℝ) < x.val}
  have o (n : ℕ) : IsClopen (U n) := by
    refine ⟨?_,isOpen_lt continuous_const continuous_subtype_val⟩
    have e : U n = {x : K | (q n:ℝ) ≤ x.val} := by
      ext x
      change (q n:ℝ) < x.val ↔ (q n:ℝ) ≤ x.val
      exact ⟨le_of_lt,fun h => lt_of_le_of_ne h fun eq => (k x.property).2 ⟨n,eq⟩⟩
    rw [e]
    exact isClosed_le continuous_const continuous_subtype_val
  let code := fun x : K => fun n => (U n).boolIndicator x
  have cc : Continuous code := continuous_pi fun n =>
    (continuous_boolIndicator_iff_isClopen _).mpr (o n)
  have sep (x y : K) (l : x.val < y.val) : code x ≠ code y := by
    obtain ⟨r,h,t⟩ := exists_rat_btwn l
    obtain ⟨n,rfl⟩ := s r
    intro eq
    have hy := ((U n).mem_iff_boolIndicator y).mp t
    have hx := ((U n).mem_iff_boolIndicator x).mpr ((congrFun eq n).trans hy)
    exact h.not_ge (le_of_lt hx)
  let f : C(K,ℝ) := ⟨fun x => (cantorSetHomeomorphNatToBool.symm (code x)).val,
    continuous_subtype_val.comp (cantorSetHomeomorphNatToBool.symm.continuous.comp cc)⟩
  obtain ⟨g,e⟩ := ContinuousMap.exists_extension' c.isClosed.isClosedEmbedding_subtypeVal f
  have eq (x : K) : g x.val = (cantorSetHomeomorphNatToBool.symm (code x)).val :=
    congrFun e x
  refine ⟨g,g.continuous,?_,?_⟩
  · intro x hx y hy h
    have t := cantorSetHomeomorphNatToBool.symm.injective
      (Subtype.ext (((eq ⟨x,hx⟩).symm.trans h).trans (eq ⟨y,hy⟩)))
    exact le_antisymm (le_of_not_gt fun l => sep _ _ l t.symm) (le_of_not_gt fun l => sep _ _ l t)
  · intro x hx
    exact (show g x = _ from eq ⟨x,hx⟩).symm ▸
      (cantorSetHomeomorphNatToBool.symm (code ⟨x,hx⟩)).property
noncomputable abbrev CompactCantorCode := @helper_compact_code

theorem theorem_11_18_failure :
    ∃ f g : ℝ → ℝ, Measurable (show NullMeasurableSpace ℝ volume → ℝ from f) ∧
      Continuous g ∧ ¬ Measurable (show NullMeasurableSpace ℝ volume → ℝ from f ∘ g) := by
  obtain ⟨K,k,c,p,g,u,i,m⟩ := helper_compact_code
  obtain ⟨V,v,h⟩ := helper_vitali k p
  let T := g '' V
  have z : volume T = 0 := measure_mono_null (m.mono_left v).image_subset
    (helper_cantor_eq ▸ remarks_11_11_f.2.2.2)
  let f := T.indicator (fun _ => (1:ℝ))
  have t : MeasurableSet (α := NullMeasurableSpace ℝ volume) T :=
    NullMeasurableSet.of_null z
  refine ⟨f,g,measurable_const.indicator t,u,fun l => h ?_⟩
  have a : NullMeasurableSet {x : ℝ | 0 < f (g x)} volume := l measurableSet_Ioi
  have e : V = K ∩ {x | 0 < f (g x)} := by
    ext x
    simp only [mem_inter_iff,mem_setOf_eq,f,indicator, T]
    by_cases b : g x ∈ g '' V
    · obtain ⟨y,yv,e⟩ := b
      by_cases d : x ∈ K
      · have r := i (v yv) d e
        subst y
        simp [yv,d,show g x ∈ g '' V from mem_image_of_mem _ yv]
      · have n : x ∉ V := fun a => d (v a)
        simp [n,d]
    · have n : x ∉ V := fun a => b (mem_image_of_mem _ a)
      simp [b,n]
  rw [e]
  exact c.measurableSet.nullMeasurableSet.inter a
noncomputable abbrev CompositionFailure := @theorem_11_18_failure

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
