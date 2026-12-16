import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Independence

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "S" => definition_10_26_simplex
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

variable {D : Set (R k)} {Φ : (R k) → R k}

def definition_10_44 (f : (R k) → ℝ) := definition_10_13_term id f
noncomputable abbrev VolumeElement := @definition_10_44

theorem definition_10_44_jacobian (f : (R k) → ℝ) :
    F (definition_10_44 f) D Φ = ∫ u in D, f (Φ u) * (fderiv ℝ Φ u).det := by
  simp only [definition_10_44,definition_10_13_term,definition_10_11_integral,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl
noncomputable abbrev VolumeDensity := @definition_10_44_jacobian

theorem definition_10_44_substitution (m : MeasurableSet D) (h : InjOn Φ D)
    (c : ∀ x ∈ D, DifferentiableAt ℝ Φ x) (p : ∀ x ∈ D, 0 ≤ (fderiv ℝ Φ x).det)
    (f : (R k) → ℝ) :
    F (definition_10_44 f) D Φ = ∫ x in Φ '' D, f x := by
  rw [definition_10_44_jacobian,integral_image_eq_integral_abs_det_fderiv_smul volume m
    (f' := fderiv ℝ Φ) (fun x hx => (c x hx).hasFDerivAt.hasFDerivWithinAt) h]
  apply setIntegral_congr_fun m
  intro x hx
  simp [abs_of_nonneg (p x hx),mul_comm]
noncomputable abbrev PositiveVolumeIntegral := @definition_10_44_substitution

theorem definition_10_44_volume (m : MeasurableSet D) (h : InjOn Φ D)
    (c : ∀ x ∈ D, DifferentiableAt ℝ Φ x) (p : ∀ x ∈ D, 0 ≤ (fderiv ℝ Φ x).det) :
    F (definition_10_44 1) D Φ = volume.real (Φ '' D) := by
  rw [definition_10_44_substitution m h c p]
  simp
noncomputable abbrev ParametricVolume := @definition_10_44_volume

def helper_region (t : List ((R k) → R k)) := ⋃ T ∈ t, T '' Q k
noncomputable abbrev UnionOfSimplexImages := @helper_region

def helper_positive (E : Set (R k)) (T : (R k) → R k) :=
  definition_10_30 E T ∧ InjOn T (Q k) ∧
    ∀ x ∈ interior (Q k), 0 < (fderiv ℝ T x).det
noncomputable abbrev PositiveParametrization := @helper_positive

def helper_decomposition (E : Set (R k)) (t : List ((R k) → R k)) :=
  (∀ T ∈ t, helper_positive E T) ∧ t.Pairwise fun T U =>
    Disjoint (interior (T '' Q k)) (interior (U '' Q k))
noncomputable abbrev PositiveCellDecomposition := @helper_decomposition

theorem helper_region_compact {E : Set (R k)} {t : List ((R k) → R k)}
    (h : ∀ T ∈ t, helper_positive E T) :
    IsCompact (helper_region t) ∧ helper_region t ⊆ E := by
  constructor
  · exact t.finite_toSet.isCompact_biUnion fun T ht =>
      example_10_4_compact.image_of_continuousOn
        fun x hx => ((h T ht).1.2.2 x hx).continuousAt.continuousWithinAt
  exact iUnion₂_subset fun T ht => (h T ht).1.2.1.image_subset
noncomputable abbrev CompactRegion := @helper_region_compact

theorem helper_image_edge {T : (R k) → R k} {E : Set (R k)} (h : helper_positive E T) :
    ∀ᵐ x ∂volume, x ∈ T '' Q k → x ∈ interior (T '' Q k) := by
  have o := (definition_10_31_closure h.2.1 h.1.2.2 h.2.2).1
  have z : volume (T '' frontier (Q k)) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume _ (helper_simplex_frontier k)
    exact fun x hx => ((h.1.2.2 x (example_10_4_closed.frontier_subset hx)).differentiableAt
      (by simp)).differentiableWithinAt
  filter_upwards [show ∀ᵐ x ∂volume, x ∉ T '' frontier (Q k) by simpa [ae_iff] using! z] with x hx
  rintro ⟨u,b,rfl⟩
  have q : u ∈ interior (Q k) := by
    by_contra a
    exact hx (mem_image_of_mem T (show u ∈ frontier (Q k) from ⟨subset_closure b,a⟩))
  exact interior_maximal (image_mono interior_subset) o (mem_image_of_mem T q)
noncomputable abbrev NullImageEdge := @helper_image_edge

local notation "bd" => definition_10_31_union
local notation "Cint" => definition_10_30_integral

theorem helper_region_stokes {E : Set (R (k+1))} {t : List ((R (k+1)) → R (k+1))}
    {A : (Fin k → Fin (k+1)) → (R (k+1)) → ℝ} {g : (R (k+1)) → ℝ}
    (h : helper_decomposition E t) (o : IsOpen E)
    (a : ∀ I, ContDiffOn ℝ 1 (A I) E) (c : ContinuousOn g E)
    (e : ∀ x ∈ E, (∑ I, definition_10_18 A I x * J I id x) = g x) :
    Cint (bd t) A = ∫ x in helper_region t, g x := by
  induction t with
  | nil => simp [definition_10_31_union,definition_10_30_integral,helper_region]
  | cons T t ih =>
    have p := h.1 T (by simp)
    obtain ⟨d,r⟩ := List.pairwise_cons.mp h.2
    have b : helper_decomposition E t := ⟨fun U hu => h.1 U (List.mem_cons_of_mem _ hu),r⟩
    obtain ⟨m,s⟩ := helper_region_compact b.1
    have q : AEDisjoint volume (T '' Q (k+1)) (helper_region t) := by
      have f : ∀ᵐ x ∂volume, ∀ U ∈ t, x ∈ U '' Q (k+1) → x ∈ interior (U '' Q (k+1)) :=
        (ae_ball_iff t.finite_toSet.countable).mpr fun U hu => helper_image_edge (b.1 U hu)
      apply measure_mono_null _ (ae_iff.mp ((helper_image_edge p).and f))
      intro x hx g
      obtain ⟨U,z⟩ := mem_iUnion.mp hx.2
      obtain ⟨hu,y⟩ := mem_iUnion.mp z
      exact Set.disjoint_left.mp (d U hu) (g.1 hx.1) (g.2 U hu y)
    have u : IsCompact (T '' Q (k+1)) := example_10_4_compact.image_of_continuousOn
      fun x hx => (p.1.2.2 x hx).continuousAt.continuousWithinAt
    have z : helper_region (T :: t) = T '' Q (k+1) ∪ helper_region t := by
      ext; simp [helper_region,or_and_right,exists_or]
    rw [z,setIntegral_union₀ q m.measurableSet.nullMeasurableSet
      ((c.mono p.1.2.1.image_subset).integrableOn_compact u) ((c.mono s).integrableOn_compact m)]
    have y : Cint (bd (T :: t)) A = Cint (definition_10_30_boundary T) A + Cint (bd t) A := by
      have a' := definition_10_30_compat T (helper_vertices (k+1))
      rw [definition_10_26_identity,comp_id] at a'
      simp [definition_10_31_union,definition_10_30_integral,definition_10_31_image,
        definition_10_31,a']
    rw [y,ih b,← theorem_10_33_simplex p.1 a,helper_top_substitution p.2.1
      (fun x hx => (p.1.2.2 x hx).differentiableAt (by simp)) (fun x hx => (p.2.2 x hx).le)]
    congr 1
    exact setIntegral_congr_fun u.measurableSet fun x hx => e x (p.1.2.1.image_subset hx)
noncomputable abbrev PositiveRegionStokes := @helper_region_stokes

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
