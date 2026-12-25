import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.ChartChange

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function MeasureTheory
open scoped ContDiff

namespace AtlasChange

variable {n k : ℕ} {M K : Set (R n)} {a : Orientation M k}
  {g : Index n k → R n → ℂ} {ι κ : Type}
  (r : Division a g ι) (s : Division a g κ)

/-- The same division works after multiplying the form by any one
weight of a second division. -/
def restrictDivision (j : κ) : Division a (localized s j) ι where
  chart := r.chart
  oriented := r.oriented
  w := r.w
  nonneg := r.nonneg
  smooth := r.smooth
  subordinate := r.subordinate
  finiteOn := r.finiteOn
  total := by
    intro S p hp nz
    apply r.total S p hp
    exact fun zero => nz (by simp [localized,zero])

def piece (i : ι) (j : κ) (S : Index n k) (p : R n) :=
  (r.w i p : ℂ) * localized s j S p

lemma pieceIntegrable (smooth : ∀ S, SmoothFunction M k (g S))
    (compact : IsCompact K) (cover : supported M K g) (i : ι) (j : κ) (S : Index n k) :
    IntegrableOn (density (r.chart i).φ (piece r s i j) S) (source (r.chart i)) := by
  have regular : ∀ T, SmoothFunction M k (localized s j T) := by
    intro T c
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (s.smooth j c)).mul (smooth T c)
  have smaller : supported M K (localized s j) := by
    refine ⟨cover.1,fun T p hp nz => cover.2 T p hp ?_⟩
    exact fun zero => nz (by simp [localized,zero])
  exact local_integrable (restrictDivision r s j) regular compact smaller i S

/-- Interchanging the two weights does not alter the coefficient.
Change of variables is justified on their common support. -/
lemma pieceIntegral (i : ι) (j : κ) :
    ParametricIntegral (r.chart i).φ (source (r.chart i)) (piece r s i j) =
    ParametricIntegral (s.chart j).φ (source (s.chart j)) (piece s r j i) := by
  have eq : piece s r j i = piece r s i j := by
    funext S p
    exact mul_left_comm _ _ _
  rw [eq]
  refine Finset.sum_congr rfl fun S _ => ?_
  apply commonSupport (r.chart i) (s.chart j)
    (a.compatible _ (r.oriented i) _ (s.oriented j)) S
  · intro p hp nz
    have nonzero : r.w i p ≠ 0 := fun zero => nz (by simp [piece,zero])
    exact r.subordinate i (show (⟨p,hp⟩ : M) ∈ tsupport (fun q : M => r.w i q) from
      subset_tsupport _ nonzero)
  · intro p hp nz
    have nonzero : s.w j p ≠ 0 := fun zero => nz (by simp [piece,localized,zero])
    exact s.subordinate j (show (⟨p,hp⟩ : M) ∈ tsupport (fun q : M => s.w j q) from
      subset_tsupport _ nonzero)

/-- Local finiteness makes the contributing indices finite on the
whole compact support, even when the manifold is noncompact. -/
def active (compact : IsCompact K) (cover : supported M K g) : Finset ι :=
  (r.finiteOn K cover.1 compact).toFinset

lemma totalActive (compact : IsCompact K) (cover : supported M K g)
    (S : Index n k) {p} (hp : p ∈ M) (nz : g S p ≠ 0) :
    ∑ i ∈ active r compact cover, r.w i p = 1 := by
  have total := r.total S p hp nz
  rw [finsum_eq_sum_of_support_subset _ (s := active r compact cover) (fun i hi =>
    (r.finiteOn K cover.1 compact).mem_toFinset.mpr ⟨p,hi,cover.2 S p hp nz⟩)] at total
  exact total

lemma splitLocal (smooth : ∀ S, SmoothFunction M k (g S))
    (compact : IsCompact K) (cover : supported M K g) (i : ι) :
    localValue r i = ∑ j ∈ active s compact cover,
      ParametricIntegral (r.chart i).φ (source (r.chart i)) (piece r s i j) := by
  unfold localValue ParametricIntegral p221_l20
  rw [Finset.sum_comm (s := active s compact cover)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← integral_finsetSum _ (fun j _ => pieceIntegrable r s smooth compact cover i j S)]
  apply setIntegral_congr_fun (source_measurable (r.chart i))
  intro x hx
  let p := (r.chart i).φ x
  have hp : p ∈ M := ((r.chart i).into hx).1
  by_cases zero : g S p = 0
  · unfold p at zero
    simp [density,piece,localized,zero]
  have total := totalActive s compact cover S hp zero
  unfold p at total
  simp only [density,piece,localized,← Finset.sum_mul,← Finset.mul_sum,← Complex.ofReal_sum,
    total,Complex.ofReal_one,one_mul]

lemma atlasSum (compact : IsCompact K) (cover : supported M K g)
    {z : ℂ} (value : HasAtlasIntegral r z) :
    z = ∑ i ∈ active r compact cover, localValue r i := by
  apply value.2.2.unique
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro S _
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  let p := (r.chart i).φ x
  have hp : p ∈ M := ((r.chart i).into hx).1
  by_cases zero : g S p = 0
  · unfold p at zero
    simp [density,localized,zero]
  have vanishes : r.w i p = 0 := by
    by_contra nz
    exact hi ((r.finiteOn K cover.1 compact).mem_toFinset.mpr ⟨p,nz,cover.2 S p hp zero⟩)
  unfold p at vanishes
  simp [density,localized,vanishes]

end AtlasChange

open AtlasChange in
/-- For compactly supported forms, the oriented atlas integral is
independent of the subordinate division. Multiply the two families
of weights and sum the common refinement in the two orders. -/
theorem compactAtlasValuesEqual {n k : ℕ} {M K : Set (R n)} {a : Orientation M k}
    {g : Index n k → R n → ℂ} {ι κ : Type} {r : Division a g ι} {s : Division a g κ}
    (compact : IsCompact K) (cover : supported M K g) {z w : ℂ}
    (first : HasAtlasIntegral r z) (second : HasAtlasIntegral s w) :
    z = w := by
  rw [atlasSum r compact cover first,atlasSum s compact cover second]
  simp_rw [splitLocal r s first.1 compact cover,splitLocal s r second.1 compact cover]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact pieceIntegral r s i j

/-- Page 218 for a compactly supported form. There is a unique
complex value which every subordinate division integrates to. -/
theorem p218_l37_compact {n k : ℕ} {M K : Set (R n)} (a : Orientation M k)
    {g : Index n k → R n → ℂ} (smooth : ∀ S, SmoothFunction M k (g S))
    (compact : IsCompact K) (cover : supported M K g) :
    ∃! z : ℂ, ∀ (ι : Type) (r : Division a g ι), HasAtlasIntegral r z := by
  obtain ⟨r⟩ := p221_l42 a compact cover
  obtain ⟨z,first⟩ := (p219_l78 r smooth compact cover).2
  refine ⟨z,?_,fun w other => (other _ r).2.2.unique first.2.2⟩
  intro ι s
  obtain ⟨w,second⟩ := (p219_l78 s smooth compact cover).2
  rw [compactAtlasValuesEqual compact cover first second]
  exact second

abbrev CompactAtlasIndependence := @p218_l37_compact

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
