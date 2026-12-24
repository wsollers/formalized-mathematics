import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Exterior
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function MeasureTheory
open scoped ContDiff Manifold Topology
variable {n k : ℕ} {M : Set (R n)}

def p219_l39 (g : Fin n → R n → ℂ) (γ : ℝ → R n) (J : Set ℝ) :=
  ∑ i, ∫ t in J, g i (γ t) * (deriv (fun s => γ s i) t : ℂ)
abbrev CurveIntegral := @p219_l39

def p221_l36 (φ : R k → R n) (I : Fin k → Fin n) (t : R k) : ℝ :=
  Matrix.det (Matrix.of fun i j => fderiv ℝ φ t (Pi.single j 1) (I i))
abbrev Minor := @p221_l36

def density (φ : R k → R n) (g : Index n k → R n → ℂ) (S : Index n k) (t : R k) :=
  g S (φ t) * (Minor φ (ordered S) t : ℂ)

def p221_l20 (φ : R k → R n) (U : Set (R k)) (g : Index n k → R n → ℂ) : ℂ :=
  ∑ S, ∫ t in U, density φ g S t
abbrev ParametricIntegral := @p221_l20

def p221_l21 (a : Orientation M k) (c : Patch M k) (g : Index n k → R n → ℂ) (z : ℂ) :=
  c ∈ a.atlas ∧ (∀ S, SmoothFunction M k (g S)) ∧
  (∀ S, tsupport (fun p : M => g S p) ⊆ {p | p.val ∈ c.W}) ∧
  (∀ S, IntegrableOn (density c.φ g S) (source c)) ∧
  z = ParametricIntegral c.φ (source c) g
abbrev HasSinglePatchIntegral := @p221_l21

-- Weights need sum to one only where the field is supported. Local
-- finiteness is imposed on the subspace, not at exterior limit points.
structure p219_l59 (a : Orientation M k) (g : Index n k → R n → ℂ) (ι : Type) where
  chart : ι → Patch M k
  oriented : ∀ i, chart i ∈ a.atlas
  w : ι → R n → ℝ
  nonneg : ∀ i, ∀ p ∈ M, 0 ≤ w i p
  smooth : ∀ i, ∀ c : Patch M k, ContDiffOn ℝ ∞ (w i ∘ c.φ) (source c)
  subordinate : ∀ i, tsupport (fun p : M => w i p) ⊆ {p | p.val ∈ (chart i).W}
  finiteOn : ∀ K ⊆ M, IsCompact K → {i | (support (w i) ∩ K).Nonempty}.Finite
  total : ∀ S, ∀ p ∈ M, g S p ≠ 0 → ∑ᶠ i, w i p = 1
abbrev Division := @p219_l59

variable {ι : Type} {a : Orientation M k} {g : Index n k → R n → ℂ}

def localized (r : Division a g ι) (i : ι) (S : Index n k) (x : R n) :=
  (r.w i x : ℂ) * g S x

theorem p219_l60 (r : Division a g ι) (S) {p} (hp : p ∈ M) :
    ∃ F : Finset ι, (∀ i ∉ F, localized r i S p = 0) ∧
      ∑ i ∈ F, localized r i S p = g S p := by
  classical
  have fin := r.finiteOn {p} (singleton_subset_iff.mpr hp) isCompact_singleton
  let F := fin.toFinset
  have out : ∀ i ∉ F, r.w i p = 0 := by
    intro i h
    by_contra nz
    exact h (fin.mem_toFinset.mpr ⟨p,nz,rfl⟩)
  refine ⟨F,fun i h => by simp [localized,out i h],?_⟩
  by_cases e : g S p = 0
  · simp [localized,e]
  have sum := r.total S p hp e
  rw [finsum_eq_sum_of_support_subset _ (s := F) (fun i h => by
    by_contra hn; exact h (out i hn))] at sum
  simp only [localized,← Finset.sum_mul,← Complex.ofReal_sum,sum,Complex.ofReal_one,one_mul]
abbrev PartitionReconstructs := @p219_l60

def localValue (r : Division a g ι) (i : ι) :=
  ParametricIntegral (r.chart i).φ (source (r.chart i)) (localized r i)

def p221_l41 (r : Division a g ι) (z : ℂ) :=
  (∀ S, SmoothFunction M k (g S)) ∧
  (∀ i S, IntegrableOn (density (r.chart i).φ (localized r i) S) (source (r.chart i))) ∧
  HasSum (localValue r) z
abbrev HasAtlasIntegral := @p221_l41

abbrev p219_l67 {M : Set (R n)} {a : Orientation M 1} {g : Index n 1 → R n → ℂ}
    (r : Division a g ι) (z : ℂ) := HasAtlasIntegral r z
abbrev HasCurveAtlasIntegral := @p219_l67

def supported (M K : Set (R n)) (g : Index n k → R n → ℂ) :=
  K ⊆ M ∧ ∀ S, ∀ x ∈ M, g S x ≠ 0 → x ∈ K

theorem p221_l42 (a : Orientation M k) {K : Set (R n)} (hc : IsCompact K)
    (h : supported M K g) : Nonempty (Division a g a.atlas) := by
  let W (i : a.atlas) := i.val.W
  have cover : K ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨c,ha,hw⟩ := a.covers x (h.1 hx)
    exact mem_iUnion.mpr ⟨⟨c,ha⟩,hw⟩
  obtain ⟨ρ,hr⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,R n) hc.isClosed W (fun i => i.val.openW) cover
  refine ⟨{ chart := Subtype.val
            oriented := fun i => i.2
            w := fun i => ρ i
            nonneg := fun i p _ => ρ.nonneg i p
            smooth := ?_
            subordinate := ?_
            finiteOn := fun L _ hl => ρ.locallyFinite.finite_nonempty_inter_compact hl
            total := fun S p hp nz => ρ.sum_eq_one (h.2 S p hp nz) }⟩
  · intro i c x hx
    exact ((contMDiff_iff_contDiff.mp (ρ i).contMDiff).contDiffAt.comp x
      (c.smooth x hx)).contDiffWithinAt
  intro i
  exact (closure_minimal (t := (Subtype.val ⁻¹' tsupport (ρ i) : Set M)) (fun p hp => subset_tsupport (ρ i) hp)
    ((isClosed_tsupport (ρ i)).preimage (continuous_subtype_val (p := M)))).trans
    (fun p hp => hr i hp)
abbrev CompactSupportDivision := @p221_l42

-- The union of the ambient windows is open, even when the embedded
-- set is not closed. Use a partition on this whole open manifold.
-- No closure of the support in the ambient space is required.
theorem p221_l42_general (a : Orientation M k) (g : Index n k → R n → ℂ) :
    Nonempty (Division a g a.atlas) := by
  let Ω : TopologicalSpace.Opens (R n) :=
    ⟨⋃ i : a.atlas, i.val.W, isOpen_iUnion fun i => i.val.openW⟩
  letI : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  have sub : M ⊆ (Ω : Set (R n)) := by
    intro p hp
    obtain ⟨c,hc,w⟩ := a.covers p hp
    exact mem_iUnion.mpr ⟨⟨c,hc⟩,w⟩
  let W (i : a.atlas) : Set Ω := Subtype.val ⁻¹' i.val.W
  have cover : (univ : Set Ω) ⊆ ⋃ i, W i := by
    intro p _
    obtain ⟨i,hi⟩ := mem_iUnion.mp p.property
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨ρ,hr⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,R n) isClosed_univ W (fun i => i.val.openW.preimage continuous_subtype_val) cover
  let w (i : a.atlas) := Function.extend (Subtype.val : Ω → R n) (ρ i) 0
  have agree (i : a.atlas) (p : Ω) : w i p = ρ i p :=
    Subtype.val_injective.extend_apply _ _ _
  have smooth (i : a.atlas) (p : Ω) : ContDiffAt ℝ ∞ (w i) p := by
    apply contMDiffAt_iff_contDiffAt.mp
    apply (contMDiffAt_subtype_iff (U := Ω) (x := p) (f := w i)).mp
    rw [show (fun q : Ω => w i q) = ρ i from funext (agree i)]
    exact (ρ i).contMDiff p
  let incl : M → Ω := fun p => ⟨p.val,sub p.property⟩
  have cont : Continuous incl := continuous_subtype_val.subtype_mk _
  refine ⟨{ chart := Subtype.val
            oriented := fun i => i.2
            w := w
            nonneg := ?_
            smooth := ?_
            subordinate := ?_
            finiteOn := ?_
            total := ?_ }⟩
  · intro i p hp
    rw [agree i ⟨p,sub hp⟩]
    exact ρ.nonneg _ _
  · intro i c x hx
    exact ((smooth i ⟨c.φ x,sub (c.into hx).1⟩).comp x (c.smooth x hx)).contDiffWithinAt
  · intro i
    refine (closure_minimal (t := incl ⁻¹' tsupport (ρ i)) ?_
      ((isClosed_tsupport (ρ i)).preimage cont)).trans (fun p hp => hr i hp)
    intro p hp
    apply subset_tsupport
    change ρ i (incl p) ≠ 0
    rw [← agree]
    exact hp
  · intro L hL compact
    let lift : L → Ω := fun x => ⟨x.val,sub (hL x.property)⟩
    have continuous : Continuous lift := continuous_subtype_val.subtype_mk _
    letI : CompactSpace L := isCompact_iff_compactSpace.mp compact
    refine (ρ.locallyFinite.finite_nonempty_inter_compact
      (isCompact_range continuous)).subset ?_
    rintro i ⟨p,hp,mem⟩
    refine ⟨lift ⟨p,mem⟩,?_,mem_range_self _⟩
    change ρ i (lift ⟨p,mem⟩) ≠ 0
    rw [← agree]
    exact hp
  · intro S p hp _
    have same : (fun i => w i p) = fun i => ρ i ⟨p,sub hp⟩ :=
      funext fun i => agree i ⟨p,sub hp⟩
    rw [same]
    exact ρ.sum_eq_one (mem_univ _)

abbrev SubordinateDivision := @p221_l42_general

lemma source_measurable (c : Patch M k) : MeasurableSet (source c) := by
  apply c.openV.measurableSet.inter
  generalize c.model = m
  cases m with
  | full => exact MeasurableSet.univ
  | upper k => exact measurableSet_le measurable_const (measurable_pi_apply (Fin.last k))
  | terminal => exact measurableSet_le (measurable_pi_apply 0) measurable_const

lemma minor_cont (c : Patch M k) (I : Fin k → Fin n) :
    ContinuousOn (Minor c.φ I) (source c) := by
  have d : ContinuousOn (fderiv ℝ c.φ) (source c) := fun x hx =>
    ((c.smooth _ hx).continuousAt_fderiv (by simp)).continuousWithinAt
  rw [continuousOn_iff_continuous_restrict]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (continuous_apply (I i)).comp
    (d.restrict.clm_apply (continuous_const (y := (Pi.single j 1 : R k))))

lemma local_integrable (r : Division a g ι) (hg : ∀ S, SmoothFunction M k (g S))
    {K : Set (R n)} (hc : IsCompact K) (h : supported M K g) (i : ι) (S : Index n k) :
    IntegrableOn (density (r.chart i).φ (localized r i) S) (source (r.chart i)) := by
  let c := r.chart i
  let f := density c.φ (localized r i) S
  let H := tsupport (fun p : M => r.w i p)
  let s : K → M := fun x => ⟨x,h.1 x.2⟩
  have cs : Continuous s := continuous_subtype_val.subtype_mk _
  let T := Subtype.val '' (s ⁻¹' H)
  have ct : IsCompact T := by
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hc
    exact ((isClosed_tsupport _ |>.preimage cs).isCompact).image continuous_subtype_val
  have sub : T ⊆ M ∩ c.W := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨h.1 x.2,r.subordinate i hx⟩
  have ct' := ct.image_of_continuousOn (c.backCont.mono sub)
  have sub' : c.back '' T ⊆ source c := image_subset_iff.mpr fun _ ht => c.onto (sub ht)
  have cf : ContinuousOn f (source c) :=
    ((Complex.continuous_ofReal.comp_continuousOn (r.smooth i c).continuousOn).mul
      (hg S c).continuousOn).mul (Complex.continuous_ofReal.comp_continuousOn (minor_cont c _))
  have hf : IntegrableOn f (c.back '' T) volume := (cf.mono sub').integrableOn_compact ct'
  have eq : EqOn f ((c.back '' T).indicator f) (source c) := by
    intro t ht
    by_cases hm : t ∈ c.back '' T
    · exact (indicator_of_mem hm f).symm
    rw [indicator_of_notMem hm]
    by_cases z : g S (c.φ t) = 0
    · simp [f,density,localized,z]
    have a0 : r.w i (c.φ t) = 0 := by
      by_contra nz
      have q := h.2 S _ (c.into ht).1 z
      exact hm ⟨_,⟨⟨c.φ t,q⟩,subset_tsupport (fun p : M => r.w i p) nz,rfl⟩,c.left ht⟩
    simp [f,density,localized,a0]
  exact (integrableOn_congr_fun eq (source_measurable c)).mpr
    (((integrable_indicator_iff ct'.measurableSet).mpr hf).integrableOn)

theorem p219_l78 (r : Division a g ι) (hg : ∀ S, SmoothFunction M k (g S))
    {K : Set (R n)} (hc : IsCompact K) (h : supported M K g) :
    (support (localValue r)).Finite ∧ ∃ z, HasAtlasIntegral r z := by
  have fin : (support (localValue r)).Finite := by
    apply (r.finiteOn K h.1 hc).subset
    intro i hi
    by_contra he
    apply hi
    apply Finset.sum_eq_zero
    intro S _
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    let x := (r.chart i).φ t
    by_cases z : g S x = 0
    · dsimp [x] at z
      simp [density,localized,z]
    have e : r.w i x = 0 := by
      by_contra e; exact he ⟨x,e,h.2 S x ((r.chart i).into ht).1 z⟩
    dsimp [x] at e
    simp [density,localized,e]
  exact ⟨fin,_,hg,local_integrable r hg hc h,(summable_of_hasFiniteSupport fin).hasSum⟩
abbrev CompactSupportIntegralExists := @p219_l78

def p221_l65 {ι : Type} [Fintype ι] (a : ι → ℂ) (pieces : ι → Set (R n))
    (frame : ∀ i, Orientation (pieces i) k) (J : ι → Type)
    (r : ∀ i, Division (frame i) g (J i)) (z : ℂ) :=
  ∃ v : ι → ℂ, (∀ i, HasAtlasIntegral (r i) (v i)) ∧ z = ∑ i, a i * v i
abbrev IntegralOnFiniteChain := @p221_l65

theorem p221_l67 {U N : Set (R k)} (hn : volume N = 0)
    (φ : R k → R n) (g : Index n k → R n → ℂ) :
    ParametricIntegral φ (U \ N) g = ParametricIntegral φ U g := by
  have e : U \ N =ᵐ[volume] U := by
    filter_upwards [show ∀ᵐ t ∂volume, t ∉ N from ae_iff.mpr (by simpa using hn)] with t ht
    exact propext ⟨And.left, fun u => ⟨u,ht⟩⟩
  exact Finset.sum_congr rfl fun _ _ => setIntegral_congr_set e
abbrev IgnoreNullParameters := @p221_l67

theorem p221_l68 (k : ℕ) : volume (Wall k) = 0 :=
  Measure.pi_hyperplane (fun _ : Fin (k+1) => (volume : Measure ℝ)) (Fin.last k) 0
abbrev ModelBoundaryNull := p221_l68

theorem p221_l68_chart (c : Patch M (k+1)) (g : Index n (k+1) → R n → ℂ) :
    ParametricIntegral c.φ (source c \ (c.φ ⁻¹' Boundary M (k+1))) g =
      ParametricIntegral c.φ (source c) g := by
  let N := source c ∩ (c.φ ⁻¹' Boundary M (k+1))
  have sub : N ⊆ Wall k := by
    intro x hx
    have e := (boundary_in_chart c hx.1).mp hx.2
    exact ((edge_chart c hx.1 e).mp ⟨hx.1,e⟩).2
  have e : source c \ (c.φ ⁻¹' Boundary M (k+1)) = source c \ N := by
    ext x; simp [N]
  rw [e]
  exact p221_l67 (measure_mono_null sub (p221_l68 k)) _ _
abbrev IgnoreIntrinsicBoundary := @p221_l68_chart

section IntrinsicNullSets

open Filter

-- A full-rank parametrization admits a smooth local left inverse.
-- On smaller neighborhoods this inverse is Lipschitz, so even at
-- the wall it takes k-dimensional null sets to parameter-null sets.
lemma nullParameters (c : Patch M k) {N : Set (R n)} (hn : μH[k] N = 0) :
    volume (source c ∩ (c.φ ⁻¹' N)) = 0 := by
  let S := (M ∩ c.W) ∩ N
  have localNull (x : R n) :
      ∃ V : Set (R n), x ∈ S → V ∈ 𝓝[S] x ∧ volume (c.back '' V) = 0 := by
    by_cases hx : x ∈ S
    · obtain ⟨h,d,e⟩ := inverse_extension c (c.onto hx.1)
      rw [c.right hx.1] at d e
      obtain ⟨K,U,near,lip⟩ := (d.of_le (show 1 ≤ ∞ by simp)).exists_lipschitzOnWith
      let V := (S ∩ U) ∩ {y | h y = c.back y}
      have mem : V ∈ 𝓝[S] x :=
        inter_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds near))
          (e.filter_mono (nhdsWithin_mono x inter_subset_left))
      have nz : μH[k] V = 0 := measure_mono_null (fun _ hv => hv.1.1.2) hn
      have map := (lip.mono (show V ⊆ U from fun _ hv => hv.1.2)).hausdorffMeasure_image_le
        (show (0 : ℝ) ≤ k by simp)
      rw [nz,mul_zero,nonpos_iff_eq_zero] at map
      have vol : (μH[k] : Measure (R k)) = volume := by
        simpa using hausdorffMeasure_pi_real (ι := Fin k)
      rw [vol] at map
      refine ⟨V,fun _ => ⟨mem,?_⟩⟩
      rw [← Set.EqOn.image_eq (show EqOn h c.back V from fun _ hv => hv.2)]
      exact map
    · exact ⟨∅,fun inS => (hx inS).elim⟩
  choose V good using localNull
  obtain ⟨T,sub,count,cover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := S) (f := V) (fun x hx => (good x hx).1)
  refine measure_mono_null (t := ⋃ x ∈ T, c.back '' V x) ?_
    ((measure_biUnion_null_iff count).mpr fun x hx => (good x (sub hx)).2)
  intro t ht
  obtain ⟨x,hx⟩ := mem_iUnion.mp (cover (show c.φ t ∈ S from ⟨c.into ht.1,ht.2⟩))
  obtain ⟨inT,inV⟩ := mem_iUnion.mp hx
  exact mem_biUnion inT ⟨c.φ t,inV,c.left ht.1⟩

theorem p221_l69 {N : Set (R n)} (hn : μH[k] N = 0)
    (c : Patch M k) (g : Index n k → R n → ℂ) :
    ParametricIntegral c.φ (source c \ (c.φ ⁻¹' N)) g =
      ParametricIntegral c.φ (source c) g := by
  have cut : source c \ (c.φ ⁻¹' N) = source c \ (source c ∩ (c.φ ⁻¹' N)) := by
    ext x
    exact ⟨fun h => ⟨h.1,fun e => h.2 e.2⟩,fun h => ⟨h.1,fun e => h.2 ⟨h.1,e⟩⟩⟩
  rw [cut]
  exact p221_l67 (nullParameters c hn) _ _

abbrev IgnoreIntrinsicNullSets := @p221_l69

theorem atlasWithoutNullSet {N : Set (R n)} (hn : μH[k] N = 0)
    {r : Division a g ι} {z : ℂ} (integral : HasAtlasIntegral r z) :
    HasSum (fun i => ParametricIntegral (r.chart i).φ
      (source (r.chart i) \ ((r.chart i).φ ⁻¹' N)) (localized r i)) z := by
  simp_rw [p221_l69 hn]
  exact integral.2.2

end IntrinsicNullSets

def p222_l03 (U : Set (R n)) (o : IsOpen U) (hn : 0 < n) : Orientation U n where
  pos := hn
  atlas := {fullPatch U o}
  covers := fun _ _ => ⟨_,rfl,mem_univ _⟩
  compatible := by
    intro c hc d hd x hx
    obtain rfl := (show c = fullPatch U o from hc)
    obtain rfl := (show d = fullPatch U o from hd)
    have h : Overlap (fullPatch U o) (fullPatch U o) ∈ 𝓝 x := by
      simpa [Overlap,p218_l10,source,fullPatch,Model.region] using o.mem_nhds hx.1.1
    rw [fderivWithin_of_mem_nhds h]
    change 0 < LinearMap.det (fderiv ℝ id x).toLinearMap
    simp [fderiv_id]
abbrev StandardOrientation := @p222_l03

theorem example_C_4 (U : Set (R n)) (f : R n → ℂ) :
    ParametricIntegral id U (fun _ => f) = ∫ x in U, f x := by
  let s := powersetCard.ofFinEmbEquiv ((OrderIso.refl (Fin n)).toOrderEmbedding)
  have e (t : Index n n) : t = s := by
    have univ (a : Index n n) : a.val = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by simpa using (powersetCard.mem_iff.mp a.2).ge)
    exact Subtype.ext ((univ t).trans (univ s).symm)
  have ord : ordered s = (OrderIso.refl (Fin n)).toOrderEmbedding := Equiv.symm_apply_apply _ _
  unfold ParametricIntegral p221_l20
  rw [Finset.sum_eq_single s]
  · have m (x : R n) : Minor id (ordered s) x = 1 := by
      rw [Minor,p221_l36,ord,← Matrix.det_one (n := Fin n) (R := ℝ)]
      congr 1; ext i j
      simp [fderiv_id,Matrix.one_apply,Pi.single_apply,eq_comm]
    simp [density,m]
  · exact fun t _ ht => (ht (e t)).elim
  · simp
abbrev StandardVolumeIntegral := @example_C_4

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
