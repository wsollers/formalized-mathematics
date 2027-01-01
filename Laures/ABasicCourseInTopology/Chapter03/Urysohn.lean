import Laures.ABasicCourseInTopology.Chapter03.Separation
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.TietzeExtension

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Topology Metric
variable {X : Type*} [TopologicalSpace X] {A B : Set X}

def definition_3_2_3 (A B : Set X) (f : X → ℝ) : Prop :=
  Continuous f ∧ (∀ x, f x ∈ Icc 0 1) ∧ (∀ x ∈ A, f x = 0) ∧ (∀ x ∈ B, f x = 1)
abbrev UrysohnFunction := @definition_3_2_3

def Separators (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B → ∃ f, UrysohnFunction A B f

def RealExtensions (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, IsClosed A → ∀ f : A → ℝ, Continuous f →
    ∃ F : X → ℝ, Continuous F ∧ ∀ a : A, F a = f a

-- `hg : Continuous g` added because of Errata Laures-004.
theorem p057_l12_corrected {U V : Set X} (ho : IsOpen U) (hv : IsOpen V) (hc : U ∪ V = univ)
    {f g : X → ℝ} (hf : UrysohnFunction Uᶜ Vᶜ f) (hg : Continuous g) :
    let a := fun x => f x * g x
    let b := fun x => (1 - f x) * g x
    Continuous a ∧ Continuous b ∧ Function.support a ⊆ U ∧ Function.support b ⊆ V ∧
      ∀ x, g x = a x + b x := by
  intro a b
  refine ⟨hf.1.mul hg,(continuous_const.sub hf.1).mul hg,?_,?_,fun x => by unfold a b; ring⟩
  · intro x hx
    by_contra h
    exact hx (by simp [a,hf.2.2.1 x h])
  · intro x hx
    by_contra h
    exact hx (by simp [b,hf.2.2.2 x h])
abbrev TwoOpenPieces := @p057_l12_corrected

theorem p057_l17_counterexample :
    ∃ U V : Set (CofiniteTopology ℕ), IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧
      ¬ ∃ a b : CofiniteTopology ℕ → ℝ, Continuous a ∧ Continuous b ∧
        Function.support a ⊆ U ∧ Function.support b ⊆ V ∧ ∀ x, a x + b x = 1 := by
  let x := CofiniteTopology.of (0 : ℕ)
  let y := CofiniteTopology.of (1 : ℕ)
  have h : x ≠ y := fun e => Nat.zero_ne_one (CofiniteTopology.of.injective e)
  refine ⟨{x}ᶜ,{y}ᶜ,isOpen_compl_singleton,isOpen_compl_singleton,eq_univ_of_forall (fun z => ?_),?_⟩
  · exact (eq_or_ne z x).elim (fun e => Or.inr (e.trans_ne h)) (fun e => Or.inl e)
  · rintro ⟨a,b,_,hb,ha,hb',he⟩
    have ax : a x = 0 := Classical.byContradiction fun h => ha h rfl
    have by' : b y = 0 := Classical.byContradiction fun h => hb' h rfl
    have bx : b x = b y := (PreirreducibleSpace.isPreirreducible_univ.image b hb.continuousOn).subsingleton
      ⟨x,trivial,rfl⟩ ⟨y,trivial,rfl⟩
    simpa [ax,bx,by'] using he x
abbrev OpenCoverObstruction := p057_l17_counterexample

-- `[NormalSpace X]` and `hg : Continuous g` added because of Errata Laures-004.
theorem p057_l17_corrected [NormalSpace X] {ι : Type*} [Fintype ι] (U : ι → Set X)
    (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) (g : X → ℝ) (hg : Continuous g) :
    ∃ a : ι → X → ℝ, (∀ i, Continuous (a i) ∧ Function.support (a i) ⊆ U i) ∧
      ∀ x, ∑ i, a i x = g x := by
  obtain ⟨w,hw⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ
    U ho (locallyFinite_of_finite U) hc.ge
  refine ⟨fun i x => w i x * g x,fun i => ⟨(w i).continuous.mul hg,?_⟩,fun x => ?_⟩
  · intro x hx
    apply hw i
    apply subset_closure
    exact fun h => hx (by simp [show w i x = 0 from h])
  · have h := w.sum_eq_one (mem_univ x)
    rw [finsum_eq_sum_of_fintype] at h
    rw [← Finset.sum_mul,h,one_mul]
abbrev FiniteOpenPieces := @p057_l17_corrected

section Metric
variable {M : Type*} [MetricSpace M] {S T : Set M}

theorem p057_l21 (h : IsClosed S) (hne : S.Nonempty) (x : M) :
    IsGLB ((dist x ·) '' S) (infDist x S) ∧ (x ∉ S ↔ 0 < infDist x S) :=
  ⟨isGLB_infDist hne,h.notMem_iff_infDist_pos hne⟩
abbrev DistanceToClosedSet := @p057_l21

theorem example_3_2_4_ratio_counterexample :
    infDist (0 : ℝ) ∅ + infDist (0 : ℝ) {0} = 0 ∧
    ¬ UrysohnFunction ∅ {0} (fun x : ℝ => infDist x ∅ / (infDist x ∅ + infDist x {0})) := by
  refine ⟨by simp [infDist_zero_of_mem (mem_singleton (0 : ℝ))],fun h => ?_⟩
  simpa using h.2.2.2 0 rfl
abbrev EmptyDistanceObstruction := example_3_2_4_ratio_counterexample

-- `sn : S.Nonempty` and `tn : T.Nonempty` added because of Errata Laures-005.
theorem example_3_2_4_ratio_corrected (hs : IsClosed S) (ht : IsClosed T) (hd : Disjoint S T)
    (sn : S.Nonempty) (tn : T.Nonempty) :
    (∀ x, 0 < infDist x S + infDist x T) ∧
      UrysohnFunction S T (fun x => infDist x S / (infDist x S + infDist x T)) := by
  have hp (x : M) : 0 < infDist x S + infDist x T := by
    by_cases hx : x ∈ S
    · exact add_pos_of_nonneg_of_pos infDist_nonneg
        ((ht.notMem_iff_infDist_pos tn).mp (Set.disjoint_left.mp hd hx))
    · exact add_pos_of_pos_of_nonneg ((hs.notMem_iff_infDist_pos sn).mp hx) infDist_nonneg
  refine ⟨hp,(continuous_infDist_pt S).div ((continuous_infDist_pt S).add
    (continuous_infDist_pt T)) (fun x => (hp x).ne'),fun x =>
      ⟨div_nonneg infDist_nonneg (hp x).le,(div_le_one (hp x)).mpr
        (le_add_of_nonneg_right infDist_nonneg)⟩,fun x hx => ?_,fun x hx => ?_⟩
  · simp [infDist_zero_of_mem hx]
  · have hh := hp x
    change infDist x S / (infDist x S + infDist x T) = 1
    rw [infDist_zero_of_mem hx,add_zero] at hh ⊢
    exact div_self hh.ne'
abbrev MetricDistanceRatio := @example_3_2_4_ratio_corrected

theorem example_3_2_4 (M : Type*) [MetricSpace M] : Separators M := by
  intro S T hs ht hd
  rcases S.eq_empty_or_nonempty with rfl|sn
  · exact ⟨fun _ => 1,continuous_const,fun _ => ⟨zero_le_one,le_rfl⟩,by simp,by simp⟩
  rcases T.eq_empty_or_nonempty with rfl|tn
  · exact ⟨fun _ => 0,continuous_const,fun _ => ⟨le_rfl,zero_le_one⟩,by simp,by simp⟩
  exact ⟨_,(example_3_2_4_ratio_corrected hs ht hd sn tn).2⟩
abbrev MetricSeparators := @example_3_2_4
end Metric

private theorem halves {f : X → ℝ} (hf : Continuous f)
    (ha : ∀ x ∈ A, f x = 0) (hb : ∀ x ∈ B, f x = 1) :
    IsOpen (f ⁻¹' Iio (1/2)) ∧ IsOpen (f ⁻¹' Ioi (1/2)) ∧
    A ⊆ f ⁻¹' Iio (1/2) ∧ B ⊆ f ⁻¹' Ioi (1/2) ∧
    Disjoint (f ⁻¹' Iio (1/2)) (f ⁻¹' Ioi (1/2)) :=
  ⟨isOpen_Iio.preimage hf,isOpen_Ioi.preimage hf,
    fun x hx => by norm_num [ha x hx],fun x hx => by norm_num [hb x hx],
    Set.disjoint_left.mpr fun _ l r => lt_asymm (show f _ < 1/2 from l) r⟩

theorem p057_l26 {f : X → ℝ} (h : UrysohnFunction A B f) :
    IsOpen (f ⁻¹' Iio (1/2)) ∧ IsOpen (f ⁻¹' Ioi (1/2)) ∧
    A ⊆ f ⁻¹' Iio (1/2) ∧ B ⊆ f ⁻¹' Ioi (1/2) ∧
    Disjoint (f ⁻¹' Iio (1/2)) (f ⁻¹' Ioi (1/2)) :=
  halves h.1 h.2.2.1 h.2.2.2
abbrev HalfLevelSeparation := @p057_l26

theorem p057_l31 (M : Type*) [MetricSpace M] : NormalSpace M := inferInstance
abbrev MetricFourthSeparation := @p057_l31

theorem theorem_3_2_5 :
    (NormalSpace X ↔ Separators X) ∧ (NormalSpace X ↔ RealExtensions X) := by
  constructor
  · constructor
    · intro hn A B ha hb d
      obtain ⟨f,h₀,h₁,hr⟩ := exists_continuous_zero_one_of_isClosed ha hb d
      exact ⟨f,f.continuous,hr,fun _ h => h₀ h,fun _ h => h₁ h⟩
    · intro h
      refine ⟨fun A B ha hb d => ?_⟩
      obtain ⟨f,hf⟩ := h A B ha hb d
      exact ⟨_,_,p057_l26 hf⟩
  · constructor
    · intro hn A ha f hf
      obtain ⟨F,hF⟩ := ContinuousMap.exists_restrict_eq ha (⟨f,hf⟩ : C(A,ℝ))
      exact ⟨F,F.continuous,fun a => DFunLike.congr_fun hF a⟩
    · classical
      intro h
      refine ⟨fun A B ha hb d => ?_⟩
      let g : X → ℝ := fun x => if x ∈ A then 0 else 1
      have h₀ (x) (hx : x ∈ A) : g x = 0 := if_pos hx
      have h₁ (x) (hx : x ∈ B) : g x = 1 := if_neg (Set.disjoint_right.mp d hx)
      have hg : ContinuousOn g (A ∪ B) :=
        (continuousOn_union_iff_of_isClosed ha hb).mpr
          ⟨continuousOn_const.congr (fun x hx => h₀ x hx),
           continuousOn_const.congr (fun x hx => h₁ x hx)⟩
      obtain ⟨F,hF,e⟩ := h _ (ha.union hb) _ hg.restrict
      exact ⟨_,_,halves hF (fun x hx => (e ⟨x,Or.inl hx⟩).trans (h₀ x hx))
        (fun x hx => (e ⟨x,Or.inr hx⟩).trans (h₁ x hx))⟩
abbrev TietzeUrysohn := @theorem_3_2_5

end Laures.ABasicCourseInTopology.Chapter03
