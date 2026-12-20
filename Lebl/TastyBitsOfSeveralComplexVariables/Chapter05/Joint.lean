import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.Reproducing
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Polarization

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 Chapter03 Complex Set Filter Metric
open scoped InnerProductSpace ComplexConjugate Topology
variable {n : ℕ} {U : Set (Space n)}

theorem p163_l88 {ι : Type*} (o : IsOpen U) (b : HilbertBasis ι ℂ (A U))
    {w : Space n} (hw : w ∈ U) :
    HasSum (fun i => conj (rep (b i) w) • b i) (point o w) := by
  have e (i) : b.repr (point o w) i = conj (rep (b i) w) := by
    rw [HilbertBasis.repr_apply_apply,← reproduces o hw,inner_conj_symm]
  simpa only [e] using b.hasSum_repr (point o w)
abbrev SectionExpansionInNorm := @p163_l88

theorem p164_l15 {ι : Type*} (o : IsOpen U) (b : HilbertBasis ι ℂ (A U))
    {K : Set (Space n)} (k : IsCompact K) (s : K ⊆ U) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ w ∈ K,
      (∑' i, ‖rep (b i) z * conj (rep (b i) w)‖) ≤ C := by
  obtain ⟨M,h⟩ := k.exists_bound_of_continuousOn ((point_continuous o).mono s)
  refine ⟨M*M,fun z hz w hw => ?_⟩
  have a := (p164_l17 b (point o) z w).2
  simp only [reproduces o (s hz),reproduces o (s hw)] at a
  exact a.trans (mul_le_mul (h z hz) (h w hw) (norm_nonneg _) ((norm_nonneg _).trans (h z hz)))
abbrev AbsoluteCompactBound := @p164_l15

-- Pull the compact-uniform basis expansion back along each holomorphic
-- chart. The second input of the chart lies in the reflected domain.
private lemma chart_term {ι : Type*} (b : HilbertBasis ι ℂ (A U)) {m : ℕ} {D : Set (Space m)} (o : IsOpen U) (v : IsOpen D)
    {Z W : Space m → Space n} (z : DifferentiableOn ℂ Z D) (w : DifferentiableOn ℂ W D)
    (a : MapsTo Z D U) (c : MapsTo W D (p162_l13 U))
    (i : ι) : DifferentiableOn ℂ (fun x => rep (b i) (Z x) * conj (rep (b i) (bar (W x)))) D := by
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  have y := reflect_diff (conjugation n) (by intro q; ext k; simp [conjugation])
    (x := W x) ((rep_diff (b i)).differentiableAt (o.mem_nhds (c hx)))
  exact (((rep_diff (b i)).comp z a).differentiableAt (v.mem_nhds hx)).mul
    (y.comp x (w.differentiableAt (v.mem_nhds hx)))

private lemma along_basis {ι : Type*} (b : HilbertBasis ι ℂ (A U)) {m : ℕ} {D : Set (Space m)} (o : IsOpen U) (v : IsOpen D)
    {Z W : Space m → Space n} (z : DifferentiableOn ℂ Z D) (w : DifferentiableOn ℂ W D)
    (a : MapsTo Z D U) (c : MapsTo W D (p162_l13 U)) :
    DifferentiableOn ℂ (fun x => p162_l09 o (Z x) (bar (W x))) D := by
  let R (x : Space m) := (Z x,bar (W x))
  have cr : ContinuousOn R D :=
    z.continuousOn.prodMk ((conjugation n).continuous.comp_continuousOn w.continuousOn)
  let P (t : Finset ι) (x : Space m) :=
    ∑ i ∈ t, rep (b i) (Z x) * conj (rep (b i) (bar (W x)))
  have d (t : Finset ι) : DifferentiableOn ℂ (P t) D := by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.fun_sum
    exact fun i _ => (chart_term b o v z w a c i).differentiableAt (v.mem_nhds hx)
  apply joint v
  refine holo_limit (F := P) (p := atTop) v ?_ fun t => of_joint v (d t)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact v]
  intro K s k
  have sub : R '' K ⊆ U ×ˢ U := image_subset_iff.mpr fun _ hx => ⟨a (s hx),c (s hx)⟩
  have t := (proposition_5_2_5 o b (k.image_of_continuousOn (cr.mono s)) sub).2
  exact (t.comp R).mono (subset_preimage_image R K)

private lemma along_chart {m : ℕ} {D : Set (Space m)} (o : IsOpen U) (v : IsOpen D)
    {Z W : Space m → Space n} (z : DifferentiableOn ℂ Z D) (w : DifferentiableOn ℂ W D)
    (a : MapsTo Z D U) (c : MapsTo W D (p162_l13 U)) :
    DifferentiableOn ℂ (fun x => p162_l09 o (Z x) (bar (W x))) D := by
  letI := lemma_5_2_1_complete o
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ (A U)
  exact along_basis b o v z w a c

theorem p162_l40 (o : IsOpen U) :
    DifferentiableOn ℂ (fun p : Space n × Space n => p162_l09 o p.1 (bar p.2))
      (U ×ˢ p162_l13 U) := by
  let X := Space n × Space n
  let L : X ≃L[ℂ] Space (Module.finrank ℂ X) :=
    (Module.finBasis ℂ X).equivFun.toContinuousLinearEquiv
  let D := L.symm ⁻¹' (U ×ˢ p162_l13 U)
  have v : IsOpen D := (o.prod (o.preimage (conjugation n).continuous)).preimage L.symm.continuous
  have d := along_chart o v
    (Z := fun x => (L.symm x).1) (W := fun x => (L.symm x).2)
    L.symm.differentiable.differentiableOn.fst L.symm.differentiable.differentiableOn.snd
    (fun _ hx => hx.1) (fun _ hx => hx.2)
  have a : MapsTo L (U ×ˢ p162_l13 U) D := fun x hx => by simpa [D]
  simpa [Function.comp_def] using d.comp L.differentiable.differentiableOn a
abbrev ReflectedJointHolomorphy := @p162_l40

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
