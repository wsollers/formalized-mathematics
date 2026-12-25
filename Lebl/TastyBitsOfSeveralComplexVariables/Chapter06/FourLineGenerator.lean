import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.VerticalFaces
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Hypervarieties

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 Complex
open scoped Topology

namespace VerticalFaces

variable {U : Set (Space 2)} {f : Space 2 → ℂ}

/-- Divide successively by the distinct linear factors. At an intersection
the quotient still vanishes on each remaining line by continuity along it. -/
lemma divideAll (openSet : IsOpen U) (L : Fin 4 → Space 2 →L[ℂ] ℂ)
    (nonzero : ∀ i, L i ≠ 0)
    (separate : ∀ i j, i ≠ j → ∃ v, L j v = 0 ∧ L i v ≠ 0)
    (s : Finset (Fin 4)) (df : DifferentiableOn ℂ f U)
    (van : ∀ i ∈ s, ∀ z ∈ U, L i z = 0 → f z = 0) :
    ∃ q : Space 2 → ℂ, DifferentiableOn ℂ q U ∧
      EqOn f (fun z => (∏ i ∈ s, L i z) * q z) U := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨f,df,fun _ _ => by simp⟩
  | @insert i s off ih =>
    have eqn : Chapter04.ReducedEquation U {z | L i z = 0} (L i) := by
      refine ⟨(L i).differentiable.differentiableOn,fun _ _ => Iff.rfl,?_⟩
      intro z _ _
      rw [(L i).hasFDerivAt.fderiv]
      exact nonzero i
    obtain ⟨g,dg,eq⟩ := Chapter04.divide_reduced openSet df (van i (Finset.mem_insert_self i s)) eqn
    have remaining (j) (mem : j ∈ s) (z) (inside : z ∈ U) (zero : L j z = 0) : g z = 0 := by
      have kills : ∀ y ∈ U, L j y = 0 → L i y ≠ 0 → g y = 0 := by
        intro y hy a b
        have e := eq hy
        rw [van j (Finset.mem_insert_of_mem mem) y hy a] at e
        exact (mul_eq_zero.mp e.symm).resolve_left b
      by_cases hit : L i z = 0
      case neg => exact kills z inside zero hit
      obtain ⟨v,ann,ne⟩ := separate i j (fun e => off (e.symm ▸ mem))
      -- Move inside the kernel of the remaining factor, off the one
      -- already divided out. This also treats the common origin.
      let line (t : ℂ) := z + t • v
      have lim : Tendsto line (𝓝[≠] (0:ℂ)) (𝓝 z) := by
        simpa [line] using (show Continuous line by unfold line;fun_prop).continuousWithinAt
          (x := 0) (s := {(0:ℂ)}ᶜ) |>.tendsto
      have cont := (dg.continuousOn.continuousAt (openSet.mem_nhds inside)).tendsto.comp lim
      apply tendsto_nhds_unique cont
      apply (tendsto_const_nhds (x := (0:ℂ))).congr'
      filter_upwards [lim.eventually (openSet.eventually_mem inside),self_mem_nhdsWithin]
        with t ht nz
      exact (kills _ ht (by simp [line,zero,ann]) (by
        have nt : t ≠ 0 := nz
        simp [line,hit,nt,ne])).symm
    obtain ⟨q,dq,product⟩ := ih dg remaining
    refine ⟨q,dq,fun z j => ?_⟩
    simp only [eq j,product j,Finset.prod_insert off,mul_assoc]

def pair : Space 2 ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun z := (z 0,z 1)
  invFun z := ![z.1,z.2]
  left_inv z := by funext i; fin_cases i <;> rfl
  right_inv z := by rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def equation (z : Space 2) := fourLines (pair z)

def lines : Fin 4 → (Space 2 →L[ℂ] ℂ) :=
  let x : Space 2 →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let y : Space 2 →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  ![x,y,y-x,y-I • x]

lemma evaluations (z : Space 2) : (fun i => lines i z) =
    ![z 0,z 1,z 1-z 0,z 1-I*z 0] := by
  funext i
  fin_cases i <;> rfl

lemma product (z : Space 2) : equation z = ∏ i, lines i z := by
  rw [Fin.prod_univ_four]
  change z 0 * z 1 * (z 1 - z 0) * (z 1 - I*z 0) =
    z 0 * z 1 * (z 1 - z 0) * (z 1 - I*z 0)
  rfl

/-- The axis directions and the directions of slopes one and i provide
the four witnesses for the successive division argument. -/
lemma differentLines (i j : Fin 4) (ne : i ≠ j) :
    ∃ v, lines j v = 0 ∧ lines i v ≠ 0 := by
  let v : Fin 4 → Space 2 := ![![0,1],![1,0],![1,1],![1,I]]
  refine ⟨v j,?_⟩
  have eval (l) (z : Space 2) := congrFun (evaluations z) l
  rw [eval,eval]
  fin_cases i <;> fin_cases j <;> simp [v] at ne ⊢ <;>
    first | contradiction | intro h; apply_fun Complex.im at h; simp at h

lemma nonzero (i : Fin 4) : lines i ≠ 0 := by
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨v,_,off⟩ := differentLines i j ne.symm
  exact fun zero => off (by rw [zero]; rfl)

lemma entire : Differentiable ℂ equation := by
  change Differentiable ℂ (fun z : Space 2 => z 0 * z 1 * (z 1-z 0) * (z 1-I*z 0))
  fun_prop

def arrangement := {z | equation z = 0}

lemma passesThroughZero : (0 : Space 2) ∈ arrangement := by
  change equation 0 = 0
  rw [equation,map_zero]
  simp [fourLines]

lemma hyper : Hypervariety univ arrangement := by
  obtain ⟨analytic,_,_,forms⟩ := theorem_6_5_9 (n := 1)
    ⟨isOpen_univ,isConnected_univ⟩ entire.differentiableOn
  rw [show {x ∈ univ | equation x = 0} = arrangement by simp [arrangement]] at analytic forms
  refine ⟨analytic,?_⟩
  rcases forms with empty | ⟨_,dim⟩ | full
  · exact False.elim (Set.notMem_empty _ (empty.subset passesThroughZero))
  · exact dim
  have outside : ![1,2] ∉ arrangement := by
    change (1:ℂ)*2*(2-1)*(2-I*1) ≠ 0
    have ne : (2:ℂ) ≠ I := by
      intro h
      apply_fun Complex.im at h
      simp at h
    norm_num [sub_ne_zero.mpr ne]
  exact False.elim (outside (full.symm.subset trivial))

/-- The displayed equation itself generates the full vanishing ideal. -/
lemma generator : VanishingIdeal 0 arrangement =
    Ideal.span {germ 0 equation (Eventually.of_forall entire)} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (singleton_subset_iff.mpr
    (mem_van.mpr (Eventually.of_forall fun _ => id))))
  intro a van
  obtain ⟨f,df,rfl⟩ := represent a
  obtain ⟨V,near,o,m⟩ := _root_.mem_nhds_iff.mp (df.and (mem_van.mp van))
  have hol : DifferentiableOn ℂ f V := fun z j => (near j).1.differentiableWithinAt
  have onLine (i) (_ : i ∈ Finset.univ) (z) (j : z ∈ V) (zero : lines i z = 0) : f z = 0 := by
    apply (near j).2
    change equation z = 0
    rw [product]
    exact Finset.prod_eq_zero (Finset.mem_univ i) zero
  obtain ⟨q,dq,e⟩ := divideAll o lines nonzero differentLines Finset.univ hol onLine
  have dq' : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ q z :=
    (o.eventually_mem m).mono fun z j => dq.differentiableAt (o.mem_nhds j)
  have factor : f =ᶠ[𝓝 0] fun z => equation z * q z := by
    filter_upwards [o.eventually_mem m] with z j
    rw [product]
    exact e j
  exact Ideal.mem_span_singleton.mpr ⟨germ 0 q dq',Subtype.ext factor.germ_eq⟩

end VerticalFaces
open VerticalFaces

/-- The obstruction on p. 191 satisfies the hypotheses of the proof of
Theorem 6.6.5, including the generator condition at the origin. -/
theorem p191_l10_generator :
    Hypervariety univ arrangement ∧ (0 : Space 2) ∈ arrangement ∧
      Differentiable ℂ equation ∧
      VanishingIdeal 0 arrangement = Ideal.span {germ 0 equation (Eventually.of_forall entire)} ∧
      ∀ (L : Space 2 ≃ₗ[ℂ] (ℂ × ℂ)) (r s : ℝ), 0 < r → 0 < s →
        ∃ z ∈ arrangement, onFace r s (L z) := by
  refine ⟨hyper,passesThroughZero,entire,generator,?_⟩
  intro L r s pr ps
  obtain ⟨x,zero,face⟩ := p191_l10_counterexample (pair.symm.trans L) pr ps
  exact ⟨pair.symm x,show equation (pair.symm x) = 0 by simpa [equation] using zero,face⟩

abbrev FourLineGeneratorMeetsEveryBidiscFace := p191_l10_generator

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
