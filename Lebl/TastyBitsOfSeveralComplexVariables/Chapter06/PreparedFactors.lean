import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.FiniteGeneration

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Filter Set Chapter01 Polynomial Function
open scoped Topology
variable {k n : ℕ}

namespace Preparation

/-- Realize a polynomial of degree below k by one jointly defined
vector of representatives for its k coefficient germs. -/
lemma realize {P : (BaseRing n)[X]} (bound : P.degree < (k : WithBot ℕ)) :
    ∃ (b : Space n → Space k) (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ b x),
      P = lowPoly b d ∧ ∀ i : Fin k, P.coeff i.val =
        germ 0 (fun x => b x i) (d.mono fun _ h => differentiableAt_pi.mp h i) := by
  choose f smooth eq using fun i : Fin k => represent (P.coeff i.val)
  let b : Space n → Space k := fun x i => f i x
  have d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ b x :=
    (eventually_all.mpr smooth).mono fun _ all => differentiableAt_pi.mpr all
  refine ⟨b,d,?_,eq⟩
  apply Polynomial.ext
  intro j
  by_cases h : j < k
  · rw [lowPoly,finsetSum_coeff,Finset.sum_eq_single (⟨j,h⟩ : Fin k)]
    · rw [coeff_monomial,if_pos rfl]
      exact eq ⟨j,h⟩
    · intro i _ ne
      rw [coeff_monomial,if_neg (fun same => ne (Fin.ext same))]
    · simp
  · rw [(degree_lt_iff_coeff_zero _ _).mp bound _ (le_of_not_gt h),lowPoly,finsetSum_coeff]
    symm
    exact Finset.sum_eq_zero fun i _ => by
      rw [coeff_monomial,if_neg (i.isLt.trans_le (le_of_not_gt h)).ne]

lemma shape {P : (BaseRing n)[X]} (dist : DistinguishedGerm k P) :
    ∃ (c : Space n → Space k) (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x),
      c 0 = 0 ∧ P = X^k + lowPoly c d := by
  letI := exercise_6_1_3_a (0 : Space n)
  have bound : (P-X^k).degree < (k : WithBot ℕ) := by
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro j hj
    rcases hj.eq_or_lt with rfl | lt
    · rw [coeff_sub,coeff_X_pow_self,← dist.2.1,coeff_natDegree,dist.1.leadingCoeff,sub_self]
    · rw [coeff_sub,coeff_X_pow,if_neg lt.ne',coeff_eq_zero_of_natDegree_lt
        (dist.2.1.trans_lt lt),sub_zero]
  obtain ⟨c,d,eq,coeffs⟩ := realize bound
  refine ⟨c,d,?_,by rw [← eq,add_sub_cancel]⟩
  ext i
  have vanish : (P - X^k).map (atPoint 0) = 0 := by
    rw [Polynomial.map_sub,Polynomial.map_pow,map_X,dist.2.2,sub_self]
  have eq0 := congrArg (fun Q : ℂ[X] => Q.coeff i.val) vanish
  rw [coeff_map,coeff_zero,coeffs] at eq0
  exact eq0

lemma distinguished (c : Space n → Space k) (d : ∀ᶠ x in 𝓝 0, DifferentiableAt ℂ c x)
    (zero : c 0 = 0) : DistinguishedGerm k (X^k + lowPoly c d) := by
  letI := exercise_6_1_3_a (0 : Space n)
  have lowBound : (lowPoly c d).degree < (k : WithBot ℕ) := by
    refine (degree_lt_iff_coeff_zero _ _).mpr fun j hj => ?_
    rw [lowPoly,finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ => by rw [coeff_monomial,if_neg (i.isLt.trans_le hj).ne]
  have deg : (X^k + lowPoly c d).natDegree = k := by
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact lowBound),natDegree_X_pow]
  refine ⟨?_,deg,?_⟩
  · rw [Monic,leadingCoeff,deg,coeff_add,coeff_X_pow_self,
      (degree_lt_iff_coeff_zero _ _).mp lowBound k le_rfl,add_zero]
  · rw [Polynomial.map_add,Polynomial.map_pow,map_X,lowPoly,Polynomial.map_sum]
    have vanish (i : Fin k) : atPoint (0 : Space n) (germ 0 (fun x => c x i)
        (d.mono fun _ h => differentiableAt_pi.mp h i)) = 0 := congrFun zero i
    simp only [map_monomial,vanish,map_zero,Finset.sum_const_zero,add_zero]

/-- Analytic division and polynomial division give the same remainder.
Consequently a distinguished polynomial divides a polynomial as a
germ only if it already divides it over the smaller local ring. -/
lemma reflect {P : (BaseRing n)[X]} (dist : DistinguishedGerm k P)
    (Q : (BaseRing n)[X]) (dvd : evaluate n P ∣ evaluate n Q) : P ∣ Q := by
  letI := exercise_6_1_3_a (0 : Space n)
  have bound := degree_modByMonic_lt Q dist.1
  rw [degree_eq_natDegree dist.1.ne_zero,dist.2.1] at bound
  obtain ⟨b,db,rem,_⟩ := realize bound
  have divides : evaluate n P ∣ evaluate n (lowPoly b db) := by
    rw [← rem,eq_sub_of_add_eq (modByMonic_add_div Q P),map_sub,map_mul]
    exact dvd_sub dvd (dvd_mul_right _ _)
  obtain ⟨q,eq⟩ := divides
  obtain ⟨u,du,rfl⟩ := represent q
  obtain ⟨c,dc,cz,shapeP⟩ := shape dist
  rw [shapeP,mul_comm] at eq
  have raw := congrArg Subtype.val eq
  change (evaluate n _).val = (germ 0 u du).val * (evaluate n _).val at raw
  rw [evaluate_low,evaluate_monic] at raw
  let f : Space n × ℂ → ℂ := fun y => (low (b y.1)).eval y.2
  have prod : f =ᶠ[𝓝 0] fun y => u y * (universal (c y.1)).eval y.2 := Germ.coe_eq.mp raw
  have df : ∀ᶠ y in 𝓝 0, DifferentiableAt ℂ f y := by
    obtain ⟨g,dg,eg⟩ := represent (evaluate n (lowPoly b db))
    have id := congrArg Subtype.val eg
    rw [evaluate_low] at id
    have same : f =ᶠ[𝓝 0] g := Germ.coe_eq.mp id
    filter_upwards [dg,eventually_eventually_nhds.mpr same] with y h hy using
      h.congr_of_eventuallyEq hy
  obtain ⟨_,_,_,unique⟩ := exercise_6_2_11 df cz dc
  have left : DividesWithRemainder f c 0 b := by
    refine ⟨db,Eventually.of_forall fun y => ⟨differentiableAt_const _,?_⟩⟩
    simp [f]
  have right : DividesWithRemainder f c u 0 := by
    refine ⟨Eventually.of_forall fun _ => differentiableAt_const _,?_⟩
    filter_upwards [du,prod] with y dy hy
    exact ⟨dy,by simp [hy,low_zero]⟩
  have z : b =ᶠ[𝓝 0] 0 := (unique _ _ left).2.trans (unique _ _ right).2.symm
  rw [← modByMonic_eq_zero_iff_dvd dist.1,rem,lowPoly]
  refine Finset.sum_eq_zero fun i _ => ?_
  have vanish : germ 0 (fun x => b x i) (db.mono fun _ h => differentiableAt_pi.mp h i) = 0 :=
    Subtype.ext (show (fun x => b x i) =ᶠ[𝓝 0] 0 from z.mono fun x hx => congrFun hx i).germ_eq
  rw [vanish,map_zero]

lemma verticalNonzero {P : (BaseRing n)[X]} (dist : DistinguishedGerm k P) :
    restriction n (evaluate n P) ≠ 0 := by
  obtain ⟨c,d,z,rfl⟩ := shape dist
  obtain ⟨f,h,eq⟩ := represent (evaluate n (X^k + lowPoly c d))
  have iden := congrArg Subtype.val eq
  rw [evaluate_monic] at iden
  have rep : (fun y : Space n × ℂ => (universal (c y.1)).eval y.2) =ᶠ[𝓝 0] f :=
    Germ.coe_eq.mp iden
  have along : Tendsto (fun w : ℂ => ((0:Space n),w)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  rw [eq]
  intro bad
  have vanish : (fun w => f (0,w)) =ᶠ[𝓝 (0:ℂ)] 0 :=
    Germ.coe_eq.mp (congrArg Subtype.val bad)
  have impossible : (id : ℂ → ℂ)^k =ᶠ[𝓝 0] 0 := by
    filter_upwards [along.eventually rep,vanish] with w hw vw
    simpa [universal,z,low_zero] using hw.trans vw
  have order := analyticOrderAt_eq_top.mpr impossible
  rw [analyticOrderAt_pow analyticAt_id,analyticOrderAt_id] at order
  simp at order

def flatten (n : ℕ) : CylinderRing n ≃+* BaseRing (n+1) :=
  let L : (Space n × ℂ) ≃L[ℂ] Space (n+1) :=
    (LinearEquiv.ofFinrankEq _ _ (by simp [Space,Module.finrank_prod])).toContinuousLinearEquiv
  exercise_6_4_3 L.symm L (by simpa using L.symm.continuous.tendsto 0)
    (by simpa using L.continuous.tendsto 0)
    (Eventually.of_forall L.symm.differentiable) (Eventually.of_forall L.differentiable)
    (Eventually.of_forall L.symm_apply_apply) (Eventually.of_forall L.apply_symm_apply)

lemma domain (n : ℕ) : IsDomain (CylinderRing n) := by
  letI := exercise_6_1_3_a (0 : Space (n+1))
  exact (flatten n).injective.isDomain (flatten n)

lemma notUnit {P : (BaseRing n)[X]} (dist : DistinguishedGerm k P) (nonunit : ¬ IsUnit P) :
    ¬ IsUnit (evaluate n P) := by
  intro unit
  exact nonunit (isUnit_of_dvd_one (reflect dist 1 (by rw [map_one]; exact unit.dvd)))

lemma product {P Q : (BaseRing n)[X]} {j : ℕ} (a : DistinguishedGerm k P)
    (b : DistinguishedGerm j Q) : DistinguishedGerm (k+j) (P*Q) :=
  ⟨a.1.mul b.1,by rw [a.1.natDegree_mul b.1,a.2.1,b.2.1],
    by rw [Polynomial.map_mul,a.2.2,b.2.2,pow_add]⟩

lemma prepare (g : CylinderRing n) (reg : restriction n g ≠ 0) :
    ∃ (k : ℕ) (P : (BaseRing n)[X]), DistinguishedGerm k P ∧ Associated g (evaluate n P) := by
  letI := domain n
  obtain ⟨k,c,d,z,eq⟩ := prepare_element g reg
  exact ⟨k,_,distinguished c d z,Ideal.span_singleton_eq_span_singleton.mp eq⟩

end Preparation
open Preparation

/-- Both factors are regular on the vertical axis. Prepare each,
then compare the product with the original polynomial by uniqueness
of the Weierstrass remainder. -/
theorem exercise_6_4_7 {P : (BaseRing n)[X]} (dist : DistinguishedGerm k P)
    (irr : Irreducible P) : Irreducible (evaluate n P) := by
  refine ⟨notUnit dist irr.not_isUnit,?_⟩
  intro a b eq
  have reg := verticalNonzero dist
  rw [eq,map_mul] at reg
  obtain ⟨i,Q,q,qa⟩ := prepare a (left_ne_zero_of_mul reg)
  obtain ⟨j,R,r,rb⟩ := prepare b (right_ne_zero_of_mul reg)
  have divides : evaluate n (Q*R) ∣ evaluate n P := by
    rw [map_mul,eq]
    exact mul_dvd_mul qa.symm.dvd rb.symm.dvd
  obtain ⟨S,factor⟩ := reflect (product q r) P divides
  rw [mul_assoc] at factor
  rcases irr.isUnit_or_isUnit factor with unit | unit
  · exact Or.inl (qa.symm.isUnit (unit.map (evaluate n)))
  · exact Or.inr (rb.symm.isUnit ((isUnit_of_dvd_unit (dvd_mul_right _ _) unit).map (evaluate n)))

abbrev IrreducibleDistinguishedGerm := @exercise_6_4_7

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
