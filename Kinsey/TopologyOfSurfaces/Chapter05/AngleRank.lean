import Kinsey.TopologyOfSurfaces.Chapter05.AngleBonds
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Noetherian.Basic

/-! The group of circle-valued maps modulo angles, and how it grows when points are removed. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Angles
open Set Topology Filter Module
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Circle-valued maps on `S` modulo those with an angle. -/
abbrev Winding (S : Set X) := Additive (cont S ⧸ (ang S).subgroupOf (cont S))

def wind (S : Set X) : Additive (cont S) →+ Winding S :=
  (QuotientGroup.mk' ((ang S).subgroupOf (cont S))).toAdditive

lemma wind_onto (S : Set X) : Function.Surjective (wind S) :=
  QuotientGroup.mk'_surjective ((ang S).subgroupOf (cont S))

lemma wind_zero {S : Set X} (f : cont S) : wind S (.ofMul f) = 0 ↔ f.val ∈ ang S := by
  change QuotientGroup.mk' ((ang S).subgroupOf (cont S)) f = 1 ↔ _
  rw [QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
  exact Subgroup.mem_subgroupOf

/-- A homomorphism out of the quotient. -/
def descend {S : Set X} {A : Type*} [AddCommGroup A] (d : Additive (cont S) →+ A)
    (h : ∀ f : cont S, f.val ∈ ang S → d (.ofMul f) = 0) : Winding S →+ A :=
  MonoidHom.toAdditiveLeft (QuotientGroup.lift _ (AddMonoidHom.toMultiplicativeRight d) fun f hf => by
    exact congrArg Multiplicative.ofAdd (h f (Subgroup.mem_subgroupOf.mp hf)))

@[simp] lemma descend_wind {S : Set X} {A : Type*} [AddCommGroup A] (d : Additive (cont S) →+ A)
    (h : ∀ f : cont S, f.val ∈ ang S → d (.ofMul f) = 0) (f : Additive (cont S)) :
    descend d h (wind S f) = d f := rfl

/-- Restriction to a smaller set. -/
def restrict {S T : Set X} (h : S ⊆ T) : Winding T →+ Winding S :=
  descend ((wind S).comp (Subgroup.inclusion (cont_mono h)).toAdditive)
    fun _ hf => (wind_zero _).mpr (ang_mono h hf)

lemma restrict_wind {S T : Set X} (h : S ⊆ T) (f : cont T) :
    restrict h (wind T (.ofMul f)) = wind S (.ofMul ⟨f.val,cont_mono h f.2⟩) := rfl

/-- The number of turns around `p`, measured by `g`. -/
def Once.degree {p : X} {g : X → Circle} (h : Once p g) : Additive (Angles.mild p) →+ ℤ where
  toFun f := -(h.all f.toMul.val f.toMul.2).choose
  map_zero' := by
    refine neg_eq_zero.mpr (h.unique (h.all _ (one_mem _)).choose_spec ?_)
    simpa using one_mem (near p)
  map_add' a b := by
    have u := (h.all a.toMul.val a.toMul.2).choose_spec
    have v := (h.all b.toMul.val b.toMul.2).choose_spec
    have w := mul_mem u v
    rw [mul_mul_mul_comm,← zpow_add] at w
    have := h.unique (h.all (a+b).toMul.val (a+b).toMul.2).choose_spec w
    change -_ = -_ + -_
    rw [this]; ring

lemma Once.degree_spec {p : X} {g : X → Circle} (h : Once p g) (f : Angles.mild p) {n : ℤ} :
    h.degree (.ofMul f) = n ↔ f.val*g^(-n) ∈ near p := by
  have u := (h.all f.val f.2).choose_spec
  constructor
  · intro e
    have : (h.all f.val f.2).choose = -n := by
      have : -(h.all f.val f.2).choose = n := e
      omega
    rwa [this] at u
  · intro e
    have := h.unique u e
    change -(h.all f.val f.2).choose = n
    omega

lemma Flat.winding_injective [T1Space X] {S : Set X} {p : X} (hp : Flat p) (hS : S ∈ 𝓝 p) :
    Function.Injective (restrict (sdiff_subset : S \ {p} ⊆ S)) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨f,rfl⟩ := wind_onto S a
  have := (wind_zero (S := S \ {p}) ⟨f.toMul.val,cont_mono sdiff_subset f.toMul.2⟩).mp ha
  obtain ⟨θ,hθ,e⟩ := this
  obtain ⟨η,cη,eη,-⟩ := angle_extends hp hS f.toMul.2 hθ e
  exact (wind_zero f.toMul).mpr ⟨η,cη,eη⟩

theorem rank_puncture [T4Space X] {S : Set X} {p : X} (hp : Flat p) (hS : S ∈ 𝓝 p)
    {g : X → Circle} (hg : g ∈ cont (S \ {p})) (h : Once p g) :
    (Module.Finite ℤ (Winding (S \ {p})) ↔ Module.Finite ℤ (Winding S)) ∧
    (Module.Finite ℤ (Winding S) → finrank ℤ (Winding (S \ {p})) = finrank ℤ (Winding S)+1) := by
  have sub : cont (S \ {p}) ≤ mild p := fun f hf => ⟨S,hS,hf⟩
  let d := (descend (h.degree.comp (Subgroup.inclusion sub).toAdditive) fun f hf => by
    change h.degree (.ofMul ⟨f.val,sub f.2⟩) = 0
    rw [h.degree_spec]
    rw [neg_zero,zpow_zero,mul_one]
    exact ⟨S,hS,hf⟩).toIntLinearMap
  let i := (restrict (sdiff_subset : S \ {p} ⊆ S)).toIntLinearMap
  have hi : Function.Injective i := hp.winding_injective hS
  have hd : Function.Surjective d := by
    intro n
    refine ⟨wind _ (.ofMul ⟨g^n,zpow_mem hg n⟩),?_⟩
    change h.degree (.ofMul ⟨g^n,sub (zpow_mem hg n)⟩) = n
    rw [h.degree_spec]
    simpa using one_mem (near p)
  have ker : LinearMap.ker d = LinearMap.range i := by
    ext a
    obtain ⟨f,rfl⟩ := wind_onto _ a
    have e : d (wind _ f) = 0 ↔ f.toMul.val ∈ near p := by
      change h.degree (.ofMul ⟨f.toMul.val,sub f.toMul.2⟩) = 0 ↔ _
      rw [h.degree_spec]; simp
    rw [LinearMap.mem_ker,e]
    constructor
    · intro hf
      obtain ⟨k,hk,-,hq⟩ := fill hS hS f.toMul.2 hf
      refine ⟨wind S (.ofMul ⟨k,hk⟩),?_⟩
      change wind _ (.ofMul ⟨k,cont_mono sdiff_subset hk⟩) = wind _ f
      rw [← sub_eq_zero,← neg_eq_zero,neg_sub,← map_sub]
      refine (wind_zero (f.toMul/⟨k,cont_mono sdiff_subset hk⟩)).mpr ?_
      change f.toMul.val/k ∈ _
      rwa [div_eq_mul_inv]
    · rintro ⟨b,hb⟩
      obtain ⟨k,rfl⟩ := wind_onto _ b
      have z : wind (S \ {p}) (f-.ofMul ⟨k.toMul.val,cont_mono sdiff_subset k.toMul.2⟩) = 0 := by
        rw [map_sub,sub_eq_zero]; exact hb.symm
      have z' := (wind_zero (f.toMul/⟨k.toMul.val,cont_mono sdiff_subset k.toMul.2⟩)).mp z
      have a : f.toMul.val/k.toMul.val ∈ near p := ⟨S,hS,z'⟩
      have := mul_mem a (near_of_cont hS k.toMul.2)
      rwa [div_mul_cancel] at this
  have fin : Module.Finite ℤ (Winding S) → Module.Finite ℤ (Winding (S \ {p})) := by
    intro _
    haveI : Module.Finite ℤ (LinearMap.ker d) := ker ▸ inferInstance
    have q : Module.Finite ℤ (Winding (S \ {p}) ⧸ LinearMap.ker d) :=
      Module.Finite.equiv (d.quotKerEquivOfSurjective hd).symm
    exact @Module.Finite.of_submodule_quotient _ _ _ _ _ (LinearMap.ker d) this q
  refine ⟨⟨fun _ => Module.Finite.of_injective i hi,fin⟩,fun hf => ?_⟩
  haveI := fin hf
  have := Submodule.finrank_quotient_add_finrank (LinearMap.ker d)
  rw [(d.quotKerEquivOfSurjective hd).finrank_eq,ker,LinearMap.finrank_range_of_inj hi,
    finrank_self] at this
  omega

/-- Each point after the first raises the rank by one. -/
theorem rank_points [T4Space X] {p : X} (Q : Finset X) (hQ : ∀ q ∈ Q, Flat q ∧ Bond p q)
    (hp : p ∉ Q) :
    (Module.Finite ℤ (Winding ((insert p (Q : Set X))ᶜ)) ↔ Module.Finite ℤ (Winding ({p}ᶜ : Set X))) ∧
    (Module.Finite ℤ (Winding ({p}ᶜ : Set X)) →
      finrank ℤ (Winding ((insert p (Q : Set X))ᶜ)) = finrank ℤ (Winding ({p}ᶜ : Set X))+Q.card) := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    have e : ((insert p ((∅ : Finset X) : Set X))ᶜ : Set X) = {p}ᶜ := by simp
    rw [e]; simp
  | insert q Q hq ih =>
    rw [Finset.mem_insert,not_or] at hp
    obtain ⟨i1,i2⟩ := ih (fun r hr => hQ r (Finset.mem_insert_of_mem hr)) hp.2
    obtain ⟨fq,hb⟩ := hQ q (Finset.mem_insert_self _ _)
    rcases hb with e | ⟨g,cg,-,gq⟩
    · exact (hp.1 e).elim
    have e : ((insert p ((insert q Q : Finset X) : Set X))ᶜ : Set X) = (insert p (Q : Set X))ᶜ \ {q} := by
      ext x; simp; tauto
    have o : ((insert p (Q : Set X))ᶜ : Set X) ∈ 𝓝 q :=
      ((Q.finite_toSet.insert p).isClosed.isOpen_compl).mem_nhds (by simp [Ne.symm hp.1,hq])
    obtain ⟨j1,j2⟩ := rank_puncture fq o (cont_mono (by
      rintro x ⟨a,b⟩
      simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at *
      exact ⟨a.1,b⟩) cg) gq
    rw [e]
    refine ⟨j1.trans i1,fun hf => ?_⟩
    rw [j2 (i1.mpr hf),i2 hf,Finset.card_insert_of_notMem hq]; omega

/-- The rank does not depend on which point is removed. -/
theorem rank_anywhere [T4Space X] {p q : X} (hp : Flat p) (hq : Flat q) (h : Bond p q) :
    (Module.Finite ℤ (Winding ({p}ᶜ : Set X)) ↔ Module.Finite ℤ (Winding ({q}ᶜ : Set X))) ∧
    (Module.Finite ℤ (Winding ({p}ᶜ : Set X)) →
      finrank ℤ (Winding ({p}ᶜ : Set X)) = finrank ℤ (Winding ({q}ᶜ : Set X))) := by
  by_cases e : p = q
  · subst e; simp
  obtain ⟨a,b⟩ := rank_points {q} (p := p) (by simp [hq,h]) (by simpa using e)
  obtain ⟨c,d⟩ := rank_points {p} (p := q) (by simp [hp,h.symm]) (by simpa using Ne.symm e)
  have s : ((insert q (({p} : Finset X) : Set X))ᶜ : Set X) = (insert p (({q} : Finset X) : Set X))ᶜ := by
    ext x; simp; tauto
  rw [s] at c d
  rw [Finset.card_singleton] at b d
  refine ⟨a.symm.trans c,fun hf => ?_⟩
  have := b hf
  have := d (c.mp (a.mpr hf))
  omega

/-- A map onto `S` along which continuity can be tested carries the group over. -/
theorem rank_along {S : Set X} {T : Set Y} (e : X ≃ₜ Y) (h : e '' S = T) :
    Nonempty (Winding S ≃ₗ[ℤ] Winding T) := by
  have mS : MapsTo e S T := fun x hx => h ▸ mem_image_of_mem e hx
  have mT : MapsTo e.symm T S := by rw [← h]; rintro _ ⟨x,hx,rfl⟩; simpa using hx
  let a : Winding T →+ Winding S := descend ((wind S).comp (MonoidHom.toAdditive
    ⟨⟨fun f => ⟨f.val ∘ e,ContinuousOn.comp f.2 e.continuous.continuousOn mS⟩,rfl⟩,fun _ _ => rfl⟩))
    fun f ⟨θ,c,hθ⟩ => (wind_zero _).mpr ⟨θ ∘ e,c.comp e.continuous.continuousOn mS,fun x hx => hθ _ (mS hx)⟩
  let b : Winding S →+ Winding T := descend ((wind T).comp (MonoidHom.toAdditive
    ⟨⟨fun f => ⟨f.val ∘ e.symm,ContinuousOn.comp f.2 e.symm.continuous.continuousOn mT⟩,rfl⟩,fun _ _ => rfl⟩))
    fun f ⟨θ,c,hθ⟩ => (wind_zero _).mpr ⟨θ ∘ e.symm,c.comp e.symm.continuous.continuousOn mT,fun x hx => hθ _ (mT hx)⟩
  refine ⟨(AddEquiv.toIntLinearEquiv ⟨⟨b,a,fun x => ?_,fun y => ?_⟩,map_add b⟩)⟩
  · obtain ⟨f,rfl⟩ := wind_onto _ x
    change wind S (.ofMul ⟨(f.toMul.val ∘ e.symm) ∘ e,_⟩) = _
    congr 1
    exact Subtype.ext (funext fun x => congrArg f.toMul.val (e.symm_apply_apply x))
  · obtain ⟨f,rfl⟩ := wind_onto _ y
    change wind T (.ofMul ⟨(f.toMul.val ∘ e) ∘ e.symm,_⟩) = _
    congr 1
    exact Subtype.ext (funext fun x => congrArg f.toMul.val (e.apply_symm_apply x))

end
end Kinsey.TopologyOfSurfaces.Chapter05.Angles
