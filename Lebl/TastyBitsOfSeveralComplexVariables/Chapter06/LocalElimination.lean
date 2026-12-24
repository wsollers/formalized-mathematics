import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.AnalyticRadical
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.FiniteProjection
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Decomposition

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Metric SheetSelection FiniteProjection
open scoped Topology

namespace LocalElimination
variable {m n : ℕ} {x : Space n} {Y Z : Set (Space n)}

lemma pull {f : Space m → Space n} {a : Space m} (h : EquationsAt (f a) Y)
    (d : Differentiable ℂ f) : EquationsAt a (f ⁻¹' Y) := by
  obtain ⟨V,F,o,i,D,e⟩ := h
  refine ⟨_,(fun g => g ∘ f) '' F,o.preimage d.continuous,i,?_,?_⟩
  · rintro _ ⟨g,t,rfl⟩
    exact (D g t).comp d.differentiableOn (fun _ k => k)
  · intro z j
    simpa only [mem_preimage,forall_mem_image,Function.comp_apply] using e (f z) j

lemma changeSet (h : EquationsAt x Y) (e : ∀ᶠ z in 𝓝 x, z ∈ Y ↔ z ∈ Z) :
    EquationsAt x Z := by
  obtain ⟨V,F,o,i,d,b⟩ := h
  obtain ⟨W,s,w,t⟩ := _root_.mem_nhds_iff.mp e
  exact ⟨V ∩ W,F,o.inter w,⟨i,t⟩,fun f g => (d f g).mono inter_subset_left,
    fun z hz => (s hz.2).symm.trans (b z hz.1)⟩

lemma empty : EquationsAt x ∅ := by
  simpa using (equation_germ (p := x) (f := fun _ => (1:ℂ))
    (.of_forall fun _ => differentiableAt_const _))

lemma union (a : EquationsAt x Y) (b : EquationsAt x Z) : EquationsAt x (Y ∪ Z) := by
  obtain ⟨U,F,o,i,d,e⟩ := a
  obtain ⟨V,G,w,j,c,l⟩ := b
  let H := (fun q : (Space n → ℂ) × (Space n → ℂ) => q.1 * q.2) '' (F ×ˢ G)
  refine ⟨U ∩ V,H,o.inter w,⟨i,j⟩,?_,?_⟩
  · rintro _ ⟨⟨f,g⟩,⟨u,v⟩,rfl⟩
    exact ((d _ u).mono inter_subset_left).mul ((c _ v).mono inter_subset_right)
  intro z t
  rw [mem_union,e z t.1,l z t.2]
  constructor
  · rintro h _ ⟨⟨f,g⟩,⟨u,v⟩,rfl⟩
    exact mul_eq_zero.mpr (h.imp (fun b => b _ u) (fun b => b _ v))
  intro h
  apply or_iff_not_imp_left.mpr
  intro neg
  push Not at neg
  obtain ⟨f,u,k⟩ := neg
  exact fun g v => (mul_eq_zero.mp (h _ ⟨(f,g),⟨u,v⟩,rfl⟩)).resolve_left k

def imageOver (X : Set (Space (n+1))) (K : Set ℂ) :=
  {z : Space n | ∃ t ∈ K, join (z,t) ∈ X}

variable {K : Set ℂ} {X : Set (Space (n+1))}

/-- Local projections at points in a compact fiber give finitely
many analytic germs on the base. -/
lemma glue (k : IsCompact K)
    (localImage : ∀ t ∈ K, ∃ Z, EquationsAt x Z ∧
      (∀ᶠ y in 𝓝 x, y ∈ Z → y ∈ imageOver X K) ∧
      ∀ᶠ a in 𝓝 (x,t), FiniteProjection.join a ∈ X → a.1 ∈ Z) :
    EquationsAt x (imageOver X K) := by
  let good (T : Set ℂ) := ∃ Z, EquationsAt x Z ∧
    ∀ᶠ y in 𝓝 x, (y ∈ imageOver X T → y ∈ Z) ∧ (y ∈ Z → y ∈ imageOver X K)
  suffices good K by
    obtain ⟨Z,a,e⟩ := this
    exact changeSet a (e.mono fun _ h => ⟨h.2,h.1⟩)
  refine k.induction_on (p := good) ⟨∅,empty,.of_forall fun _ => by simp [imageOver]⟩ ?_ ?_ ?_
  · rintro S T inc ⟨Z,a,e⟩
    exact ⟨Z,a,e.mono fun _ h => ⟨fun ⟨t,i,b⟩ => h.1 ⟨t,inc i,b⟩,h.2⟩⟩
  · rintro S T ⟨Y,a,e⟩ ⟨Z,b,f⟩
    refine ⟨_,union a b,?_⟩
    filter_upwards [e,f] with y u v
    refine ⟨?_,fun h => Or.elim h u.2 v.2⟩
    rintro ⟨t,i|j,l⟩
    · exact .inl (u.1 ⟨t,i,l⟩)
    · exact .inr (v.1 ⟨t,j,l⟩)
  · intro t i
    obtain ⟨Z,a,e,b⟩ := localImage t i
    rw [nhds_prod_eq] at b
    obtain ⟨S,s,T,u,j⟩ := mem_prod_iff.mp b
    refine ⟨T,mem_nhdsWithin_of_mem_nhds u,Z,a,?_⟩
    filter_upwards [s,e] with y v h
    exact ⟨fun ⟨w,r,l⟩ => j (show (y,w) ∈ S ×ˢ T from ⟨v,r⟩) l,h⟩


lemma add (a b : Space n × ℂ) :
    FiniteProjection.join (a + b) = FiniteProjection.join a + FiniteProjection.join b := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

/-- Translate each point of the fiber to the origin. The resultant
equations there describe exactly the local projection. -/
lemma project (k : IsCompact K)
    (analytic : ∀ t ∈ K, EquationsAt (join (x,t)) X)
    (inside : ∀ t ∈ K, join (x,t) ∈ X → K ∈ 𝓝 t)
    (fin : {t ∈ K | join (x,t) ∈ X}.Finite) : EquationsAt x (imageOver X K) := by
  apply glue k
  intro t ht
  by_cases mem : join (x,t) ∈ X
  case neg =>
    obtain ⟨V,F,o,m,d,e⟩ := analytic t ht
    rw [e _ m] at mem
    push Not at mem
    obtain ⟨f,h,nz⟩ := mem
    refine ⟨∅,empty,.of_forall fun _ g => g.elim,?_⟩
    refine ((join_diff.continuous.tendsto (x,t)).eventually (p := fun z => z ∉ X) ?_).mono fun _ h j => (h j).elim
    filter_upwards [o.eventually_mem m,((d f h).differentiableAt
      (o.mem_nhds m)).continuousAt.eventually_ne nz] with z hz b
    exact fun y => (b ((e z hz).mp y f h)).elim
  let shift := fun z => z + join (x,t)
  have a : EquationsAt 0 (shift ⁻¹' X) :=
    pull (by simpa [shift] using analytic t ht) (by unfold shift; fun_prop)
  have translate (y : Space n) (s : ℂ) : shift (join (y,s)) = join (y+x,s+t) :=
    (add (y,s) (x,t)).symm
  let S := {s ∈ K | join (x,s) ∈ X} \ {t}
  have out : Sᶜ ∈ 𝓝 t := (fin.sdiff (t := {t})).isClosed.isOpen_compl.mem_nhds (by simp)
  have L : Tendsto (fun s : ℂ => s+t) (𝓝 0) (𝓝 t) := by
    simpa using! (continuous_id.add (continuous_const (y := t))).tendsto (0:ℂ)
  have iso : ∀ᶠ s in 𝓝 (0:ℂ), join ((0:Space n),s) ∈ shift ⁻¹' X → s = 0 := by
    filter_upwards [L out,L (inside t ht mem)] with s b c
    rw [mem_preimage,translate,zero_add]
    exact fun m => by_contra fun ne => b ⟨⟨c,m⟩,show s+t ≠ t by simpa using ne⟩
  obtain ⟨A⟩ := prepare (show shift 0 ∈ X by simpa [shift] using mem) a iso
  let sub (z : Space n) := z-x
  have b : EquationsAt x (sub ⁻¹' A.lower) :=
    pull (by simpa [sub] using! A.baseAnalytic) (by unfold sub; fun_prop)
  refine ⟨_,b,?_,?_⟩
  · have l : Tendsto sub (𝓝 x) (𝓝 0) := by
      simpa [sub] using (show Continuous sub by unfold sub; fun_prop).tendsto x
    have near : ∀ᶠ a : Space n × ℂ in 𝓝 0, a.2 + t ∈ K :=
      (continuous_snd.tendsto (0:Space n × ℂ)) (L (inside t ht mem))
    filter_upwards [l.eventually (A.liftNear near)] with z lift
    intro i
    obtain ⟨s,v,_,j⟩ := lift i
    refine ⟨_,j,?_⟩
    rw [mem_preimage,translate,show sub z + x = z from sub_add_cancel _ _] at v
    exact v
  have l : Tendsto (fun a => a - (x,t)) (𝓝 (x,t)) (𝓝 0) := by
    simpa using! (continuous_id.sub (continuous_const (y := (x,t)))).tendsto (x,t)
  filter_upwards [l.eventually (join_lim.eventually A.projectNear)] with z h
  intro j
  have i : FiniteProjection.join (z - (x,t)) ∈ shift ⁻¹' X := by
    rw [mem_preimage,show shift _ = _ from (add (z - (x,t)) (x,t)).symm,sub_add_cancel]
    exact j
  have val := h i
  rw [show z - (x,t) = (z.1-x,z.2-t) from rfl,base_join] at val
  exact val

end LocalElimination

open AnalyticRadical Polynomial

namespace LocalElimination
variable {n : ℕ} {Y Z : Set (Space (n+1))}

def upstairs (n : ℕ) : BaseRing n →+* BaseRing (n+1) :=
  Chapter06.pull base (by simpa using base.continuous.tendsto (0:Space (n+1)))
    (Eventually.of_forall base.differentiable)

lemma downstairs (A : Cylinder Y) :
    VanishingIdeal 0 A.lower = (VanishingIdeal 0 Y).comap (upstairs n) := by
  ext u
  obtain ⟨f,d,rfl⟩ := represent u
  change (∀ᶠ x in 𝓝 0, x ∈ A.lower → f x = 0) ↔
    ∀ᶠ z in 𝓝 0, z ∈ Y → f (base z) = 0
  constructor
  · intro h
    have l : Tendsto (@base n) (𝓝 0) (𝓝 0) := by simpa using base.continuous.tendsto (0:Space (n+1))
    exact (A.projectNear.and (l.eventually h)).mono fun _ i y => i.2 (i.1 y)
  intro h
  filter_upwards [A.liftNear (join_lim.eventually h)] with x hx
  intro i
  obtain ⟨t,b,_,c⟩ := hx i
  simpa using c b

def splitMap (n : ℕ) : CylinderRing n →+* BaseRing (n+1) :=
  Chapter06.pull AdaptedCylinder.split split_lim
    (Eventually.of_forall AdaptedCylinder.split_diff)

lemma sameGerm (a : EquationsAt 0 Y) (m : 0 ∈ Y)
    (iso : ∀ᶠ t in 𝓝 (0:ℂ), join ((0:Space n),t) ∈ Y → t = 0)
    (prime : (VanishingIdeal 0 Y).IsPrime) (b : EquationsAt 0 Z)
    (cover : ∀ p : Space (n+1) → Prop, (∀ᶠ z in 𝓝 0, p z) →
      ∀ᶠ z in 𝓝 0, z ∈ Y → ∃ w ∈ Y ∩ Z, base w = base z ∧ p w) :
    Below 0 Y Z := by
  let P := (VanishingIdeal 0 Y).comap (splitMap n)
  let J := (VanishingIdeal 0 (Y ∩ Z)).comap (splitMap n)
  have le : P ≤ J := Ideal.comap_mono ((below_iff a).mp (.of_forall fun _ i => i.1))
  have back (u) (h : first n u ∈ J) : first n u ∈ P := by
    obtain ⟨f,d,rfl⟩ := represent u
    change ∀ᶠ z in 𝓝 0, z ∈ Y ∩ Z → f (base z) = 0 at h
    change ∀ᶠ z in 𝓝 0, z ∈ Y → f (base z) = 0
    filter_upwards [cover _ h] with z hz
    intro y
    obtain ⟨w,i,e,t⟩ := hz y
    rw [← e]
    exact t i
  obtain ⟨s,f,i,d,eq,_,ne⟩ := FiniteProjection.vertical m a iso
  let g := germ 0 (f i) (d i)
  have good : restriction n g ≠ 0 := fun e => ne (Germ.coe_eq.mp (congrArg Subtype.val e))
  have mem : g ∈ P := by
    change ∀ᶠ z in 𝓝 0, z ∈ Y → f i (AdaptedCylinder.split z) = 0
    filter_upwards [split_lim.eventually eq] with z hz
    exact fun y => hz.mp (by simpa [FiniteProjection.join] using y) i
  obtain ⟨k,c,dc,z,e⟩ := prepare_element g good
  have main : evaluate n (X^k + lowPoly c dc) ∈ P :=
    (Ideal.span_singleton_le_iff_mem P).mp (e.symm.le.trans ((Ideal.span_singleton_le_iff_mem P).mpr mem))
  obtain ⟨mon,_,_⟩ := Preparation.distinguished c dc z
  apply (below_iff b).mpr
  intro u h
  obtain ⟨v,dv,rfl⟩ := represent u
  let x := germ 0 (v ∘ (@FiniteProjection.join n))
    ((join_lim.eventually dv).mono fun _ l => l.comp _ (join_diff _))
  have hx : x ∈ J := by
    change ∀ᶠ z in 𝓝 0, z ∈ Y ∩ Z → v (FiniteProjection.join (AdaptedCylinder.split z)) = 0
    simpa [FiniteProjection.join] using (mem_van.mp h).mono (fun _ e (i : _ ∈ Y ∩ Z) => e i.2)
  obtain ⟨q,r,div⟩ := polynomial_reduction c dc z x
  have l : x ∈ P := compare (first n) (prime.comap _) le back (v := Chapter06.vertical n)
    mon main hx q r div
  change ∀ᶠ z in 𝓝 0, z ∈ Y → v (FiniteProjection.join (AdaptedCylinder.split z)) = 0 at l
  apply mem_van.mpr
  simpa [FiniteProjection.join] using l

end LocalElimination


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
