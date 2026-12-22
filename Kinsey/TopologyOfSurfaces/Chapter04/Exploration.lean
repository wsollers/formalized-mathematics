import Kinsey.TopologyOfSurfaces.Chapter04.Bands

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Topology Function
noncomputable section

namespace Exploration

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def Valid (f : X → ℂ) := Continuous f ∧ ∀ x, f x ≠ 0
def HasRoot (f : X → ℂ) := ∃ g : X → ℂ, Continuous g ∧ ∀ x, g x ^ 2 = f x
def Obstruction (X : Type*) [TopologicalSpace X] :=
  ∃ f : X → ℂ, Valid f ∧ ¬ HasRoot f
def Independent (X : Type*) [TopologicalSpace X] :=
  ∃ f g : X → ℂ, Valid f ∧ Valid g ∧ ¬ HasRoot f ∧ ¬ HasRoot g ∧ ¬ HasRoot (f * g)

lemma constantSign [PreconnectedSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hn : ∀ x, g x ≠ 0)
    (he : ∀ x, f x ^ 2 = g x ^ 2) : (∀ x, f x = g x) ∨ (∀ x, f x = -g x) := by
  let q (x : X) := f x / g x
  have hc : Continuous q := hf.div hg hn
  have s : range q ⊆ ({1,-1} : Set ℂ) := by
    rintro _ ⟨x,rfl⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he x) with h | h
    · exact Or.inl (by simp [q,h,hn])
    · right
      change q x = -1
      rw [show q x = f x / g x from rfl,h,neg_div,div_self (hn x)]
  have fin : (range q).Finite := (finite_singleton (-1 : ℂ)).insert 1 |>.subset s
  have same := (isPreconnected_range hc).isDiscrete_iff_subsingleton.mp fin.isDiscrete
  by_cases h : ∀ x, f x = g x
  · exact Or.inl h
  push Not at h
  obtain ⟨a,ha⟩ := h
  have h₀ := (sq_eq_sq_iff_eq_or_eq_neg.mp (he a)).resolve_left ha
  right
  intro x
  have hx : q x = q a := same (mem_range_self x) (mem_range_self a)
  simp only [q,h₀,neg_div,div_self (hn a)] at hx
  simpa using (div_eq_iff (hn x)).mp hx

lemma noCircleRoot : ¬ HasRoot (fun z : Circle => (z : ℂ)) := by
  rintro ⟨g,hg,h⟩
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have same : g (doubleAngle 1) = g (doubleAngle (-1)) :=
    congrArg g ((double_fiber _ _).mpr (Or.inr (neg_neg _).symm))
  have e := constantSign (hg.comp double_cont) hc Circle.coe_ne_zero
    (fun z => (h (doubleAngle z)).trans (Circle.coe_pow _ _))
  rcases e with he | he <;>
    have eq := (he 1).symm.trans (same.trans (he (-1))) <;> norm_num at eq

lemma restrict {f : X → ℂ} (i : Circle → X) (hi : Continuous i)
    (he : ∀ z, f (i z) = (z : ℂ)) : ¬ HasRoot f := by
  rintro ⟨g,hg,h⟩
  exact noCircleRoot ⟨g ∘ i,hg.comp hi,fun z => (h (i z)).trans (he z)⟩

lemma descend {q : X → Y} (hq : IsQuotientMap q) {f : Y → ℂ} {g : X → ℂ}
    (hc : Continuous g) (he : ∀ x, g x ^ 2 = f (q x))
    (h : ∀ x y, q x = q y → g x = g y) : HasRoot f := by
  let G := g ∘ surjInv hq.surjective
  have e : G ∘ q = g := funext fun x => h _ _ (rightInverse_surjInv hq.surjective _)
  refine ⟨G,hq.continuous_iff.mpr (e.symm ▸ hc),?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hq.surjective y
  rw [show G (q x) = g x from congrFun e x,he]

lemma halveLog {f : X → ℂ} (L : C(X, ℂ)) (h : ∀ x, Complex.exp (L x) = f x) :
    HasRoot f := by
  refine ⟨fun x => Complex.exp (L x / 2),by fun_prop,fun x => ?_⟩
  rw [pow_two,← Complex.exp_add,add_halves,h]

lemma oddSeam {f : MobiusBand → ℂ} (hf : Valid f) (hn : ¬ HasRoot f) :
    ∃ g : Square → ℂ, Continuous g ∧ (∀ x, g x ^ 2 = f (mobiusMap x)) ∧
      ∀ t, g (0,t) = -g (1,unitInterval.symm t) := by
  letI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,le_rfl,zero_le_one⟩
  have intervalConvex : Convex ℝ unitInterval := convex_Icc 0 1
  letI : LocallyPathConnectedSpace ↥(unitInterval ×ˢ unitInterval) :=
    (intervalConvex.prod intervalConvex).locallyPathConnectedSpace
  letI : LocallyPathConnectedSpace Square :=
    (Homeomorph.Set.prod unitInterval unitInterval).isQuotientMap.locallyPathConnectedSpace
  obtain ⟨L,hL⟩ := Chapter01.lift_log (0,0) (f ∘ mobiusMap)
    (hf.1.comp mobius_cont) (fun x => hf.2 _)
  obtain ⟨g,hg,h⟩ := halveLog L hL
  have pair (t : unitInterval) : mobiusMap (0,t) = mobiusMap (1,unitInterval.symm t) :=
    (twist_fiber _ _).mpr (.inr ⟨.inl ⟨rfl,rfl⟩,by simp⟩)
  have nz (x : Square) : g x ≠ 0 := by
    intro e
    exact hf.2 (mobiusMap x) ((h x).symm.trans (by simp [e]))
  have same (t : unitInterval) : g (0,t) ^ 2 = g (1,unitInterval.symm t) ^ 2 := by
    rw [h,h,comp_apply,comp_apply,pair]
  refine ⟨g,hg,h,?_⟩
  refine (constantSign (hg.comp (continuous_const.prodMk continuous_id))
    (hg.comp (continuous_const.prodMk unitInterval.continuous_symm))
    (fun _ => nz _) same).resolve_left ?_
  intro even
  apply hn
  refine descend (IsQuotientMap.of_surjective_continuous mobius_surj mobius_cont) hg h ?_
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  rcases (twist_fiber _ _).mp e with e | ⟨side,ht⟩
  · exact congrArg g e
  change (a = 0 ∧ c = 1) ∨ (a = 1 ∧ c = 0) at side
  change b.val + d.val = 1 at ht
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [show d = unitInterval.symm b from Subtype.ext (by rw [unitInterval.coe_symm_eq]; linarith)]
    exact even b
  · rw [show b = unitInterval.symm d from Subtype.ext (by rw [unitInterval.coe_symm_eq]; linarith)]
    exact (even d).symm

end Exploration

open Exploration

theorem exercise_4_4_plane : ¬ CompactSpace (Chapter02.Point 2) :=
  not_compactSpace_iff.mpr inferInstance
abbrev PlaneEscapesCompactness := exercise_4_4_plane

theorem exercise_4_4_sphere : CompactSpace Chapter01.Globe ∧ ¬ Obstruction Chapter01.Globe := by
  refine ⟨collapse_surj.compactSpace collapse_cont,?_⟩
  rintro ⟨f,hf,hn⟩
  obtain ⟨L,hL⟩ := Chapter01.disk_log (f ∘ collapse) (hf.1.comp collapse_cont) (fun x => hf.2 _)
  obtain ⟨g,hg,h⟩ := halveLog L hL
  let u := g (Chapter01.rim 1)
  have sq (z : Circle) : g (Chapter01.rim z) ^ 2 = u ^ 2 := by
    unfold u
    rw [h,h]
    exact congrArg f ((collapse_fiber _ _).mpr (Or.inr (by simp [Chapter01.rim])))
  have hu : u ≠ 0 := by
    intro e
    exact hf.2 _ ((h (Chapter01.rim 1)).symm.trans (by change u ^ 2 = 0; simp [e]))
  have same := constantSign (hg.comp Chapter01.rim_continuous)
    (continuous_const (y := u)) (fun _ => hu) sq
  apply hn
  refine descend (IsQuotientMap.of_surjective_continuous collapse_surj collapse_cont) hg h ?_
  intro x y e
  rcases (collapse_fiber _ _).mp e with rfl | ⟨hx,hy⟩
  · rfl
  rw [Complex.normSq_eq_norm_sq] at hx hy
  have xOnRim : ‖x.val‖ = 1 := by nlinarith [norm_nonneg x.val]
  have yOnRim : ‖y.val‖ = 1 := by nlinarith [norm_nonneg y.val]
  let a : Circle := ⟨x.val,mem_sphere_zero_iff_norm.mpr xOnRim⟩
  let b : Circle := ⟨y.val,mem_sphere_zero_iff_norm.mpr yOnRim⟩
  rcases same with he | he <;> exact (he a).trans (he b).symm
abbrev SphereHasNoSquareRootObstruction := exercise_4_4_sphere

theorem exercise_4_4_torus : CompactSpace Torus ∧ Independent Torus := by
  refine ⟨inferInstance,fun p => (p.1 : ℂ),fun p => (p.2 : ℂ),
    ⟨by fun_prop,fun _ => Circle.coe_ne_zero _⟩,⟨by fun_prop,fun _ => Circle.coe_ne_zero _⟩,
    restrict (fun z => (z,1)) (by fun_prop) (fun _ => rfl),
    restrict (fun z => (1,z)) (by fun_prop) (fun _ => rfl),
    restrict (fun z => (z,1)) (by fun_prop) (fun z => by simp)⟩
abbrev TorusHasIndependentObstructions := exercise_4_4_torus

theorem exercise_4_4_band :
    CompactSpace MobiusBand ∧ Obstruction MobiusBand ∧ ¬ Independent MobiusBand := by
  let f (x : MobiusBand) := (x.val.1 : ℂ)
  let core (z : Circle) : MobiusBand := ⟨(z,0),by
    obtain ⟨s,rfl⟩ := loop_surj z
    refine ⟨(s,⟨1/2,by constructor <;> norm_num⟩),?_⟩
    norm_num [sweep,height]⟩
  refine ⟨mobius_surj.compactSpace mobius_cont,⟨f,⟨by unfold f; fun_prop,fun _ =>
    Circle.coe_ne_zero _⟩,restrict core (by unfold core; fun_prop) (fun _ => rfl)⟩,?_⟩
  rintro ⟨u,v,hu,hv,h₁,h₂,h₃⟩
  obtain ⟨a,ha,ea,sa⟩ := oddSeam hu h₁
  obtain ⟨b,hb,eb,sb⟩ := oddSeam hv h₂
  apply h₃
  refine descend (IsQuotientMap.of_surjective_continuous mobius_surj mobius_cont)
    (ha.mul hb) (fun x => by simp [mul_pow,ea,eb]) ?_
  rintro ⟨x,t⟩ ⟨y,r⟩ e
  rcases (twist_fiber _ _).mp e with e | ⟨side,ht⟩
  · exact congrArg (fun p => a p * b p) e
  change (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) at side
  change t.val + r.val = 1 at ht
  simp only [Pi.mul_apply]
  rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [show r = unitInterval.symm t from Subtype.ext (by rw [unitInterval.coe_symm_eq]; linarith),
      sa,sb,neg_mul_neg]
  · rw [show t = unitInterval.symm r from Subtype.ext (by rw [unitInterval.coe_symm_eq]; linarith),
      sa,sb,neg_mul_neg]
abbrev BandHasOneIndependentObstruction := exercise_4_4_band

end
end Kinsey.TopologyOfSurfaces.Chapter04
