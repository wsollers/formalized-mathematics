import Kinsey.TopologyOfSurfaces.Chapter07.Descent
import Kinsey.TopologyOfSurfaces.Chapter04.Skeletons
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Analysis.Real.Sqrt

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter06 Set
noncomputable section

theorem p152_l03_counterexample :
    PreconnectedSpace Unit ∧ ¬ PreconnectedSpace Bool ∧
    ∃ f : Unit → Bool, Continuous f ∧ ¬ Function.Surjective f := by
  refine ⟨inferInstance,?_,fun _ => false,continuous_const,?_⟩
  · intro h
    have e : false = true :=
      (IsLocallyConstant.iff_continuous (id : Bool → Bool)).mpr continuous_id
        |>.apply_eq_of_preconnectedSpace false true
    contradiction
  · intro h; obtain ⟨_,h⟩ := h true; contradiction
abbrev ConnectedSourceAloneInsufficient := p152_l03_counterexample

theorem p157_l17_counterexample :
    ∃ f : unitInterval → unitInterval, Continuous f ∧ f 0 = 0 ∧ f 1 = 1 ∧
      f '' Ioo 0 1 = Ioo 0 1 ∧ ∃ x ∈ Ioo 0 1, f x ≠ x := by
  let f : unitInterval → unitInterval := fun x =>
    ⟨x.val^2,sq_nonneg _,by nlinarith [x.property.1,x.property.2]⟩
  refine ⟨f,by unfold f; fun_prop,Subtype.ext (by simp [f]),Subtype.ext (by simp [f]),?_,
    ⟨1/2,by constructor <;> norm_num⟩,by change (0:ℝ) < 1/2 ∧ (1:ℝ)/2 < 1; norm_num,
    fun h => (by norm_num : (1/2 : ℝ)^2 ≠ 1/2) (congrArg Subtype.val h)⟩
  ext x
  constructor
  · rintro ⟨y,⟨hy,hy'⟩,rfl⟩
    change (0 : ℝ) < y.val at hy
    change y.val < 1 at hy'
    change (0:ℝ) < y.val^2 ∧ y.val^2 < 1
    exact ⟨by positivity,by nlinarith⟩
  · rintro ⟨hx,hx'⟩
    change (0 : ℝ) < x.val at hx
    change x.val < 1 at hx'
    have h := Real.sq_sqrt hx.le
    have a := Real.sqrt_pos.mpr hx
    have b : Real.sqrt x.val < 1 := by nlinarith
    exact ⟨⟨Real.sqrt x.val,a.le,b.le⟩,⟨a,b⟩,Subtype.ext h⟩
abbrev VertexImagesDoNotFixParametrization := p157_l17_counterexample

abbrev p157_l18 := Chapter04.figure_4_33
abbrev FourLabelsNeedNotDetermineCellDimension := p157_l18

def pointChains : ℕ → Type
  | 0 => ℤ
  | _+1 => Null

def oneVertex : System where
  C := pointChains
  group k := by cases k <;> simp only [pointChains] <;> infer_instance
  d _ := 0
  square _ _ := rfl

theorem p162_l28_counterexample :
    ∃ a : ∀ k, oneVertex.C k →ₗ[ℤ] oneVertex.C k,
      definition_7_11 (id : Unit → Unit) oneVertex oneVertex a ∧
      ¬ Function.Injective (a 0) ∧
      ¬ Function.Injective (System.arrow (S := oneVertex) (T := oneVertex) a
        (show ∀ k x, oneVertex.d k (a (k+1) x) = a k (oneVertex.d k x) from
          fun k _ => (map_zero (a k)).symm) 0).onH := by
  let a : ∀ k, oneVertex.C k →ₗ[ℤ] oneVertex.C k := fun _ => 0
  refine ⟨a,⟨continuous_id,fun _ _ => rfl⟩,?_,?_⟩
  · intro h
    exact (by decide : (0:ℤ) ≠ 1) (h (show a 0 (0:ℤ) = a 0 (1:ℤ) from rfl))
  · let K := oneVertex.window 0
    let x : LinearMap.ker K.d := ⟨(0:ℤ),rfl⟩
    let y : LinearMap.ker K.d := ⟨(1:ℤ),rfl⟩
    intro h
    have e : cls K x = cls K y := @h (cls K x) (cls K y) rfl
    obtain ⟨u,hu⟩ := (p137_l05 K.d K.b x y).mp e
    exact (by decide : (0:ℤ) ≠ 0 - 1) hu
abbrev AHomeomorphismDoesNotInvertArbitraryChainData := p162_l28_counterexample

theorem p167_l02_corrected {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Finite B] {n : ℕ} (v : Fin n → A)
    (gen : ∀ x, ∃ a : Fin n → ℤ, x = ∑ i, a i • v i) : Finite (A →ₗ[ℤ] B) :=
  Finite.of_injective (fun f : A →ₗ[ℤ] B => fun i => f (v i))
    (fun f g h => p163_l12 f g v gen (congrFun h))
abbrev FiniteTargetBoundsHomomorphisms := @p167_l02_corrected

theorem p167_l02 {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module.Finite ℤ B] {n : ℕ} (v : Fin n → A)
    (gen : ∀ x, ∃ a : Fin n → ℤ, x = ∑ i, a i • v i) : Module.Finite ℤ (A →ₗ[ℤ] B) :=
  Module.Finite.of_injective
    (LinearMap.pi fun i => LinearMap.applyₗ (v i) : (A →ₗ[ℤ] B) →ₗ[ℤ] (Fin n → B))
    (fun f g h => p163_l12 f g v gen (congrFun h))
abbrev HomomorphismsNeedFinitelyManyIntegers := @p167_l02

end
end Kinsey.TopologyOfSurfaces.Chapter07
