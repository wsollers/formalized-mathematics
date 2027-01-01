import Kinsey.TopologyOfSurfaces.Chapter09.GraphTrees
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

namespace Kinsey.TopologyOfSurfaces.Chapter09.GraphMaps
open Chapter01 Chapter01.Drawing.Point
open scoped unitInterval ContinuousMap Real
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- Circle-valued maps with a continuous angle. -/
def angled : Subgroup C(X,Circle) where
  carrier := {f | ∃ g : C(X,ℝ), ∀ x, Circle.exp (g x) = f x}
  one_mem' := ⟨0,fun x => by simp⟩
  mul_mem' := by
    rintro f f' ⟨g,hg⟩ ⟨g',hg'⟩
    exact ⟨g+g',fun x => by simp [Circle.exp_add,hg,hg']⟩
  inv_mem' := by
    rintro f ⟨g,hg⟩
    exact ⟨-g,fun x => by simp [Circle.exp_neg,hg]⟩

lemma angled_homotopic {f g : C(X,Circle)} (h : f.Homotopic g) : f⁻¹*g ∈ angled X := by
  obtain ⟨H⟩ := h
  let K : C(I × X,Circle) := ⟨fun p => (f p.2)⁻¹*H p,by fun_prop⟩
  have start (x) : K (0,x) = Circle.exp ((0 : C(X,ℝ)) x) := by simp [K]
  let L := Circle.isCoveringMap_exp.liftHomotopy K 0 start
  refine ⟨⟨fun x => L (1,x),by fun_prop⟩,fun x => ?_⟩
  have := congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts K 0 start) (1,x)
  exact this.trans (by simp [K])

variable (X) in
/-- Circle-valued maps up to those with an angle. -/
abbrev Turning := C(X,Circle) ⧸ angled X

def turning (f : C(X,Y)) : Turning Y →* Turning X :=
  QuotientGroup.map _ _ (ContinuousMap.compMonoidHom' f) (by
    rintro u ⟨g,hg⟩
    exact ⟨g.comp f,fun x => hg (f x)⟩)

lemma turning_homotopic {f g : C(X,Y)} (h : f.Homotopic g) : turning f = turning g := by
  ext u
  exact (QuotientGroup.eq).mpr (angled_homotopic ((ContinuousMap.Homotopic.refl u).comp h))

/-- The turning group depends only on the homotopy type. -/
def turningEquiv (e : X ≃ₕ Y) : Turning Y ≃* Turning X :=
  MonoidHom.toMulEquiv (turning e.toFun) (turning e.invFun)
    (by
      have : (turning e.invFun).comp (turning e.toFun) = turning (e.toFun.comp e.invFun) := by
        ext u; rfl
      rw [this,turning_homotopic e.right_inv]
      ext u; rfl)
    (by
      have : (turning e.toFun).comp (turning e.invFun) = turning (e.invFun.comp e.toFun) := by
        ext u; rfl
      rw [this,turning_homotopic e.left_inv]
      ext u; rfl)

/-- A lift of a closed path turns `k` times. -/
def Turns (u : I → Circle) (k : ℤ) : Prop :=
  ∃ g : C(I,ℝ), (∀ t, Circle.exp (g t) = u t) ∧ g 1 = g 0+k*(2*π)

lemma lift_from (u : C(I,Circle)) (θ : ℝ) (h : Circle.exp θ = u 0) :
    ∃ g : C(I,ℝ), (∀ t, Circle.exp (g t) = u t) ∧ g 0 = θ := by
  obtain ⟨g,hg,h0⟩ := Circle.isCoveringMap_exp.exists_path_lifts u θ h.symm
  exact ⟨g,congrFun hg,h0⟩

lemma turns_exists (u : C(I,Circle)) (h : u 0 = u 1) : ∃ k, Turns u k := by
  obtain ⟨θ,hθ⟩ : ∃ θ, Circle.exp θ = u 0 := ⟨_,Circle.exp_arg (u 0)⟩
  obtain ⟨g,hg,-⟩ := lift_from u θ hθ
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp ((hg 1).trans (h.symm.trans (hg 0).symm))
  exact ⟨k,g,hg,hk⟩

lemma turns_change {u : I → Circle} {g h : C(I,ℝ)} (hg : ∀ t, Circle.exp (g t) = u t)
    (hh : ∀ t, Circle.exp (h t) = u t) : h 1-h 0 = g 1-g 0 := by
  let h' : I → ℝ := fun t => h t+(g 0-h 0)
  have e : (⇑g : I → ℝ) = h' := Circle.isCoveringMap_exp.eq_of_comp_eq g.continuous
    (h.continuous.add continuous_const) (funext fun t => by
      change Circle.exp (g t) = Circle.exp (h t+(g 0-h 0))
      rw [Circle.exp_add,Circle.exp_sub,hg,hg,hh,hh]; simp) 0
      (by change g 0 = h 0+(g 0-h 0); ring)
  have := congrFun e 1
  change g 1 = h 1+(g 0-h 0) at this
  linarith

lemma Turns.unique {u : I → Circle} {k l : ℤ} (a : Turns u k) (b : Turns u l) : k = l := by
  obtain ⟨g,hg,hk⟩ := a
  obtain ⟨h,hh,hl⟩ := b
  have := turns_change hg hh
  have e : ((l:ℝ)-k)*(2*π) = 0 := by rw [hk,hl] at this; linarith
  have : (l:ℝ) = k := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (by positivity))
  exact_mod_cast this.symm

lemma Turns.mul {u v : I → Circle} {k l : ℤ} (a : Turns u k) (b : Turns v l) :
    Turns (fun t => u t*v t) (k+l) := by
  obtain ⟨g,hg,hk⟩ := a
  obtain ⟨h,hh,hl⟩ := b
  exact ⟨g+h,fun t => by simp [Circle.exp_add,hg,hh],by
    simp only [ContinuousMap.add_apply,hk,hl]; push_cast; ring⟩

variable {n : ℕ}

lemma rose_node (v : Fin (rose n).vertices) : v = 0 := Subsingleton.elim v 0

lemma loop_turns (f : C((rose n).Point,Circle)) (j : Fin n) :
    ∃ k, Turns (fun t => f (stroke (G := rose n) j t)) k :=
  turns_exists (f.comp (stroke (G := rose n) j).toContinuousMap) (by
    change f (stroke (G := rose n) j 0) = f (stroke (G := rose n) j 1)
    rw [Path.source,Path.target])

/-- How often each loop goes around the circle. -/
def petals : C((rose n).Point,Circle) →* Multiplicative (Fin n → ℤ) :=
  MonoidHom.mk' (fun f => .ofAdd fun j => (loop_turns f j).choose) fun f g =>
    congrArg Multiplicative.ofAdd (funext fun j =>
      (loop_turns (f*g) j).choose_spec.unique
        ((loop_turns f j).choose_spec.mul (loop_turns g j).choose_spec))

lemma petals_spec (f : C((rose n).Point,Circle)) (j : Fin n) :
    Turns (fun t => f (stroke (G := rose n) j t)) ((petals f).toAdd j) :=
  (loop_turns f j).choose_spec

lemma petals_onto : Function.Surjective (petals (n := n)) := by
  intro k
  let p (j : Fin n) : Path (1 : Circle) 1 :=
    { toFun := fun t => Circle.exp (t*(k.toAdd j*(2*π)))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by
        have := Circle.exp_eq_exp.mpr (⟨k.toAdd j,by ring⟩ :
          ∃ m : ℤ, (k.toAdd j*(2*π) : ℝ) = 0+m*(2*π))
        simp [this] }
  let f : C((rose n).Point,Circle) := draw (G := rose n) (fun _ => 1) p
  refine ⟨f,Multiplicative.toAdd.injective (funext fun j => (petals_spec f j).unique ?_)⟩
  refine ⟨⟨fun t => t*(k.toAdd j*(2*π)),by fun_prop⟩,fun t => ?_,by simp⟩
  exact (congrArg (fun q => q t) (draw_stroke (G := rose n) (fun _ => 1) p j)).symm

lemma petals_kernel : (petals (n := n)).ker = angled (rose n).Point := by
  ext f
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    obtain ⟨θ,hθ⟩ : ∃ θ, Circle.exp θ = f (node 0) := ⟨_,Circle.exp_arg (f (node 0))⟩
    have close (j : Fin n) : ∃ g : Path θ θ, ∀ t, Circle.exp (g t) = f (stroke (G := rose n) j t) := by
      obtain ⟨g,hg,h0⟩ := lift_from (f.comp (stroke (G := rose n) j).toContinuousMap) θ
        (hθ.trans (congrArg f (stroke (G := rose n) j).source.symm))
      obtain ⟨g',hg',h1⟩ := petals_spec f j
      have z : (petals f).toAdd j = 0 := by rw [h]; rfl
      rw [z] at h1
      have c := turns_change hg' hg
      exact ⟨⟨g,h0,by
        have : g 1-g 0 = 0 := by rw [c,h1]; simp
        exact (sub_eq_zero.mp this).trans h0⟩,hg⟩
    choose g hg using close
    let G : C((rose n).Point,ℝ) := draw (G := rose n) (fun _ => θ) g
    refine ⟨G,congrFun (same (f := fun x => Circle.exp (G x)) (fun v => ?_) fun j t => ?_)⟩
    · rw [rose_node v]; exact hθ
    · refine Eq.trans ?_ (hg j t)
      exact congrArg (fun q => Circle.exp (q t)) (draw_stroke (G := rose n) (fun _ => θ) g j)
  · rintro ⟨g,hg⟩
    refine Multiplicative.toAdd.injective (funext fun j => (petals_spec f j).unique ?_)
    refine ⟨g.comp (stroke (G := rose n) j).toContinuousMap,fun t => hg _,?_⟩
    change g (stroke (G := rose n) j 1) = g (stroke (G := rose n) j 0)+((0:ℤ):ℝ)*_
    rw [Path.source,Path.target]; simp

def petalsEquiv : Turning (rose n).Point ≃* Multiplicative (Fin n → ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq petals_kernel.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ petals_onto)

/-- Bouquets with different numbers of loops have different homotopy types. -/
theorem rose_loops {m n : ℕ} (e : (rose m).Point ≃ₕ (rose n).Point) : m = n := by
  let a : (Fin n → ℤ) ≃+ (Fin m → ℤ) := MulEquiv.toAdditive
    (petalsEquiv.symm.trans ((turningEquiv e).trans petalsEquiv))
  have := LinearEquiv.finrank_eq a.toIntLinearEquiv
  rw [Module.finrank_fin_fun,Module.finrank_fin_fun] at this
  exact this.symm

end
end Kinsey.TopologyOfSurfaces.Chapter09.GraphMaps
