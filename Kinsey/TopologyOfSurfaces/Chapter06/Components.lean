import Kinsey.TopologyOfSurfaces.Chapter06.Homology

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section
open Chapter05

variable {V E R : Type} [Fintype E] (L : Links V E)

theorem p135_l22 (x y : V) :
    Homologous (incidence L) (atom x) (atom y) ↔ Reach L Finset.univ x y := by
  classical
  constructor
  · rintro ⟨z,hz⟩ p hp
    let f := definition_6_7 (fun v => if p v then (1 : ℤ) else 0)
    have h : f (incidence L z) = 0 := by
      apply onGenerators (f.comp (incidence L)) _ z
      intro e
      simp [f,incidence,ends,hp e (Finset.mem_univ e)]
    rw [hz,map_sub,sub_eq_zero] at h
    by_cases a : p x <;> by_cases b : p y <;> simp_all [f]
  · intro r
    let q := (LinearMap.range (incidence L)).mkQ
    have eq := respects L r (fun v => q (atom v)) (by
      intro e _
      apply Eq.symm
      apply (Submodule.Quotient.eq _).mpr
      exact ⟨atom e,(figure_6_6 L e).1⟩)
    exact (Submodule.Quotient.eq _).mp eq
abbrev VertexClassesAreEdgeComponents := @p135_l22

/-- A label per component may be chosen independently of edge and vertex order. -/
theorem p142_l20 (label : V → R) (onto : Function.Surjective label)
    (hc : ∀ x y, label x = label y ↔ Reach L Finset.univ x y) :
    Computes (0 : Chain V →ₗ[ℤ] Null) (incidence L) (Chain R) := by
  classical
  choose rep hrep using onto
  let f := definition_6_7 (fun v => atom (label v))
  let g := definition_6_7 (fun r => atom (rep r))
  let q := (LinearMap.range (incidence L)).mkQ
  have fg : f.comp g = LinearMap.id := by
    apply cells_ext
    intro r
    simp [f,g,hrep]
  have agree : q.comp (g.comp f) = q := by
    apply cells_ext
    intro x
    change q (g (f (atom x))) = q (atom x)
    have labelAtom : f (atom x) = atom (label x) := onAtom (fun v => atom (label v)) x
    have representativeAtom : g (atom (label x)) = atom (rep (label x)) :=
      onAtom (fun r => atom (rep r)) (label x)
    rw [labelAtom,representativeAtom]
    have reachable : Reach L Finset.univ (rep (label x)) x :=
      (hc (rep (label x)) x).mp (hrep (label x))
    have sameClass := (p135_l22 L (rep (label x)) x).mpr reachable
    exact (Submodule.Quotient.eq (LinearMap.range (incidence L))
      (x := atom (rep (label x))) (y := atom x)).mpr sameClass
  refine computation_6_15 (0 : Chain V →ₗ[ℤ] Null) (incidence L) (fun _ => rfl) f ?_ ?_
  · exact fun t => ⟨g t,rfl,LinearMap.congr_fun fg t⟩
  · intro x _
    constructor
    · intro hx
      have h : q (g (f x)) = q x := LinearMap.congr_fun agree x
      rw [hx,map_zero,map_zero] at h
      exact (Submodule.Quotient.mk_eq_zero _).mp h.symm
    · rintro ⟨z,rfl⟩
      apply onGenerators (f.comp (incidence L)) _ z
      intro e
      have he := (hc (L e false) (L e true)).mpr (fun p hp => hp e (Finset.mem_univ e))
      simp [f,incidence,ends,he]
abbrev FreeGroupOnComponents := @p142_l20

def disconnected : Links (Fin 8) (Fin 10) :=
  fun e t => if t then ![1,4,2,3,3,3,1,6,7,7] e else ![0,0,1,2,4,3,4,5,6,5] e

theorem figure_6_16 :
    Computes (0 : Chain (Fin 8) →ₗ[ℤ] Null) (incidence disconnected) (Chain Bool) ∧
    ∀ i j, Homologous (incidence disconnected) (atom i) (atom j) ↔
      decide (i.val < 5) = decide (j.val < 5) := by
  let c (i : Fin 8) := decide (i.val < 5)
  have hc (i j) : c i = c j ↔ Reach disconnected Finset.univ i j := by
    constructor
    · intro h p hp
      have a := hp 0 (Finset.mem_univ _)
      have b := hp 1 (Finset.mem_univ _)
      have d := hp 2 (Finset.mem_univ _)
      have e := hp 3 (Finset.mem_univ _)
      have f := hp 7 (Finset.mem_univ _)
      have g := hp 8 (Finset.mem_univ _)
      simp [disconnected] at a b d e f g
      have rep (k : Fin 8) : p k = if c k then p 0 else p 5 := by
        fin_cases k <;> norm_num [c] <;> grind
      exact (rep i).trans (by rw [h,← rep j])
    · exact fun h => respects disconnected h c (by intro e _; fin_cases e <;> decide)
  refine ⟨p142_l20 disconnected c ?_ hc,fun i j => (p135_l22 _ i j).trans (hc i j).symm⟩
  rintro (_|_)
  · exact ⟨5,rfl⟩
  · exact ⟨0,rfl⟩
abbrev TwoVertexClasses := figure_6_16

end
end Kinsey.TopologyOfSurfaces.Chapter06
