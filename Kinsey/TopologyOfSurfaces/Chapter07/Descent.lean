import Kinsey.TopologyOfSurfaces.Chapter06.Homology

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter06
noncomputable section

def definition_7_7 {A B C D : Type*} (f : A → B) (g : C → D) (α : A → C) (β : B → D) :=
  β ∘ f = g ∘ α
abbrev SquareCommutes := @definition_7_7

theorem p159_l09 {A B C D : Type*} (f : A → B) (g : C → D) (α : A → C) (β : B → D) :
    definition_7_7 f g α β ↔ ∀ x, β (f x) = g (α x) := funext_iff
abbrev TwoPathsPointwise := @p159_l09

/-- A three-term window around one degree. -/
structure Window where
  U : Type
  C : Type
  L : Type
  [up : AddCommGroup U]
  [mid : AddCommGroup C]
  [low : AddCommGroup L]
  d : C →ₗ[ℤ] L
  b : U →ₗ[ℤ] C
  square : ∀ y, d (b y) = 0

attribute [instance] Window.up Window.mid Window.low

abbrev Window.H (K : Window) := Homology K.d K.b

structure Arrow (K L : Window) where
  up : K.U →ₗ[ℤ] L.U
  mid : K.C →ₗ[ℤ] L.C
  low : K.L →ₗ[ℤ] L.L
  lower : ∀ x, L.d (mid x) = low (K.d x)
  upper : ∀ x, L.b (up x) = mid (K.b x)

variable {K L M : Window}

def Arrow.follow (f : Arrow K L) (g : Arrow L M) : Arrow K M where
  up := g.up.comp f.up
  mid := g.mid.comp f.mid
  low := g.low.comp f.low
  lower x := by simp only [LinearMap.comp_apply,g.lower,f.lower]
  upper x := by simp only [LinearMap.comp_apply,g.upper,f.upper]

theorem p161_l06 (f : Arrow K L) (x : K.C) (hx : IsCycle K.d x) :
    IsCycle L.d (f.mid x) := (f.lower x).trans ((congrArg f.low hx).trans (map_zero _))
abbrev CyclesGoToCycles := @p161_l06

theorem p161_l10 (f : Arrow K L) (x y : K.C) (h : Homologous K.b x y) :
    Homologous L.b (f.mid x) (f.mid y) := by
  obtain ⟨u,hu⟩ := h
  exact ⟨f.up u,by rw [f.upper,hu,map_sub]⟩
abbrev EquivalentCyclesStayEquivalent := @p161_l10

def Arrow.cycles (f : Arrow K L) : LinearMap.ker K.d →ₗ[ℤ] LinearMap.ker L.d :=
  (f.mid.comp (LinearMap.ker K.d).subtype).codRestrict _
    (fun x => p161_l06 f x.val x.property)

def Arrow.onH (f : Arrow K L) : K.H →ₗ[ℤ] L.H :=
  (relations K.d K.b).mapQ (relations L.d L.b) f.cycles (by
    intro x hx
    obtain ⟨u,hu⟩ := (show ∃ u, K.b u = x.val from hx)
    exact (show ∃ v, L.b v = f.mid x.val from ⟨f.up u,by rw [f.upper,hu]⟩))

def cls (K : Window) (x : LinearMap.ker K.d) : K.H := (relations K.d K.b).mkQ x

theorem p161_l13 (f : Arrow K L) (x : LinearMap.ker K.d) (u v : K.H) :
    f.onH (cls K x) = cls L (f.cycles x) ∧ f.onH (u+v) = f.onH u + f.onH v :=
  ⟨rfl,map_add _ _ _⟩
abbrev AdditiveOnClasses := @p161_l13

theorem p162_l28 (f : Arrow K L) (g : Arrow L M) :
    (f.follow g).onH = g.onH.comp f.onH := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (relations K.d K.b).mkQ_surjective x
  rfl
abbrev ChainCompositionOnClasses := @p162_l28

lemma cancelOnH (f : Arrow K L) (g : Arrow L K) (h : ∀ x, g.mid (f.mid x) = x) :
    Function.LeftInverse g.onH f.onH := by
  intro x
  obtain ⟨y,rfl⟩ := (relations K.d K.b).mkQ_surjective x
  exact congrArg (cls K) (show g.cycles (f.cycles y) = y from Subtype.ext (h y.val))

theorem p162_l28_corrected (f : Arrow K L) (g : Arrow L K) (hf : ∀ x, g.mid (f.mid x) = x)
    (hg : ∀ x, f.mid (g.mid x) = x) : Function.Bijective f.onH :=
  ⟨(cancelOnH f g hf).injective,(cancelOnH g f hg).surjective⟩
abbrev ChainInverseGivesIsomorphism := @p162_l28_corrected

structure System where
  C : ℕ → Type
  [group : ∀ k, AddCommGroup (C k)]
  d : ∀ k, C (k+1) →ₗ[ℤ] C k
  square : ∀ k x, d k (d (k+1) x) = 0

attribute [instance] System.group

private def windowBoundary (S : System) : ∀ k : ℕ, S.C k →ₗ[ℤ] S.C (k-1)
  | 0 => 0
  | n+1 => S.d n

def System.window (S : System) (k : ℕ) : Window where
  U := S.C (k+1)
  C := S.C k
  L := S.C (k-1)
  d := windowBoundary S k
  b := S.d k
  square := by cases k with
    | zero => intro x; rfl
    | succ n => exact S.square n

def definition_7_11 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (K L : System) (a : ∀ k, K.C k →ₗ[ℤ] L.C k) :=
  Continuous f ∧ ∀ k x, L.d k (a (k+1) x) = a k (K.d k x)
abbrev ChainFunction := @definition_7_11

def System.arrow {S T : System} (a : ∀ k, S.C k →ₗ[ℤ] T.C k)
    (ha : ∀ k x, T.d k (a (k+1) x) = a k (S.d k x)) (k : ℕ) :
    Arrow (S.window k) (T.window k) where
  up := a (k+1)
  mid := a k
  low := a (k-1)
  lower := by cases k with
    | zero => intro x; exact (map_zero (a 0)).symm
    | succ n => exact ha n
  upper := ha k

def p162_l17 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S T : System} {a : ∀ k, S.C k →ₗ[ℤ] T.C k}
    (h : definition_7_11 f S T a) (k : ℕ) :
    (S.window k).H →ₗ[ℤ] (T.window k).H :=
  (System.arrow (S := S) (T := T) a h.2 k).onH
abbrev ChainFunctionOnHomology := @p162_l17

abbrev p163_l08 (S : System) (n : ℕ) (k : Fin (n+1)) := (S.window k.val).H
abbrev GradedHomology := p163_l08

abbrev p163_l09 (S T : System) (n : ℕ) :=
  ∀ k : Fin (n+1), p163_l08 S n k →ₗ[ℤ] p163_l08 T n k
abbrev GradedAction := p163_l09

theorem p163_l12 {A B : Type} [AddCommGroup A] [AddCommGroup B] (f g : A →ₗ[ℤ] B)
    {n : ℕ} (v : Fin n → A) (gen : ∀ x, ∃ a : Fin n → ℤ, x = ∑ i, a i • v i)
    (agree : ∀ i, f (v i) = g (v i)) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := gen x
  simp [map_sum,agree]
abbrev GeneratorsDetermineAction := @p163_l12

end
end Kinsey.TopologyOfSurfaces.Chapter07
