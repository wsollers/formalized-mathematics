import Kinsey.TopologyOfSurfaces.Chapter06.Simplices
import Kinsey.TopologyOfSurfaces.Chapter07.Descent

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter06
noncomputable section
variable {V W T : Type}

/-- The integral alternating presentation. The double-letter relation matters
over the integers: antisymmetry alone would only kill twice that generator. -/
inductive Rel (V : Type) : Chain (List V) → Prop
  | zero : Rel V 0
  | plus {x y} : Rel V x → Rel V y → Rel V (x+y)
  | scale (a : ℤ) {x} : Rel V x → Rel V (a • x)
  | head (v : V) {x} : Rel V x → Rel V (prepend v x)
  | repeated (v : V) (t : List V) : Rel V (atom (v::v::t))
  | flip (v w : V) (t : List V) : Rel V (atom (v::w::t) + atom (w::v::t))

def signs (V : Type) : Submodule ℤ (Chain (List V)) where
  carrier := {x | Rel V x}
  zero_mem' := .zero
  add_mem' := .plus
  smul_mem' := .scale

abbrev Alternating (V : Type) := Chain (List V) ⧸ signs V
def word (s : List V) : Alternating V := (signs V).mkQ (atom s)

private lemma prependAtom (v : V) (t : List V) :
    prepend v (atom t) = atom (v :: t) :=
  onAtom (fun s => atom (v :: s)) t

lemma doublePrefix (v : V) (x : Chain (List V)) :
    Rel V (prepend v (prepend v x)) := by
  have h := onGenerators (((signs V).mkQ.comp (prepend v)).comp (prepend v)) (by
    intro t
    change (signs V).mkQ (prepend v (prepend v (atom t))) = 0
    rw [prependAtom,prependAtom]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Rel.repeated v t)) x
  exact (Submodule.Quotient.mk_eq_zero _).mp h

lemma flipPrefix (v w : V) (x : Chain (List V)) :
    Rel V (prepend v (prepend w x) + prepend w (prepend v x)) := by
  have h := onGenerators ((signs V).mkQ.comp
    ((prepend v).comp (prepend w) + (prepend w).comp (prepend v))) (by
      intro t
      change (signs V).mkQ (prepend v (prepend w (atom t)) +
        prepend w (prepend v (atom t))) = 0
      simp only [prependAtom]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Rel.flip v w t)) x
  exact (Submodule.Quotient.mk_eq_zero _).mp h

lemma deleteRel {x : Chain (List V)} (hx : Rel V x) : Rel V (deletion V x) := by
  induction hx with
  | zero => rw [map_zero]; exact .zero
  | plus _ _ ih jh => rw [map_add]; exact .plus ih jh
  | scale a _ ih => rw [map_smul]; exact .scale a ih
  | head v h ih =>
    rw [← LinearMap.comp_apply,coneIdentity,LinearMap.sub_apply,LinearMap.id_apply,
      LinearMap.comp_apply]
    exact (signs V).sub_mem h (Rel.head _ ih)
  | repeated v t =>
    simp only [deletion,onAtom,omissions,map_sub]
    rw [show prepend v (atom t) = atom (v::t) by simp [prepend],sub_sub_cancel]
    exact doublePrefix _ _
  | flip v w t =>
    simp only [map_add,deletion,onAtom,omissions,map_sub]
    rw [show prepend v (atom t) = atom (v::t) by simp [prepend],
      show prepend w (atom t) = atom (w::t) by simp [prepend]]
    convert flipPrefix v w (omissions t) using 1
    abel

def rename (f : V → W) : Chain (List V) →ₗ[ℤ] Chain (List W) :=
  definition_6_7 (fun s => atom (s.map f))

lemma renamePrefix (f : V → W) (v : V) :
    (rename f).comp (prepend v) = (prepend (f v)).comp (rename f) := by
  apply cells_ext
  intro t
  simp [rename,prepend]

lemma renameRel (f : V → W) {x : Chain (List V)} (hx : Rel V x) :
    Rel W (rename f x) := by
  induction hx with
  | zero => rw [map_zero]; exact .zero
  | plus _ _ ih jh => rw [map_add]; exact .plus ih jh
  | scale a _ ih => rw [map_smul]; exact .scale a ih
  | head v _ ih =>
    rw [← LinearMap.comp_apply,renamePrefix,LinearMap.comp_apply]
    exact .head _ ih
  | repeated v t => simp only [rename,onAtom,List.map_cons]; exact .repeated _ _
  | flip v w t => simp only [map_add,rename,onAtom,List.map_cons]; exact .flip _ _ _

def diff (V : Type) : Alternating V →ₗ[ℤ] Alternating V :=
  (signs V).mapQ (signs V) (deletion V) (fun _ h => deleteRel h)

def push (f : V → W) : Alternating V →ₗ[ℤ] Alternating W :=
  (signs V).mapQ (signs W) (rename f) (fun _ h => renameRel f h)

lemma pushWord (f : V → W) (s : List V) : push f (word s) = word (s.map f) := by
  change (signs W).mkQ (rename f (atom s)) = _
  rw [rename,onAtom]; rfl

lemma prefixRepeat (v : V) (s : List V) (h : v ∈ s) : Rel V (atom (v::s)) := by
  induction s with
  | nil => simp at h
  | cons w t ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact .repeated _ _
    have r := Rel.head w (ih h)
    simp only [prepend,onAtom] at r
    change atom (v :: w :: t) ∈ signs V
    simpa only [add_sub_cancel_right] using (signs V).sub_mem (Rel.flip v w t) r

theorem p160_l02 (s : List V) (h : ¬ s.Nodup) : word s = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  change Rel V (atom s)
  induction s with
  | nil => simp at h
  | cons v t ih =>
    by_cases hv : v ∈ t
    · exact prefixRepeat v t hv
    · simpa only [prepend,onAtom] using
        Rel.head v (ih (fun hn => h (List.nodup_cons.mpr ⟨hv,hn⟩)))
abbrev DegenerateSimplexVanishes := @p160_l02

open Classical in
theorem p160_l04 (f : V → W) (s : List V) :
    push f (word s) = if (s.map f).Nodup then word (s.map f) else 0 := by
  classical
  rw [pushWord]
  split
  · rfl
  · exact p160_l02 _ ‹_›
abbrev SimplexImageWithCollisions := @p160_l04

lemma alternating_ext {A : Type} [AddCommGroup A] {f g : Alternating V →ₗ[ℤ] A}
    (h : ∀ t, f (word t) = g (word t)) : f = g := by
  have he : f.comp (signs V).mkQ = g.comp (signs V).mkQ := cells_ext h
  exact (signs V).quot_hom_ext _ _ (LinearMap.congr_fun he)

theorem p158_l14 (f : V → W) (g : W → T) :
    push (g ∘ f) = (push g).comp (push f) := by
  apply alternating_ext
  intro t
  simp [pushWord]
abbrev VertexMapComposition := @p158_l14

lemma pushId : push (id : V → V) = LinearMap.id := by
  apply alternating_ext
  intro t
  simp [pushWord]

lemma omissions_map (f : V → W) (t : List V) :
    omissions (t.map f) = rename f (omissions t) := by
  induction t with
  | nil => simp [omissions]
  | cons v t ih =>
    rw [List.map_cons,omissions,omissions,map_sub,← LinearMap.comp_apply (rename f) (prepend v),
      renamePrefix,LinearMap.comp_apply,ih]
    simp [rename]

theorem p160_l09 (f : V → W) :
    (diff W).comp (push f) = (push f).comp (diff V) := by
  apply alternating_ext
  intro t
  rw [LinearMap.comp_apply,pushWord]
  change (signs W).mkQ (deletion W (atom (t.map f))) =
    (signs W).mkQ (rename f (deletion V (atom t)))
  simp only [deletion,onAtom,omissions_map]
abbrev AlternatingDeletionNatural := @p160_l09

theorem p160_l15 (f : V → W) (s : List V) (h : ¬ (s.map f).Nodup) :
    push f (diff V (word s)) = 0 := by
  rw [← LinearMap.comp_apply,← p160_l09,LinearMap.comp_apply,pushWord,p160_l02 _ h,map_zero]
abbrev SurvivingFacesCancel := @p160_l15

lemma diff_sq (x : Alternating V) : diff V (diff V x) = 0 := by
  obtain ⟨c,rfl⟩ := (signs V).mkQ_surjective x
  change (signs V).mkQ (deletion V (deletion V c)) = 0
  rw [show deletion V (deletion V c) = 0 from theorem_6_10_ordered 1 c,map_zero]

end
end Kinsey.TopologyOfSurfaces.Chapter07
