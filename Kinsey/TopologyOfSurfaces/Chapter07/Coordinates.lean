import Kinsey.TopologyOfSurfaces.Chapter07.CellImages
import Kinsey.TopologyOfSurfaces.Chapter07.Descent

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter06
noncomputable section

variable {U C L A V D B M : Type} [AddCommGroup U] [AddCommGroup C]
  [AddCommGroup L] [AddCommGroup A] [AddCommGroup V] [AddCommGroup D]
  [AddCommGroup B] [AddCommGroup M]

/-- A complete additive coordinate on cycles, checked against the actual
boundary image. Its value off the kernel has no homological significance. -/
structure Reads (d : C →ₗ[ℤ] L) (b : U →ₗ[ℤ] C) (r : C →ₗ[ℤ] A) : Prop where
  square : ∀ y, d (b y) = 0
  onto : ∀ a, ∃ x, d x = 0 ∧ r x = a
  kernel : ∀ x, d x = 0 → (r x = 0 ↔ ∃ y, b y = x)

variable {d : C →ₗ[ℤ] L} {b : U →ₗ[ℤ] C} {r : C →ₗ[ℤ] A}
  {e : D →ₗ[ℤ] M} {c : V →ₗ[ℤ] D} {s : D →ₗ[ℤ] B}

lemma Reads.computes (h : Reads d b r) : Computes d b A :=
  computation_6_15 d b h.square r h.onto h.kernel

lemma Reads.classes (h : Reads d b r) (x y : LinearMap.ker d) :
    (relations d b).mkQ x = (relations d b).mkQ y ↔ r x.val = r y.val := by
  rw [p137_l05,← sub_eq_zero,← map_sub,h.kernel _ (by rw [map_sub,
    LinearMap.mem_ker.mp x.property,LinearMap.mem_ker.mp y.property,sub_zero])]
  rfl

def Carries (d : C →ₗ[ℤ] L) (b : U →ₗ[ℤ] C) (r : C →ₗ[ℤ] A)
    (e : D →ₗ[ℤ] M) (c : V →ₗ[ℤ] D) (s : D →ₗ[ℤ] B)
    (a : C →ₗ[ℤ] D) (g : A →ₗ[ℤ] B) :=
  Reads d b r ∧ Reads e c s ∧ ∀ x, d x = 0 → e (a x) = 0 ∧ s (a x) = g (r x)

lemma Carries.wellDefined {a : C →ₗ[ℤ] D} {g : A →ₗ[ℤ] B}
    (h : Carries d b r e c s a g) (x y : C) (hx : d x = 0) (hy : d y = 0)
    (hxy : Homologous b x y) : Homologous c (a x) (a y) := by
  have ht : d (x-y) = 0 := by rw [map_sub,hx,hy,sub_zero]
  have hr := (h.1.kernel _ ht).mpr hxy
  obtain ⟨he,hs⟩ := h.2.2 _ ht
  rw [hr,map_zero] at hs
  rw [map_sub] at hs he
  exact (h.2.1.kernel _ he).mp hs

lemma freeRead (L C U : Type) [AddCommGroup L] [AddCommGroup C] [AddCommGroup U] :
    Reads (0 : C →ₗ[ℤ] L) (0 : U →ₗ[ℤ] C) LinearMap.id :=
  ⟨fun _ => rfl,fun a => ⟨a,rfl,rfl⟩,fun _ _ =>
    ⟨fun h => ⟨0,Eq.symm h⟩,fun ⟨_,h⟩ => Eq.symm h⟩⟩

lemma vertexRead {d : C →ₗ[ℤ] Pair} (h : ∀ x, (d x).1 = -(d x).2)
    (onto : ∀ n : ℤ, ∃ x, (d x).2 = n) :
    Reads (0 : Pair →ₗ[ℤ] Null) d total := by
  refine ⟨fun _ => rfl,fun a => ⟨(a,0),rfl,by simp [total]⟩,?_⟩
  intro x _
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := onto x.2
    change x.1+x.2 = 0 at hx
    exact ⟨y,Prod.ext (by rw [h,hy]; omega) hy⟩
  · rintro ⟨y,rfl⟩
    simp [total,h]

lemma topRead (b : U →ₗ[ℤ] C) (r : U →ₗ[ℤ] A)
    (onto : ∀ a, ∃ x, b x = 0 ∧ r x = a)
    (inj : ∀ x, b x = 0 → r x = 0 → x = 0) :
    Reads b (0 : Null →ₗ[ℤ] U) r := by
  refine ⟨by simp,onto,fun x hx => ⟨fun h => ⟨0,(inj x hx h).symm⟩,?_⟩⟩
  rintro ⟨_,rfl⟩
  exact map_zero _

lemma vanishRead (b : U →ₗ[ℤ] C) (h : ∀ u, b u = 0 → u = 0) :
    Reads b (0 : Null →ₗ[ℤ] U) (0 : U →ₗ[ℤ] Null) :=
  topRead _ _ (fun _ => ⟨0,map_zero _,Subsingleton.elim _ _⟩) (fun x hx _ => h x hx)

lemma cyclicRead : Reads (0 : ℤ →ₗ[ℤ] ℤ) (winding 2) (residue 2) := by
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro t
    obtain ⟨z,hz⟩ := ZMod.intCast_surjective t
    exact ⟨z,rfl,hz⟩
  · intro x _
    change (x : ZMod 2) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨t,h⟩ => ⟨t,h.symm⟩,fun ⟨t,h⟩ => ⟨t,h.symm⟩⟩

def slantEnds : Triple →ₗ[ℤ] Triple :=
  integral (fun x => (x.1+x.2.2,x.2.1-x.2.2,-x.1-x.2.1))
    (by intros; ext <;> simp <;> omega)
def slantImage : Triple →ₗ[ℤ] Pair :=
  integral (fun x => (x.1+x.2.2,-x.2.1+x.2.2)) (by intros; ext <;> simp <;> omega)
def splitEnds : Pair →ₗ[ℤ] Triple :=
  integral (fun x => (x.1,-x.2,x.2-x.1)) (by intros; ext <;> simp <;> omega)

theorem p162_l19 (x : Triple) :
    splitEnds (slantImage x) = slantEnds x ∧
    slantImage (-x.1,x.1,x.1) = 0 ∧
    slantImage (0,0,1) = (1,1) ∧ splitEnds (1,1) = (1,-1,0) := by
  simp [splitEnds,slantEnds,slantImage,Prod.ext_iff] <;> omega
abbrev TwoEdgePathCommutes := p162_l19

end
end Kinsey.TopologyOfSurfaces.Chapter07
