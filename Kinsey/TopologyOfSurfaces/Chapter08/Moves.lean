import Kinsey.TopologyOfSurfaces.Chapter08.Triangle

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter06 Chapter07
noncomputable section

variable {K L : Window}

lemma detects (f : Arrow K L)
    (inj : ∀ x y, L.b y = f.mid x → ∃ z, K.b z = x)
    (onto : ∀ y, L.d y = 0 → ∃ x, K.d x = 0 ∧ ∃ u, L.b u = y - f.mid x) :
    Function.Bijective f.onH := by
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := (relations K.d K.b).mkQ_surjective x
    obtain ⟨b,rfl⟩ := (relations K.d K.b).mkQ_surjective y
    obtain ⟨u,hu⟩ := (p137_l05 L.d L.b (f.cycles a) (f.cycles b)).mp h
    apply (p137_l05 K.d K.b a b).mpr
    exact inj (a.val - b.val) u (by rw [map_sub]; exact hu)
  · intro y
    obtain ⟨b,rfl⟩ := (relations L.d L.b).mkQ_surjective y
    obtain ⟨a,ha,u,hu⟩ := onto b.val b.property
    refine ⟨cls K ⟨a,ha⟩,Eq.symm ?_⟩
    exact (p137_l05 L.d L.b b (f.cycles ⟨a,ha⟩)).mpr ⟨u,hu⟩

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

def includeOld (A : Type) [AddCommGroup A] : A →ₗ[ℤ] A × ℤ := LinearMap.id.prod 0

def diagonal (d : A →ₗ[ℤ] B) (c : B) : A × ℤ →ₗ[ℤ] B × ℤ :=
  integral (fun z => (d z.1 - z.2 • c,z.2)) (by
    intros; apply Prod.ext <;> simp [add_smul] <;> abel)

def lowered (d : A →ₗ[ℤ] B) (c : A) : A × ℤ →ₗ[ℤ] B :=
  integral (fun z => d (z.1 + z.2 • c)) (by intros; simp [add_smul]; abel)

variable (P : PlaneChain)

/-- The old face basis vector stands for the sum of the two pieces.
The extra basis vector is the second piece, with boundary new edge − c. -/
def cut (c : P.E) : PlaneChain where
  F := P.F × ℤ
  E := P.E × ℤ
  V := P.V
  b := diagonal P.b c
  d := lowered P.d c
  sq := by intro z; simp [lowered,diagonal,P.sq]

theorem figure_8_1 (a c : P.E) (s : P.F) (h : P.b s = a-c) :
    (cut P c).b (s,-1) = (a,-1) ∧ (cut P c).b (0,1) = (-c,1) ∧
    (s,(-1 : ℤ)) + (0,1) = includeOld _ s ∧
    (cut P c).b (includeOld _ s) = includeOld _ (P.b s) := by
  simp [cut,diagonal,includeOld,h]
abbrev DiagonalCancels := @figure_8_1

def cutTop (c : P.E) : Arrow P.top (cut P c).top where
  up := LinearMap.id
  mid := includeOld _
  low := includeOld _
  lower := by intro x; simp [PlaneChain.top,cut,diagonal,includeOld]
  upper := by intro x; simp [PlaneChain.top]

def cutMid (c : P.E) : Arrow P.mid (cut P c).mid where
  up := includeOld _
  mid := includeOld _
  low := LinearMap.id
  lower := by intro x; simp [PlaneChain.mid,cut,lowered,includeOld]
  upper := by intro x; simp [PlaneChain.mid,cut,diagonal,includeOld]

def cutBase (c : P.E) : Arrow P.base (cut P c).base where
  up := includeOld _
  mid := LinearMap.id
  low := LinearMap.id
  lower := fun _ => rfl
  upper := by intro x; simp [PlaneChain.base,cut,lowered,includeOld]

theorem p177_l28 (A : Type) [AddCommGroup A] : ¬ Function.Surjective (includeOld A) := by
  intro h
  obtain ⟨x,hx⟩ := h (0,1)
  exact zero_ne_one (show (0 : ℤ) = 1 from congrArg Prod.snd hx)
abbrev NewGeneratorMissed := p177_l28

theorem p178_l04 (c : P.E) (u : P.F) (n : ℤ) :
    (cut P c).b (u,n) = 0 ↔ P.b u = 0 ∧ n = 0 := by
  change (P.b u - n • c,n) = (0,0) ↔ _
  simp [Prod.mk.injEq,and_congr_left_iff]
abbrev EqualTileMultiplicities := @p178_l04

theorem p178_l20 (c : P.E) (x : P.E) (n : ℤ) :
    Homologous (cut P c).b (x,n) (includeOld _ (x + n • c)) := by
  exact ⟨(0,n),by simp [cut,diagonal,includeOld]⟩
abbrev EliminateDiagonal := @p178_l20

theorem p178_l02 (c : P.E) : Function.Bijective (cutTop P c).onH ∧
    Function.Bijective (cutMid P c).onH ∧ Function.Bijective (cutBase P c).onH := by
  refine ⟨detects _ ?_ ?_,detects _ ?_ ?_,detects _ ?_ ?_⟩
  · exact fun x y h => ⟨0,congrArg Prod.fst h⟩
  · rintro ⟨x,n⟩ hx
    obtain ⟨h,rfl⟩ := (p178_l04 P c x n).mp hx
    exact ⟨x,h,0,(sub_self _).symm⟩
  · rintro x ⟨u,n⟩ h
    change (P.b u - n • c,n) = (x,0) at h
    obtain ⟨e,rfl⟩ := Prod.mk.inj h
    exact ⟨u,by simpa using e⟩
  · rintro ⟨x,n⟩ hx
    exact ⟨x + n • c,hx,p178_l20 P c x n⟩
  · rintro x ⟨u,n⟩ h
    exact ⟨u + n • c,h⟩
  · exact fun x _ => ⟨x,rfl,0,(map_zero _).trans (sub_self _).symm⟩
abbrev CutInclusionBijective := @p178_l02

theorem lemma_8_1_1 (c : P.E) : Same P (cut P c) := by
  obtain ⟨a,b,d⟩ := p178_l02 P c
  exact ⟨⟨LinearEquiv.ofBijective _ a⟩,⟨LinearEquiv.ofBijective _ b⟩,
    ⟨LinearEquiv.ofBijective _ d⟩⟩
abbrev CutFacePreservesGroups := @lemma_8_1_1

/-- The extra ray goes from `p` to the new point. The old edge
coordinate, if split, denotes the entire path through that point. -/
def ray (p : P.V) : PlaneChain where
  F := P.F
  E := P.E × ℤ
  V := P.V × ℤ
  b := (includeOld _).comp P.b
  d := diagonal P.d p
  sq := by intro x; simp [diagonal,includeOld,P.sq]

def rayTop (p : P.V) : Arrow P.top (ray P p).top where
  up := LinearMap.id
  mid := LinearMap.id
  low := includeOld _
  lower := fun _ => rfl
  upper := fun _ => rfl
def rayMid (p : P.V) : Arrow P.mid (ray P p).mid where
  up := LinearMap.id
  mid := includeOld _
  low := includeOld _
  lower := by intro x; simp [PlaneChain.mid,ray,diagonal,includeOld]
  upper := fun _ => rfl
def rayBase (p : P.V) : Arrow P.base (ray P p).base where
  up := includeOld _
  mid := includeOld _
  low := LinearMap.id
  lower := fun _ => rfl
  upper := by intro x; simp [PlaneChain.base,ray,diagonal,includeOld]

theorem exercise_8_2_2 (p : P.V) : Same P (ray P p) := by
  have a : Function.Bijective (rayTop P p).onH := by
    apply detects
    · exact fun x u h => ⟨u,h⟩
    · exact fun y h => ⟨y,congrArg Prod.fst h,0,(sub_self _).symm⟩
  have b : Function.Bijective (rayMid P p).onH := by
    apply detects
    · exact fun x u h => ⟨u,congrArg Prod.fst h⟩
    · rintro ⟨x,n⟩ hx
      change (P.d x - n • p,n) = (0,0) at hx
      obtain ⟨e,rfl⟩ := Prod.mk.inj hx
      exact ⟨x,by simpa [PlaneChain.mid] using e,0,(map_zero _).trans (sub_self _).symm⟩
  have c : Function.Bijective (rayBase P p).onH := by
    apply detects
    · rintro x ⟨u,n⟩ h
      change (P.d u - n • p,n) = (x,0) at h
      obtain ⟨e,rfl⟩ := Prod.mk.inj h
      exact ⟨u,by simpa using e⟩
    · rintro ⟨x,n⟩ _
      exact ⟨x + n • p,rfl,(0,n),by simp [PlaneChain.base,rayBase,ray,diagonal,includeOld]⟩
  exact ⟨⟨LinearEquiv.ofBijective _ a⟩,⟨LinearEquiv.ofBijective _ b⟩,
    ⟨LinearEquiv.ofBijective _ c⟩⟩
abbrev AddInteriorPointAndRay := @exercise_8_2_2

theorem exercise_8_2_3 (p q : P.V) (e : P.E) (h : P.d e = q-p) :
    (ray P p).d (0,1) = (-p,1) ∧ (ray P p).d (e,-1) = (q,-1) ∧
    (0,(1 : ℤ)) + (e,-1) = includeOld _ e ∧
    (∀ z, (ray P p).b z = includeOld _ (P.b z)) ∧ Same P (ray P p) := by
  refine ⟨?_,?_,?_,fun _ => rfl,exercise_8_2_2 P p⟩ <;> simp [ray,diagonal,includeOld,h]
abbrev SplitEveryOccurrenceOfEdge := @exercise_8_2_3

inductive Move : PlaneChain → PlaneChain → Prop
  | tile (Q : PlaneChain) (c : Q.E) : Move Q (cut Q c)
  | point (Q : PlaneChain) (p : Q.V) : Move Q (ray Q p)
  | split (Q : PlaneChain) (p q : Q.V) (e : Q.E) (h : Q.d e = q-p) : Move Q (ray Q p)

theorem lemma_8_1 (Q : PlaneChain) (h : Move P Q ∨ Move Q P) : Same P Q := by
  have step {A B} (h : Move A B) : Same A B := by
    cases h with
    | tile R c => exact lemma_8_1_1 R c
    | point R p => exact exercise_8_2_2 R p
    | split R p q e he => exact (exercise_8_2_3 R p q e he).2.2.2.2
  exact h.elim step (fun a => (step a).symm)
abbrev ElementaryMoveEitherWay := @lemma_8_1

lemma along {A B : PlaneChain} (h : Relation.ReflTransGen Move A B) : Same A B := by
  induction h with
  | refl => exact ⟨⟨LinearEquiv.refl _ _⟩,⟨LinearEquiv.refl _ _⟩,⟨LinearEquiv.refl _ _⟩⟩
  | tail _ e ih => exact ih.trans (lemma_8_1 _ _ (.inl e))

theorem p179_l20 (Q R : PlaneChain) (a : Relation.ReflTransGen Move P R)
    (b : Relation.ReflTransGen Move Q R) : Same P Q :=
  (along a).trans (along b).symm
abbrev CommonElementaryRefinement := @p179_l20

end
end Kinsey.TopologyOfSurfaces.Chapter08
