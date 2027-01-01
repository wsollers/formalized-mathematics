import Laures.ABasicCourseInTopology.Chapter07.Link

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open ContinuousMap Set
open scoped unitInterval

namespace Bridge
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y)
variable {T : Type*} [TopologicalSpace T]

/-- A homotopy on a link may be given separately on the two ends and on the interval. -/
lemma slide (f g : C(Link x y,T)) (l : C(I × X,T)) (r : C(I × Y,T)) (e : C(I × I,T))
    (h : ∀ t, l (t,x) = e (t,0)) (k : ∀ t, r (t,y) = e (t,1))
    (l0 : ∀ a, l (0,a) = f (left x y a)) (r0 : ∀ b, r (0,b) = f (right x y b))
    (e0 : ∀ s, e (0,s) = f (edge x y s)) (l1 : ∀ a, l (1,a) = g (left x y a))
    (r1 : ∀ b, r (1,b) = g (right x y b)) (e1 : ∀ s, e (1,s) = g (edge x y s)) :
    f.Homotopic g := by
  let F : C(Link x y,C(I,T)) := desc x y (l.comp .prodSwap).curry (r.comp .prodSwap).curry
    (e.comp .prodSwap).curry (ContinuousMap.ext h) (ContinuousMap.ext k)
  exact ⟨⟨⟨fun z => F z.2 z.1,by fun_prop⟩,
    casesLink x y (fun z => F z 0 = f z) l0 r0 e0,casesLink x y (fun z => F z 1 = g z) l1 r1 e1⟩⟩

/-- The linking interval as a path. -/
def bar : Path (left x y x) (right x y y) := ⟨edge x y,(start x y).symm,(finish x y).symm⟩

def glue (l : C(X,T)) (r : C(Y,T)) (P : Path (l x) (r y)) : C(Link x y,T) :=
  desc x y l r P.toContinuousMap P.source.symm P.target.symm

variable {x y}
lemma glue_rel {l : C(X,T)} {r : C(Y,T)} {P Q : Path (l x) (r y)} (h : P.Homotopic Q) :
    (glue x y l r P).Homotopic (glue x y l r Q) := by
  obtain ⟨H⟩ := h
  exact slide x y _ _ (l.comp .snd) (r.comp .snd) H.toContinuousMap
    (fun t => (H.source t).symm) (fun t => (H.target t).symm) (fun _ => rfl) (fun _ => rfl)
    (fun s => H.apply_zero s) (fun _ => rfl) (fun _ => rfl) fun s => H.apply_one s

def late (t s : I) : I := ⟨t/2 + s*(1-t/2),by
  have h : (0:ℝ) ≤ 1-t/2 := by linarith [t.2.2]
  constructor
  · have := mul_nonneg s.2.1 h
    linarith [t.2.1]
  · have := mul_le_mul_of_nonneg_right s.2.2 h
    linarith⟩

lemma glue_slide {l l' : C(X,T)} {r : C(Y,T)} (H : Homotopy l l') (P : Path (l' x) (r y)) :
    (glue x y l r ((H.evalAt x).trans P)).Homotopic (glue x y l' r P) := by
  let Q := (H.evalAt x).trans P
  have c : Continuous fun z : I × I => late z.1 z.2 := by unfold late; fun_prop
  refine slide x y _ _ H.toContinuousMap (r.comp .snd) ⟨fun z => Q (late z.1 z.2),Q.continuous.comp c⟩
    (fun t => ?_) (fun t => ?_) (fun a => H.apply_zero a) (fun _ => rfl) (fun s => ?_)
    (fun a => H.apply_one a) (fun _ => rfl) fun s => ?_
  · change H (t,x) = Q (late t 0)
    have b : ((late t 0 : I) : ℝ) ≤ 1/2 := by
      change (t:ℝ)/2 + 0*(1-t/2) ≤ 1/2
      linarith [t.2.2]
    rw [Path.trans_apply,dif_pos b]
    change H (t,x) = H (_,x)
    congr 2
    exact Subtype.ext (show (t:ℝ) = 2*(t/2 + 0*(1-t/2)) by ring)
  · change r y = Q (late t 1)
    have : late t 1 = 1 := Subtype.ext (show (t:ℝ)/2 + 1*(1-t/2) = 1 by ring)
    rw [this,Q.target]
  · change Q (late 0 s) = Q s
    congr 1
    exact Subtype.ext (show (0:ℝ)/2 + s*(1-0/2) = s by ring)
  · change Q (late 1 s) = P s
    by_cases b : ((late 1 s : I) : ℝ) ≤ 1/2
    · have hs : s = 0 := Subtype.ext (by
        change (1:ℝ)/2 + s*(1-1/2) ≤ 1/2 at b
        change (s:ℝ) = 0
        linarith [s.2.1])
      subst hs
      rw [P.source,Path.trans_apply,dif_pos b]
      change H (_,x) = l' x
      rw [← H.apply_one x]
      congr 2
      exact Subtype.ext (show 2*((1:ℝ)/2 + 0*(1-1/2)) = 1 by norm_num)
    · rw [Path.trans_apply,dif_neg b]
      congr 1
      exact Subtype.ext (show 2*((1:ℝ)/2 + s*(1-1/2))-1 = s by ring)

variable {X' : Type*} [TopologicalSpace X']
/-- Extend a map of the left end over the link, moving its mark along a path. -/
def carry (y : Y) (φ : C(X,X')) {x' : X'} (γ : Path (φ x) x') : C(Link x y,Link x' y) :=
  glue x y ((left x' y).comp φ) (right x' y) ((γ.map (left x' y).continuous).trans (bar x' y))

lemma cancel {a b c d : T} (p : Path a b) (q : Path a c) (r : Path c d) :
    (p.trans ((p.symm.trans q).trans r)).Homotopic (q.trans r) := by
  apply Path.Homotopic.Quotient.eq.mp
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm]
  rw [← Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]

lemma carry_back (φ : C(X,X')) (ψ : C(X',X)) (H : (ψ.comp φ).Homotopic (.id X)) {x' : X'}
    (γ : Path (φ x) x') : ∃ δ : Path (ψ x') x,
      ((carry y ψ δ).comp (carry y φ γ)).Homotopic (.id (Link x y)) := by
  obtain ⟨H⟩ := H
  let γ' : Path (ψ (φ x)) (ψ x') := γ.map ψ.continuous
  let α : Path (ψ (φ x)) x := H.evalAt x
  let δ : Path (ψ x') x := γ'.symm.trans α
  have cl := (left x y).continuous
  let l : C(X,Link x y) := (left x y).comp (ψ.comp φ)
  let P : Path (l x) (right x y y) := (γ'.map cl).trans ((δ.map cl).trans (bar x y))
  have same : (carry y ψ δ).comp (carry y φ γ) = glue x y l (right x y) P := by
    have e : ((γ.map (left x' y).continuous).trans (bar x' y)).map (carry y ψ δ).continuous = P :=
      (Path.map_trans _ _ _).trans rfl
    refine ContinuousMap.ext (casesLink x y _ (fun _ => rfl) (fun _ => rfl) fun s => ?_)
    exact congrArg (fun p : Path (l x) (right x y y) => p s) e
  have rel : P.Homotopic ((α.map cl).trans (bar x y)) := by
    have dm : δ.map cl = (γ'.map cl).symm.trans (α.map cl) := Path.map_trans _ _ _
    change ((γ'.map cl).trans ((δ.map cl).trans (bar x y))).Homotopic _
    rw [dm]
    exact cancel _ _ _
  let K : Homotopy l ((left x y).comp (.id X)) := (Homotopy.refl (left x y)).comp H
  have last : glue x y ((left x y).comp (.id X)) (right x y) (bar x y) = .id _ :=
    ContinuousMap.ext (casesLink x y _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
  refine ⟨δ,?_⟩
  rw [same,← last]
  exact (glue_rel rel).trans (glue_slide K (bar x y))

/-- A homotopy equivalence of the left end extends over the link, for any mark it can reach. -/
lemma leftCongr (E : X ≃ₕ X') {x' : X'} (h : _root_.Joined (E x) x') (y : Y) :
    Nonempty (Link x y ≃ₕ Link x' y) := by
  let γ : Path (E.toFun x) x' := h.somePath
  obtain ⟨δ,a⟩ := carry_back (y := y) E.toFun E.invFun E.left_inv γ
  obtain ⟨ε,b⟩ := carry_back (y := y) E.invFun E.toFun E.right_inv δ
  let F := carry y E.toFun γ
  let G := carry y E.invFun δ
  let F' := carry y E.toFun ε
  have same : F.Homotopic F' := by
    have s1 : (F'.comp (G.comp F)).Homotopic (F'.comp (.id _)) := .comp (.refl F') a
    have s2 : ((F'.comp G).comp F).Homotopic ((ContinuousMap.id _).comp F) := .comp b (.refl F)
    exact (s2.symm.trans s1)
  exact ⟨⟨F,G,a,(Homotopic.comp same (.refl G)).trans b⟩⟩

variable (x y) in
def mirror : Link x y ≃ₜ Link y x :=
  ⟨⟨flipMap x y,flipMap y x,flip_twice x y,flip_twice y x⟩,(flipMap x y).continuous,(flipMap y x).continuous⟩

variable {Y' : Type*} [TopologicalSpace Y']
/-- Links are invariant under homotopy equivalences of the ends, whatever marks are chosen. -/
theorem congr (E : X ≃ₕ X') (F : Y ≃ₕ Y') (x : X) (y : Y) {x' : X'} {y' : Y'}
    (h : _root_.Joined (E x) x') (k : _root_.Joined (F y) y') :
    Nonempty (Link x y ≃ₕ Link x' y') := by
  obtain ⟨A⟩ := leftCongr E h y
  obtain ⟨B⟩ := leftCongr F k x'
  exact ⟨((A.trans (mirror x' y).toHomotopyEquiv).trans B).trans (mirror y' x').toHomotopyEquiv⟩

end Bridge
end Laures.ABasicCourseInTopology.Chapter07
