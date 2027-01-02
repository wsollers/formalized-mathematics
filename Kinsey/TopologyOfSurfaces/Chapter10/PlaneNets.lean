import Kinsey.TopologyOfSurfaces.Chapter10.FilledNets

/-!
A loop inside a larger loop, joined to it by two arcs. Any two such nets with the
same outer loop correspond under a homeomorphism which fixes the outer loop.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Metric Bornology Complex Topology Function
noncomputable section

/-- The outer loop is `C₁ ∪ C₂`, the inner one is `J₁ ∪ J₂`, and `A`, `B` join them. -/
structure Net (C₁ C₂ A J₁ J₂ B : Set ℂ) (c d a b : ℂ) : Prop where
  c1 : Arc C₁ c d
  c2 : Arc C₂ c d
  cc : C₁ ∩ C₂ ⊆ {c,d}
  ca : Arc A c a
  bd : Arc B b d
  j1 : Arc J₁ a b
  j2 : Arc J₂ a b
  jj : J₁ ∩ J₂ ⊆ {a,b}
  aj : A ∩ (J₁ ∪ J₂) ⊆ {a}
  bj : B ∩ (J₁ ∪ J₂) ⊆ {b}
  ab : Disjoint A B
  ac : A ∩ (C₁ ∪ C₂) ⊆ {c}
  bc : B ∩ (C₁ ∪ C₂) ⊆ {d}
  jc : Disjoint (J₁ ∪ J₂) (C₁ ∪ C₂)
  first : (A ∪ J₁) ∪ B ⊆ inside (C₁ ∪ C₂) ∪ {c,d}
  second : J₂ ⊆ inside (C₂ ∪ ((A ∪ J₁) ∪ B)) ∪ {a,b}

lemma tidy {f : Pair → ℂ} {P Q R : Set Pair} (i : InjOn f P) (j : InjOn f Q) (hP : R ⊆ P)
    (hQ : R ⊆ Q) (h : f '' P ∩ f '' Q ⊆ f '' R) : InjOn f (P ∪ Q) ∧ P ∩ Q ⊆ R := by
  have cross {x y : Pair} (hx : x ∈ P) (hy : y ∈ Q) (e : f x = f y) : x = y := by
    obtain ⟨r,hr,er⟩ := h ⟨⟨x,hx,rfl⟩,⟨y,hy,e.symm⟩⟩
    rw [← i (hP hr) hx er,← j (hQ hr) hy (er.trans e)]
  refine ⟨?_,?_⟩
  · rintro x (hx | hx) y (hy | hy) e
    · exact i hx hy e
    · exact cross hx hy e
    · exact (cross hy hx e.symm).symm
    · exact j hx hy e
  · rintro x ⟨hx,hy⟩
    obtain ⟨r,hr,er⟩ := h ⟨⟨x,hx,rfl⟩,⟨x,hy,rfl⟩⟩
    exact i (hP hr) hx er ▸ hr

/-- The arcs of pairs over one shadow of a net. -/
structure Over (f : Pair → ℂ) (c₁ c₂ α j₁ j₂ β : Set Pair) (c d a b : Pair) : Prop where
  outer : InjOn f (c₁ ∪ c₂)
  path : Arc ((α ∪ j₁) ∪ β) c d
  way : Arc ((α ∪ c₂) ∪ β) a b
  one : Across f c₁ c₂ ((α ∪ j₁) ∪ β) c d
  left : InjOn f (c₁ ∪ ((α ∪ j₁) ∪ β))
  lmeet : c₁ ∩ ((α ∪ j₁) ∪ β) ⊆ {c,d}
  two : Across f j₁ ((α ∪ c₂) ∪ β) j₂ a b
  tile : InjOn f (j₁ ∪ ((α ∪ c₂) ∪ β))
  inner : InjOn f (j₁ ∪ j₂)
  jmeet : j₁ ∩ j₂ ⊆ {a,b}
  right : InjOn f (((α ∪ c₂) ∪ β) ∪ j₂)
  rmeet : ((α ∪ c₂) ∪ β) ∩ j₂ ⊆ {a,b}

lemma Net.over {C₁ C₂ A J₁ J₂ B : Set ℂ} {c' d' a' b' : ℂ} (n : Net C₁ C₂ A J₁ J₂ B c' d' a' b')
    {f : Pair → ℂ} {c₁ c₂ α j₁ j₂ β : Set Pair} {c d a b : Pair}
    (c1 : Arc c₁ c d) (c2 : Arc c₂ c d) (ca : Arc α c a) (bd : Arc β b d) (j1 : Arc j₁ a b)
    (j2 : Arc j₂ a b) (ec : f c = c') (ed : f d = d') (ea : f a = a') (eb : f b = b')
    (s1 : f '' c₁ = C₁) (s2 : f '' c₂ = C₂) (sa : f '' α = A) (sb : f '' β = B)
    (t1 : f '' j₁ = J₁) (t2 : f '' j₂ = J₂) (i1 : InjOn f c₁) (i2 : InjOn f c₂)
    (ia : InjOn f α) (ib : InjOn f β) (k1 : InjOn f j₁) (k2 : InjOn f j₂) :
    Over f c₁ c₂ α j₁ j₂ β c d a b := by
  subst ec ed ea eb s1 s2 sa sb t1 t2
  have two (x y : Pair) : f '' {x,y} = {f x,f y} := image_pair f x y
  have one (x : Pair) : f '' {x} = {f x} := image_singleton
  have cc := tidy (R := {c,d}) i1 i2 (pair_subset c1.left c1.right) (pair_subset c2.left c2.right)
    (by rw [two]; exact n.cc)
  have jj := tidy (R := {a,b}) k1 k2 (pair_subset j1.left j1.right) (pair_subset j2.left j2.right)
    (by rw [two]; exact n.jj)
  have aj1 := tidy (R := {a}) ia k1 (singleton_subset_iff.mpr ca.right)
    (singleton_subset_iff.mpr j1.left)
    (by rw [one]; exact (inter_subset_inter_right _ subset_union_left).trans n.aj)
  have ajb := tidy (R := {b}) aj1.1 ib (singleton_subset_iff.mpr (Or.inr j1.right))
    (singleton_subset_iff.mpr bd.left) (by
      rw [one,image_union,union_inter_distrib_right,n.ab.inter_eq,empty_union,inter_comm]
      exact (inter_subset_inter_right _ subset_union_left).trans n.bj)
  have ac2 := tidy (R := {c}) ia i2 (singleton_subset_iff.mpr ca.left)
    (singleton_subset_iff.mpr c2.left)
    (by rw [one]; exact (inter_subset_inter_right _ subset_union_right).trans n.ac)
  have acb := tidy (R := {d}) ac2.1 ib (singleton_subset_iff.mpr (Or.inr c2.right))
    (singleton_subset_iff.mpr bd.right) (by
      rw [one,image_union,union_inter_distrib_right,n.ab.inter_eq,empty_union,inter_comm]
      exact (inter_subset_inter_right _ subset_union_right).trans n.bc)
  have path : Arc ((α ∪ j₁) ∪ β) c d := (ca.append j1 aj1.2).append bd ajb.2
  have way : Arc ((α ∪ c₂) ∪ β) a b := (ca.symm.append c2 ac2.2).append bd.symm acb.2
  have e1 : f '' ((α ∪ j₁) ∪ β) = (f '' α ∪ f '' j₁) ∪ f '' β := by rw [image_union,image_union]
  have e2 : f '' ((α ∪ c₂) ∪ β) = (f '' α ∪ f '' c₂) ∪ f '' β := by rw [image_union,image_union]
  have lft := tidy (R := {c,d}) i1 ajb.1 (pair_subset c1.left c1.right)
    (pair_subset path.left path.right) (by
      rw [two,e1]
      rintro z ⟨h,(k | k) | k⟩
      · exact Or.inl (n.ac ⟨k,Or.inl h⟩)
      · exact (disjoint_left.mp n.jc (Or.inl k) (Or.inl h)).elim
      · exact Or.inr (n.bc ⟨k,Or.inl h⟩))
  have til := tidy (R := {a,b}) k1 acb.1 (pair_subset j1.left j1.right)
    (pair_subset way.left way.right) (by
      rw [two,e2]
      rintro z ⟨h,(k | k) | k⟩
      · exact Or.inl (n.aj ⟨k,Or.inl h⟩)
      · exact (disjoint_left.mp n.jc (Or.inl h) (Or.inr k)).elim
      · exact Or.inr (n.bj ⟨k,Or.inl h⟩))
  have rgt := tidy (R := {a,b}) acb.1 k2 (pair_subset way.left way.right)
    (pair_subset j2.left j2.right) (by
      rw [two,e2]
      rintro z ⟨(k | k) | k,h⟩
      · exact Or.inl (n.aj ⟨k,Or.inr h⟩)
      · exact (disjoint_left.mp n.jc (Or.inr h) (Or.inr k)).elim
      · exact Or.inr (n.bj ⟨k,Or.inr h⟩))
  refine ⟨cc.1,path,way,⟨c1,c2,path,cc.2,ajb.1,?_⟩,lft.1,lft.2,⟨j1,way,j2,til.2,k2,?_⟩,til.1,jj.1,
    jj.2,rgt.1,rgt.2⟩
  · rw [e1,image_union]; exact n.first
  · have : f '' (j₁ ∪ ((α ∪ c₂) ∪ β)) = f '' c₂ ∪ ((f '' α ∪ f '' j₁) ∪ f '' β) := by
      rw [image_union,e2]
      ext z; simp only [mem_union]; tauto
    rw [this]; exact n.second

/-- Nets with the same outer loop correspond. -/
theorem net_fit {C₁ C₂ A J₁ J₂ B A' J₁' J₂' B' : Set ℂ} {c d a b a' b' : ℂ}
    (n : Net C₁ C₂ A J₁ J₂ B c d a b) (m : Net C₁ C₂ A' J₁' J₂' B' c d a' b') :
    ∃ E : ℂ → ℂ, ContinuousOn E (sheet (C₁ ∪ C₂)) ∧ InjOn E (sheet (C₁ ∪ C₂)) ∧
      E '' sheet (C₁ ∪ C₂) = sheet (C₁ ∪ C₂) ∧ (∀ z ∈ C₁ ∪ C₂, E z = z) ∧
      E '' inside (J₁ ∪ J₂) = inside (J₁' ∪ J₂') := by
  let δ : ℂ → Pair := fun z => (z,z)
  have cδ : Continuous δ := by fun_prop
  have iδ : Injective δ := fun x y e => congrArg Prod.fst e
  have duo : Duo Prod.fst Prod.snd := Or.inl ⟨rfl,rfl⟩
  have f1 (S : Set ℂ) : Prod.fst '' (δ '' S) = S := by rw [image_image]; exact image_id _
  have s1 (S : Set ℂ) : Prod.snd '' (δ '' S) = S := by rw [image_image]; exact image_id _
  have f2 (S : Set ℂ) : InjOn Prod.fst (δ '' S) := by
    rintro _ ⟨x,-,rfl⟩ _ ⟨y,-,rfl⟩ e; exact congrArg δ e
  have s2 (S : Set ℂ) : InjOn Prod.snd (δ '' S) := by
    rintro _ ⟨x,-,rfl⟩ _ ⟨y,-,rfl⟩ e; exact congrArg δ e
  obtain ⟨α,a1,a2,a3,a4,a5⟩ := duo.lift (p := (c,c)) (q := (a,a')) n.ca m.ca
  obtain ⟨β,b1,b2,b3,b4,b5⟩ := duo.lift (p := (b,b')) (q := (d,d)) n.bd m.bd
  obtain ⟨j₁,u1,u2,u3,u4,u5⟩ := duo.lift (p := (a,a')) (q := (b,b')) n.j1 m.j1
  obtain ⟨j₂,v1,v2,v3,v4,v5⟩ := duo.lift (p := (a,a')) (q := (b,b')) n.j2 m.j2
  have c1 : Arc (δ '' C₁) (c,c) (d,d) := n.c1.image cδ iδ.injOn
  have c2 : Arc (δ '' C₂) (c,c) (d,d) := n.c2.image cδ iδ.injOn
  have F := n.over (f := Prod.fst) c1 c2 a1 b1 u1 v1 rfl rfl rfl rfl (f1 _) (f1 _) a2 b2 u2 v2
    (f2 _) (f2 _) a4 b4 u4 v4
  have S := m.over (f := Prod.snd) c1 c2 a1 b1 u1 v1 rfl rfl rfl rfl (s1 _) (s1 _) a3 b3 u3 v3
    (s2 _) (s2 _) a5 b5 u5 v5
  obtain ⟨E₀,h0⟩ := fit_exists (loop_of_arcs u1 v1 F.jmeet) F.inner S.inner
  obtain ⟨E₁,h1⟩ := fit_exists (loop_of_arcs F.way v1 F.rmeet) F.right S.right
  obtain ⟨E₂,h2⟩ := fit_exists (loop_of_arcs c1 F.path F.lmeet) F.left S.left
  obtain ⟨E₃,h3,k3⟩ := Fit.join F.two S.two F.tile S.tile h0 h1
  have swap : j₁ ∪ ((α ∪ δ '' C₂) ∪ β) = δ '' C₂ ∪ ((α ∪ j₁) ∪ β) := by
    ext z; simp only [mem_union]; tauto
  rw [swap] at h3
  obtain ⟨E,h,k⟩ := Fit.join F.one.symm S.one.symm (union_comm _ _ ▸ F.outer)
    (union_comm _ _ ▸ S.outer) h3 h2
  have fo : Prod.fst '' (δ '' C₂ ∪ δ '' C₁) = C₁ ∪ C₂ := by rw [image_union,f1,f1,union_comm]
  have so : Prod.snd '' (δ '' C₂ ∪ δ '' C₁) = C₁ ∪ C₂ := by rw [image_union,s1,s1,union_comm]
  have fj : Prod.fst '' (j₁ ∪ j₂) = J₁ ∪ J₂ := by rw [image_union,u2,v2]
  have sj : Prod.snd '' (j₁ ∪ j₂) = J₁' ∪ J₂' := by rw [image_union,u3,v3]
  refine ⟨E,fo ▸ h.cont,fo ▸ h.inj,?_,fun z hz => ?_,?_⟩
  · have := h.all; rwa [fo,so] at this
  · refine h.edge (z,z) ?_
    exact hz.symm.imp (fun k => ⟨z,k,rfl⟩) fun k => ⟨z,k,rfl⟩
  · have sub : sheet (Prod.fst '' (j₁ ∪ j₂)) ⊆ sheet (Prod.fst '' (δ '' C₂ ∪ ((α ∪ j₁) ∪ β))) := by
      rw [← swap,← F.two.sheets continuous_fst F.tile]
      exact subset_union_left
    have e := h0.deep
    rw [fj,sj] at e
    rw [← e]
    refine image_congr fun z hz => ?_
    have m : z ∈ sheet (Prod.fst '' (j₁ ∪ j₂)) := Or.inl (fj.symm ▸ hz)
    rw [k (sub m),k3 m]

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling
