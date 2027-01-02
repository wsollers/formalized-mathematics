import Kinsey.TopologyOfSurfaces.Chapter11.SphereDegrees

/-! The sphere together with its equatorial disc. Pressing the lower half of
the sphere onto the disc, and pressing the upper half onto it, give two maps of
the sphere whose cycles add up to the cycle of the sphere itself: the disc is
covered twice, in opposite directions. So degrees add when a sphere is cut. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11.Counting
open Chapter02 Chapter06 Chapter07 Chapter08 Octahedra Metric Set
noncomputable section

variable {n : ℕ}

abbrev Vertex (n : ℕ) := Fin (n+1) × Bool

/-- Barycentric coordinates on the sphere with its equatorial disc; `none` is
the centre of the disc. -/
def sheets (n : ℕ) : Set (Option (Vertex n) → ℝ) :=
  {a | (∀ v, 0 ≤ a v) ∧ ∑ v, a v = 1 ∧
    (∀ i, a (some (i,true)) = 0 ∨ a (some (i,false)) = 0) ∧
    (∀ b, a none = 0 ∨ a (some (0,b)) = 0)}

abbrev Sheets (n : ℕ) := ↥(sheets n)

instance : CompactSpace (Sheets n) := by
  rw [← isCompact_iff_compactSpace]
  refine (isCompact_univ_pi fun _ : Option (Vertex n) => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ ?_
  · have a : IsClosed {a : Option (Vertex n) → ℝ | ∀ v, 0 ≤ a v} := by
      rw [show {a : Option (Vertex n) → ℝ | ∀ v, 0 ≤ a v} = ⋂ v, {a | 0 ≤ a v} by ext; simp]
      exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
    have b : IsClosed {a : Option (Vertex n) → ℝ | ∑ v, a v = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have c : IsClosed {a : Option (Vertex n) → ℝ |
        ∀ i, a (some (i,true)) = 0 ∨ a (some (i,false)) = 0} := by
      rw [show {a : Option (Vertex n) → ℝ | ∀ i, a (some (i,true)) = 0 ∨ a (some (i,false)) = 0} =
        ⋂ i, ({a | a (some (i,true)) = 0} ∪ {a | a (some (i,false)) = 0}) by ext; simp]
      exact isClosed_iInter fun v => (isClosed_eq (continuous_apply _) continuous_const).union
        (isClosed_eq (continuous_apply _) continuous_const)
    have d : IsClosed {a : Option (Vertex n) → ℝ | ∀ b, a none = 0 ∨ a (some (0,b)) = 0} := by
      rw [show {a : Option (Vertex n) → ℝ | ∀ b, a none = 0 ∨ a (some (0,b)) = 0} =
        ⋂ b, ({a | a none = 0} ∪ {a | a (some (0,b)) = 0}) by ext; simp]
      exact isClosed_iInter fun v => (isClosed_eq (continuous_apply _) continuous_const).union
        (isClosed_eq (continuous_apply _) continuous_const)
    exact a.inter (b.inter (c.inter d))
  · intro a h v _
    exact ⟨h.1 v,h.2.1 ▸ Finset.single_le_sum (fun w _ => h.1 w) (Finset.mem_univ v)⟩

lemma peak_mem (v : Option (Vertex n)) : (Pi.single v 1 : Option (Vertex n) → ℝ) ∈ sheets n := by
  refine ⟨fun w => ?_,by simp,fun i => ?_,fun b => ?_⟩
  · by_cases h : w = v
    · subst h; simp
    · simp [h]
  · by_cases h : some (i,true) = v
    · right; rw [Pi.single_eq_of_ne]; rintro rfl; simp at h
    · left; exact Pi.single_eq_of_ne h _
  · by_cases h : none = v
    · right; rw [Pi.single_eq_of_ne]; rintro rfl; simp at h
    · left; exact Pi.single_eq_of_ne h _

@[reducible] def sheetFrame (n : ℕ) : Frame (Sheets n) where
  V := Option (Vertex n)
  w a := a.val
  cont v := (continuous_apply v).comp continuous_subtype_val
  inj _ _ h := Subtype.ext h
  nn a := a.2.1
  total a := a.2.2.1
  used v := ⟨⟨_,peak_mem v⟩,by simp⟩
  fill x a nn one sub := by
    refine ⟨⟨a,nn,one,fun i => ?_,fun b => ?_⟩,rfl⟩
    · by_contra! h
      have p := sub _ ((nn _).lt_of_ne' h.1)
      have q := sub _ ((nn _).lt_of_ne' h.2)
      rcases x.2.2.2.1 i with e | e
      · exact p.ne' e
      · exact q.ne' e
    · by_contra! h
      have p := sub _ ((nn _).lt_of_ne' h.1)
      have q := sub _ ((nn _).lt_of_ne' h.2)
      rcases x.2.2.2.2 b with e | e
      · exact p.ne' e
      · exact q.ne' e

/-- Move the vertices of the octahedron to vertices of the sheets. -/
def lay (c : Vertex n → Option (Vertex n)) (x : Sphere n) (u : Option (Vertex n)) : ℝ :=
  ∑ v, if c v = u then share x.val v else 0

lemma share_nonneg (x : Sphere n) (v : Vertex n) : 0 ≤ share x.val v := (octahedron n).nn x v

lemma lay_at {c : Vertex n → Option (Vertex n)} (hc : Function.Injective c) (x : Sphere n)
    (v : Vertex n) : lay c x (c v) = share x.val v := by
  rw [lay,Finset.sum_eq_single v]
  · simp
  · intro w _ h
    exact if_neg fun e => h (hc e)
  · simp

lemma lay_off {c : Vertex n → Option (Vertex n)} (x : Sphere n) {u : Option (Vertex n)}
    (h : ∀ v, c v ≠ u) : lay c x u = 0 :=
  Finset.sum_eq_zero fun v _ => if_neg (h v)

lemma lay_cont (c : Vertex n → Option (Vertex n)) : Continuous (lay c) := by
  refine continuous_pi fun u => continuous_finsetSum _ fun v _ => ?_
  by_cases h : c v = u
  · simpa only [h,if_true] using (octahedron n).cont v
  · simpa only [h,if_false] using continuous_const

lemma lay_nonneg (c : Vertex n → Option (Vertex n)) (x : Sphere n) (u) : 0 ≤ lay c x u :=
  Finset.sum_nonneg fun v _ => by split_ifs; exacts [share_nonneg x v,le_rfl]

lemma lay_total (c : Vertex n → Option (Vertex n)) (x : Sphere n) : ∑ u, lay c x u = 1 := by
  unfold lay
  rw [Finset.sum_comm]
  simpa using share_total (sphere_ne x)

lemma share_apart (x : Sphere n) (i : Fin (n+1)) :
    share x.val (i,true) = 0 ∨ share x.val (i,false) = 0 := by
  by_contra! h
  have p := (share_nonneg x (i,true)).lt_of_ne' h.1
  have q := (share_nonneg x (i,false)).lt_of_ne' h.2
  have f : (i,true) ∈ (octahedron n).support.face x := by
    change (i,true) ∈ (↑((octahedron n).active x) : Set (octahedron n).V)
    rw [Finset.mem_coe,Frame.mem_active]; exact p
  apply face_apart x i f
  change (i,false) ∈ (↑((octahedron n).active x) : Set (octahedron n).V)
  rw [Finset.mem_coe,Frame.mem_active]; exact q

/-- `press b` keeps the half of the sphere on side `b` and sends the opposite
pole to the centre of the disc. -/
def press (b : Bool) (v : Vertex n) : Option (Vertex n) := if v = (0,!b) then none else some v

lemma press_inj (b : Bool) : Function.Injective (press (n := n) b) := by
  intro v w h
  unfold press at h
  split_ifs at h with p q q
  · exact p.trans q.symm
  · exact Option.some_injective _ h

lemma press_mem (b : Bool) (x : Sphere n) : lay (press b) x ∈ sheets n := by
  have away : lay (press b) x (some (0,!b)) = 0 := lay_off x fun v => by
    unfold press
    split_ifs with h
    · simp
    · simpa using h
  refine ⟨lay_nonneg _ x,lay_total _ x,fun i => ?_,fun d => ?_⟩
  · have get (d : Bool) : lay (press b) x (some (i,d)) = 0 ∨
        lay (press b) x (some (i,d)) = share x.val (i,d) := by
      by_cases h : (i,d) = ((0,!b) : Vertex n)
      · left; rw [h]; exact away
      · right
        have e : press b (i,d) = some (i,d) := if_neg h
        rw [← e]; exact lay_at (press_inj b) x _
    rcases share_apart x i with h | h
    · left; rcases get true with k | k
      · exact k
      · exact k.trans h
    · right; rcases get false with k | k
      · exact k
      · exact k.trans h
  · by_cases h : d = !b
    · right; rw [h]; exact away
    · have hd : d = b := by cases d <;> cases b <;> simp_all
      subst hd
      have e : press d ((0,d) : Vertex n) = some (0,d) := if_neg (by simp)
      have f : press d ((0,!d) : Vertex n) = none := if_pos rfl
      rw [← e,← f,lay_at (press_inj d),lay_at (press_inj d)]
      cases d
      · exact share_apart x 0
      · exact (share_apart x 0).symm

lemma keep_mem (x : Sphere n) : lay some x ∈ sheets n := by
  refine ⟨lay_nonneg _ x,lay_total _ x,fun i => ?_,fun _ => .inl (lay_off x fun v => by simp)⟩
  rw [lay_at (Option.some_injective _),lay_at (Option.some_injective _)]
  exact share_apart x i

def half (b : Bool) : C(Sphere n,Sheets n) := ⟨fun x => ⟨_,press_mem b x⟩,(lay_cont _).subtype_mk _⟩
def whole : C(Sphere n,Sheets n) := ⟨fun x => ⟨_,keep_mem x⟩,(lay_cont _).subtype_mk _⟩

lemma lay_approx {c : Vertex n → Option (Vertex n)} {f : C(Sphere n,Sheets n)}
    (h : ∀ x, (f x).val = lay c x) : Approx (octahedron n) (sheetFrame n) f 0 c := by
  refine p184_l22 f.continuous fun v => ?_
  rintro _ ⟨x,hx,rfl⟩
  have p : 0 < share x.val v := ((octahedron n).mem_active x v).mp (Finset.mem_coe.mp hx)
  change c v ∈ (↑((sheetFrame n).active (f x)) : Set (sheetFrame n).V)
  rw [Finset.mem_coe,Frame.mem_active]
  change 0 < (f x).val (c v)
  rw [h]
  refine p.trans_le ?_
  have := Finset.single_le_sum (f := fun w => if c w = c v then share x.val w else 0)
    (fun w _ => by split_ifs; exacts [share_nonneg x w,le_rfl]) (Finset.mem_univ v)
  rwa [if_pos rfl] at this

lemma push_cone' {V W : Type} (f : V → W) (v : V) (z : Alternating V) :
    push f (cone v z) = cone (f v) (push f z) := by
  have e : (push f).comp (cone v) = (cone (f v)).comp (push f) := by
    apply alternating_ext
    intro t
    simp only [LinearMap.comp_apply,coneWord,pushWord,List.map_cons]
  exact LinearMap.congr_fun e z

lemma push_shell {W : Type} {ι : Type} {f g : ι × Bool → W} {l : List ι}
    (h : ∀ i ∈ l, ∀ b, f (i,b) = g (i,b)) : push f (shell l) = push g (shell l) := by
  induction l with
  | nil => simp only [shell,pushWord,List.map_nil]
  | cons i l ih =>
    have e := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [shell,map_sub,push_cone']
    rw [e,h i List.mem_cons_self,h i List.mem_cons_self]

lemma shells_add (m : ℕ) :
    push (press (n := m) true) (shell (allAxes m)) + push (press false) (shell (allAxes m)) =
      push some (shell (allAxes m)) := by
  have e : allAxes m = 0 :: (List.finRange m).map Fin.succ := List.finRange_succ
  have same (b : Bool) : push (press (n := m) b) (shell ((List.finRange m).map Fin.succ)) =
      push some (shell ((List.finRange m).map Fin.succ)) := by
    refine push_shell fun i hi d => ?_
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact if_neg fun h => Fin.succ_ne_zero j (congrArg Prod.fst h)
  rw [e]
  simp only [shell,map_sub,push_cone']
  rw [same true,same false]
  have a : press (n := m) true (0,true) = some (0,true) := if_neg (by simp)
  have b : press (n := m) true (0,false) = none := if_pos rfl
  have c : press (n := m) false (0,true) = none := if_pos rfl
  have d : press (n := m) false (0,false) = some (0,false) := if_neg (by simp)
  rw [a,b,c,d]
  abel

theorem classes_add (m : ℕ) :
    induced (octahedron (m+1)) (sheetFrame (m+1)) (half true).continuous (m+1) (topClass m) +
      induced (octahedron (m+1)) (sheetFrame (m+1)) (half false).continuous (m+1) (topClass m) =
    induced (octahedron (m+1)) (sheetFrame (m+1)) whole.continuous (m+1) (topClass m) := by
  have p : Approx (octahedron (m+1)) (sheetFrame (m+1)) (half true) 0 (press true) :=
    lay_approx fun _ => rfl
  have q : Approx (octahedron (m+1)) (sheetFrame (m+1)) (half false) 0 (press false) :=
    lay_approx fun _ => rfl
  have r : Approx (octahedron (m+1)) (sheetFrame (m+1)) whole 0 some := lay_approx fun _ => rfl
  rw [via p,via q,via r]
  let W := (simplices (sheetFrame (m+1)).support).window (m+1)
  change cls W ((simplicialArrow p.2.1 (m+1)).cycles (topCycle m)) +
    cls W ((simplicialArrow q.2.1 (m+1)).cycles (topCycle m)) =
    cls W ((simplicialArrow r.2.1 (m+1)).cycles (topCycle m))
  have e : (simplicialArrow p.2.1 (m+1)).cycles (topCycle m) +
      (simplicialArrow q.2.1 (m+1)).cycles (topCycle m) =
      (simplicialArrow r.2.1 (m+1)).cycles (topCycle m) :=
    Subtype.ext (Subtype.ext (shells_add (m+1)))
  rw [← e]
  exact (map_add (relations W.d W.b).mkQ _ _).symm

lemma degree_through {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (K : Frame (Sphere n))
    (L : Frame Y) (e : Reading K) (g : C(Y,Sphere n)) (f : C(Sphere n,Y)) :
    complexDegree K e (g.comp f) =
      e (induced L K g.continuous n (induced K L f.continuous n (e.symm 1))) := by
  have h := LinearMap.congr_fun (corollary_8_20 K L K f.continuous g.continuous n) (e.symm 1)
  exact congrArg e h

/-- Degrees add when the sphere is cut along its equatorial disc. -/
theorem degrees_add {m : ℕ} (K : Frame (Sphere (m+1))) (e : Reading K)
    (g : C(Sheets (m+1),Sphere (m+1))) :
    complexDegree K e (g.comp whole) =
      complexDegree K e (g.comp (half true)) + complexDegree K e (g.comp (half false)) := by
  rw [complexDegree_any K (octahedron (m+1)) e (topCount m).symm,
    complexDegree_any K (octahedron (m+1)) e (topCount m).symm,
    complexDegree_any K (octahedron (m+1)) e (topCount m).symm]
  have one : (topCount m).symm.symm 1 = topClass m := one_smul ℤ (topClass m)
  let K' := octahedron (m+1)
  let L := sheetFrame (m+1)
  let a := induced L K' g.continuous (m+1)
  have h (f : C(Sphere (m+1),Sheets (m+1))) : complexDegree K' (topCount m).symm (g.comp f) =
      (topCount m).symm (a (induced K' L f.continuous (m+1) (topClass m))) :=
    (degree_through K' L (topCount m).symm g f).trans
      (congrArg (fun z => (topCount m).symm (a (induced K' L f.continuous (m+1) z))) one)
  refine (h whole).trans (Eq.trans ?_ (congrArg₂ (· + ·) (h (half true)) (h (half false))).symm)
  have k := congrArg (fun z => (topCount m).symm (a z)) (classes_add m)
  refine k.symm.trans ?_
  exact (congrArg (topCount m).symm (map_add a _ _)).trans (map_add (topCount m).symm _ _)

end
end Kinsey.TopologyOfSurfaces.Chapter11.Counting
