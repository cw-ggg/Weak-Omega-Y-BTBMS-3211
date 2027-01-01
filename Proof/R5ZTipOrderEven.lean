import R5ZTipOrderLex

namespace R5ZTipOrder
open R5ZTipCompress (Frame filters)
open R5ZTipStruct (Packet)
variable {X A : Type} [LinearOrder X]

/-- 一侧的骨架、许可填充值和正整数占位。 -/
structure Side (X : Type) where
  F : Frame X
  valid : X → Prop
  pos : X → Prop
  num : ℕ → X

def Fits (S : Side X) (b : X) (n : ℕ) :=
  ∃ h, S.valid h ∧ S.F.body h = b ∧ (S.F.values h).length = n

def Put (S : Side X) (b : X) (xs : List X) (h : X) :=
  S.F.install b xs = some h ∧ S.valid h ∧ S.F.body h = b ∧ S.F.values h = xs

structure Sound (S : Side X) [LinearOrder X] : Prop where
  pos : ∀ n, S.pos (S.num n)
  strict : StrictMono S.num
  mount : ∀ {b xs}, Fits S b xs.length → All S.pos xs → ∃ h, Put S b xs h
  order : ∀ {R : X → X → Prop} {a b x y : X},
    (∀ ⦃u v w z⦄, R u v → R w z → (u < w ↔ v < z)) →
    S.valid a → S.valid b → S.valid x → S.valid y →
    S.F.body a = S.F.body x → S.F.body b = S.F.body y →
    List.Forall₂ R (S.F.values a) (S.F.values x) →
    List.Forall₂ R (S.F.values b) (S.F.values y) → (a < b ↔ x < y)

open Classical in
noncomputable def index (r : A → A → Prop) (l : List A) (x : A) :=
  (l.dedup.filter fun y => decide (r y x)).length

variable {r : A → A → Prop} {p : A → Prop} {l : List A}

theorem index_lt (o : Line p r) (a : All p l) {x y : A} (u : x ∈ l) (v : y ∈ l) :
    index r l x < index r l y ↔ r x y := by
  classical
  have h : ∀ i ∈ l, ∀ j ∈ l, r i j → index r l i < index r l j := by
    intro i m j n e
    apply (filters (fun z => decide (r z i)) (fun z => decide (r z j)) l.dedup ?_).2
    · exact ⟨i,List.mem_dedup.mpr m,by simp [o.ir (a _ m)],by simpa⟩
    intro z g t
    exact decide_eq_true (o.tr (a _ (List.mem_dedup.mp g)) (a _ m) (a _ n) (of_decide_eq_true t) e)
  refine ⟨fun e => ?_,h _ u _ v⟩
  rcases o.tri (a _ u) (a _ v) with f|rfl|f
  · exact f
  · exact (lt_irrefl _ e).elim
  exact (e.not_gt (h _ v _ u f)).elim

variable {S : Side X} {b c x y : X} {w v : List A} {f g : A → X}

def Even (S : Side X) (r : A → A → Prop) (b c : X) (w v : List A) :=
  let f := S.num ∘ index r (w ++ v)
  ∃ x y, S.F.install b (w.map f) = some x ∧ S.F.install c (v.map f) = some y ∧ x < y

def Prices (S : Side X) (r : A → A → Prop) (l : List A) (f : A → X) :=
  (∀ i ∈ l, S.pos (f i)) ∧ ∀ i ∈ l, ∀ j ∈ l, (r i j ↔ f i < f j)

theorem Sound.prices (k : Sound S) (o : Line p r) (a : All p l) :
    Prices S r l (S.num ∘ index r l) :=
  ⟨fun _ _ => k.pos _,fun _ u _ v => by rw [Function.comp_apply,Function.comp_apply,
    k.strict.lt_iff_lt,index_lt o a u v]⟩

theorem Sound.build (k : Sound S) (a : Prices S r l f) (m : w ⊆ l) (h : Fits S b w.length) :
    ∃ x, Put S b (w.map f) x := by
  apply k.mount (by simpa only [List.length_map] using h)
  rintro _ z
  obtain ⟨i,u,rfl⟩ := List.mem_map.mp z
  exact a.1 _ (m u)

theorem Sound.even (k : Sound S) (o : Line p r) (a : All p (w ++ v))
    (t : Prices S r (w ++ v) f) (h : Put S b (w.map f) x) (j : Put S c (v.map f) y) :
    Same (fun u z : X × List A => Even S r u.1 z.1 u.2 z.2) (· < ·) (b,w) (c,v) x y := by
  let g := S.num ∘ index r (w ++ v)
  have d : Prices S r (w ++ v) g := k.prices o a
  obtain ⟨u,e⟩ := k.build d (List.subset_append_left (l₁:=w) (l₂:=v))
    ⟨x,h.2.1,h.2.2.1,by rw [h.2.2.2,List.length_map]⟩
  obtain ⟨z,q⟩ := k.build d (List.subset_append_right (l₁:=w) (l₂:=v))
    ⟨y,j.2.1,j.2.2.1,by rw [j.2.2.2,List.length_map]⟩
  constructor
  · change (∃ i j, S.F.install b (w.map g) = some i ∧ S.F.install c (v.map g) = some j ∧ i < j) ↔ _
    rw [e.1,q.1]
    simp only [Option.some.injEq,exists_eq_left',exists_and_left]
    let R := fun i j => ∃ s ∈ w ++ v, g s = i ∧ f s = j
    have pairs (l : List A) (m : l ⊆ w ++ v) : List.Forall₂ R (l.map g) (l.map f) := by
      induction l with
      | nil => exact .nil
      | cons i l ih =>
        exact .cons ⟨_,m (.head _),rfl,rfl⟩ (ih (fun _ r => m (.tail _ r)))
    apply k.order (R:=R) _ e.2.1 q.2.1 h.2.1 j.2.1 (e.2.2.1.trans h.2.2.1.symm)
      (q.2.2.1.trans j.2.2.1.symm)
    · rw [e.2.2.2,h.2.2.2];exact pairs _ (List.subset_append_left _ _)
    · rw [q.2.2.2,j.2.2.2];exact pairs _ (List.subset_append_right _ _)
    rintro _ _ _ _ ⟨i,m,rfl,rfl⟩ ⟨s,n,rfl,rfl⟩
    exact (d.2 _ m _ n).symm.trans (t.2 _ m _ n)
  constructor
  · intro E;obtain ⟨rfl,rfl⟩ := Prod.mk.inj E;exact Option.some.inj (h.1.symm.trans j.1)
  rintro rfl
  have eq := h.2.2.2.symm.trans j.2.2.2
  refine Prod.ext (h.2.2.1.symm.trans j.2.2.1) ?_
  change w = v
  apply List.ext_getElem (by simpa using congrArg List.length eq)
  intro i u z
  have m := List.mem_append_left v (List.getElem_mem u)
  have n := List.mem_append_right w (List.getElem_mem z)
  have E : f w[i] = f v[i] := by simpa [List.getElem?_eq_getElem u,List.getElem?_eq_getElem z] using congrArg (fun l => l[i]?) eq
  rcases o.tri (a _ m) (a _ n) with l|l|l
  · exact (((t.2 _ m _ n).mp l).ne E).elim
  · exact l
  exact (((t.2 _ n _ m).mp l).ne E.symm).elim

theorem Sound.line (k : Sound S) (o : Line p r) :
    Line (fun u : X × List A => Fits S u.1 u.2.length ∧ All p u.2)
      (fun u z => Even S r u.1 z.1 u.2 z.2) := by
  let T := fun u : X × List A => Fits S u.1 u.2.length ∧ All p u.2
  let R := fun u z : X × List A => Even S r u.1 z.1 u.2 z.2
  have triple (i j l) (a : T i) (b : T j) (c : T l) :
      ∃ x y z : X, Same R (· < ·) i j x y ∧ Same R (· < ·) j i y x ∧
        Same R (· < ·) j l y z ∧ Same R (· < ·) i l x z := by
    let L := i.2 ++ j.2 ++ l.2
    have u : i.2 ⊆ L := List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)
    have v : j.2 ⊆ L := List.Subset.trans (List.subset_append_right _ _) (List.subset_append_left _ _)
    have w : l.2 ⊆ L := List.subset_append_right _ _
    have A : All p L := List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨a.2,b.2⟩,c.2⟩
    have d := k.prices o A
    have sub (xs : List _) (h : xs ⊆ L) : Prices S r xs (S.num ∘ index r L) :=
      ⟨fun _ m => d.1 _ (h m),fun _ m _ n => d.2 _ (h m) _ (h n)⟩
    obtain ⟨x,e⟩ := k.build d u a.1
    obtain ⟨y,f⟩ := k.build d v b.1
    obtain ⟨z,g⟩ := k.build d w c.1
    exact ⟨x,y,z,k.even o (List.forall_mem_append.mpr ⟨a.2,b.2⟩) (sub _ (List.append_subset.mpr ⟨u,v⟩)) e f,
      k.even o (List.forall_mem_append.mpr ⟨b.2,a.2⟩) (sub _ (List.append_subset.mpr ⟨v,u⟩)) f e,
      k.even o (List.forall_mem_append.mpr ⟨b.2,c.2⟩) (sub _ (List.append_subset.mpr ⟨v,w⟩)) f g,
      k.even o (List.forall_mem_append.mpr ⟨a.2,c.2⟩) (sub _ (List.append_subset.mpr ⟨u,w⟩)) e g⟩
  change Line T R
  constructor
  · intro i a h
    obtain ⟨_,_,_,e,_⟩ := triple _ _ _ a a a
    exact (e.1.mp h).ne (e.2.mp rfl)
  · intro i j a b
    obtain ⟨_,_,_,e,f,_⟩ := triple _ _ _ a b a
    rw [e.1,e.2,f.1];exact lt_trichotomy _ _
  intro i j l a b c
  obtain ⟨_,_,_,e,_,f,g⟩ := triple _ _ _ a b c
  rw [e.1,f.1,g.1];exact lt_trans
end R5ZTipOrder
