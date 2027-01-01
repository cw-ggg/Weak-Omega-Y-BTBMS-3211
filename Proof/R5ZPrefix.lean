import R5ZRequests
/-! §11.5 取已配图的并。图的每一对都由两个有界求值的实际结果见证。 -/
set_option autoImplicit false
namespace R5Z.Joint
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]

structure System (X Y : Type) [LinearOrder X] [LinearOrder Y] where
  A : Side X
  B : Side Y
  forward : Program X Y
  backward : Program Y X
  tag : X → Y → Prop
  align : X → Y → X → Y → Prop

abbrev Graph (X Y : Type) := X → Y → Prop

def left (P : Graph X Y) (x : X) := ∃ y, P x y
def right (P : Graph X Y) (y : Y) := ∃ x, P x y

variable (S : System X Y)

structure Pair (x : X) (y : Y) : Prop where
  a : S.A.legal x
  b : S.B.legal y
  f : S.forward.Runs x y
  g : S.backward.Runs y x
  tag : S.tag x y

structure Segment (P : Graph X Y) : Prop where
  realized : ∀ {x y}, P x y → Pair S x y
  lowerA : ∀ {x y u}, P x y → S.A.legal u → u < x → left P u
  lowerB : ∀ {x y v}, P x y → S.B.legal v → v < y → right P v
  order : ∀ {x y u v}, P x y → P u v → (x < u ↔ y < v)
  compatible : ∀ {x y u v}, P x y → P u v → S.align x y u v

/-- 极限处直接取所有确由两个程序实现的相容初段之并。 -/
def paired (x : X) (y : Y) := ∃ P, Segment S P ∧ P x y

variable {S} {P Q : Graph X Y} {x u : X} {y v : Y}

theorem Segment.retains (p : Segment S P) (q : Segment S Q) (a : P x y) (b : Q u v)
    (le : x ≤ u) : Q x y := by
  obtain ⟨w,c⟩ : left Q x := by
    rcases le.eq_or_lt with e|d
    · subst x;exact ⟨_,b⟩
    exact q.lowerA b (p.realized a).a d
  obtain rfl := S.forward.unique (p.realized a).f (q.realized c).f
  exact c

theorem paired_joint (a : paired S x y) (b : paired S u v) :
    ∃ P, Segment S P ∧ P x y ∧ P u v := by
  obtain ⟨P,h,p⟩ := a
  obtain ⟨Q,k,q⟩ := b
  rcases le_total x u with e|e
  · exact ⟨Q,k,h.retains k p q e,q⟩
  exact ⟨P,h,p,k.retains h q p e⟩

theorem maximal (S : System X Y) : Segment S (paired S) where
  realized := by rintro _ _ ⟨_,h,m⟩;exact h.realized m
  lowerA := by
    rintro _ _ _ ⟨P,h,m⟩ a l
    obtain ⟨y,w⟩ := h.lowerA m a l
    exact ⟨y,P,h,w⟩
  lowerB := by
    rintro _ _ _ ⟨P,h,m⟩ a l
    obtain ⟨x,w⟩ := h.lowerB m a l
    exact ⟨x,P,h,w⟩
  order := by
    intro _ _ _ _ a b
    obtain ⟨_,h,p,q⟩ := paired_joint a b
    exact h.order p q
  compatible := by
    intro _ _ _ _ a b
    obtain ⟨_,h,p,q⟩ := paired_joint a b
    exact h.compatible p q

structure Fresh (D : Side X) (old : X → Prop) (t : X) : Prop where
  valid : D.legal t
  new : ¬ old t
  previous : ∀ u, D.legal u → u < t → old u

theorem fresh_of_missing {D : Side X} {old : X → Prop} (h : D.legal x) (a : ¬ old x) :
    ∃ t, Fresh D old t := by
  obtain ⟨t,b,p⟩ := D.wf.has_min {u | ¬ old u.val} ⟨⟨x,h⟩,a⟩
  refine ⟨_,t.property,b,fun u k d => ?_⟩
  exact Classical.byContradiction fun n => p ⟨u,k⟩ n d

theorem Fresh.ltA (a : Fresh S.A (left P) x) (p : Segment S P) (b : P u v) : u < x := by
  rcases lt_trichotomy u x with d|rfl|d
  · exact d
  · exact (a.new ⟨_,b⟩).elim
  exact (a.new (p.lowerA b a.valid d)).elim

theorem Fresh.ltB (a : Fresh S.B (right P) y) (p : Segment S P) (b : P u v) : v < y := by
  rcases lt_trichotomy v y with d|rfl|d
  · exact d
  · exact (a.new ⟨_,b⟩).elim
  exact (a.new (p.lowerB b a.valid d)).elim

structure Extends (S : System X Y) (P : Graph X Y) (x : X) (y : Y) : Prop where
  tag : S.tag x y
  same : S.align x y x y
  previous : ∀ {u v}, P u v → S.align x y u v ∧ S.align u v x y

theorem Segment.push (p : Segment S P) (a : Fresh S.A (left P) x) (b : Fresh S.B (right P) y)
    (f : S.forward.Runs x y) (g : S.backward.Runs y x) (e : Extends S P x y) :
    Segment S (fun u v => P u v ∨ (u = x ∧ v = y)) where
  realized := by
    rintro _ _ (w|⟨rfl,rfl⟩)
    · exact p.realized w
    exact ⟨a.valid,b.valid,f,g,e.tag⟩
  lowerA := by
    rintro _ _ _ (w|⟨rfl,rfl⟩) h l
    · obtain ⟨_,k⟩ := p.lowerA w h l; exact ⟨_,.inl k⟩
    obtain ⟨_,k⟩ := a.previous _ h l;exact ⟨_,.inl k⟩
  lowerB := by
    rintro _ _ _ (w|⟨rfl,rfl⟩) h l
    · obtain ⟨_,k⟩ := p.lowerB w h l;exact ⟨_,.inl k⟩
    obtain ⟨_,k⟩ := b.previous _ h l;exact ⟨_,.inl k⟩
  order := by
    rintro _ _ _ _ (w|⟨rfl,rfl⟩) (r|⟨rfl,rfl⟩)
    · exact p.order w r
    · exact iff_of_true (a.ltA p w) (b.ltB p w)
    · exact iff_of_false (a.ltA p r).not_gt (b.ltB p r).not_gt
    simp
  compatible := by
    rintro _ _ _ _ (w|⟨rfl,rfl⟩) (r|⟨rfl,rfl⟩)
    · exact p.compatible w r
    · exact (e.previous w).2
    · exact (e.previous r).1
    exact e.same

end R5Z.Joint
