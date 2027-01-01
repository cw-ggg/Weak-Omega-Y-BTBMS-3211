import R5ZTipOrderTable

namespace R5ZTipOrder
open R5ZTipStruct
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {G : X → Z → Prop}

structure Graph (X Z : Type) where
  tip : Tip X → Tip Z → Prop
  tree : Tree X → Tree Z → Prop
  packet : Packet X → Packet Z → Prop

def Cost (R : Graph X Z) (x : ℕ × Packet X) (y : ℕ × Packet Z) := x.1 = y.1 ∧ R.packet x.2 y.2

inductive Head (A : Book X) (B : Book Z) (G : X → Z → Prop) (R : Graph X Z) :
    Tip X → Tip Z → Prop where
  | dual : Head A B G R .dual .dual
  | odd {c d u v} (i : ℕ) (f : List.Forall₂ (Cost R) c d) (h : List.Forall₂ R.tree u v) :
      Head A B G R (.odd i c u) (.odd i d v)
  | even {m x w y v as bs} (j : Grade) (a : Repaint A B G m x w y v as bs)
      (e : List.Forall₂ R.tip as bs) : Head A B G R (.even j x w) (.even j y v)

inductive Branch (R : Graph X Z) : Tree X → Tree Z → Prop where
  | mk {i j p q} (a : R.tip i j) (b : R.packet p q) : Branch R (.mk i p) (.mk j q)

inductive Piece (A : Book X) (B : Book Z) (R : Graph X Z) : Packet X → Packet Z → Prop where
  | mk {l t x y} (a : List.Forall₂ R.tree l t) (b : R5ZTipTails.Tail A.N x)
      (c : A.C.changeSmall B.C x = some y) : Piece A B R (.mk l x) (.mk t y)

noncomputable def step (A : Book X) (B : Book Z) (G : X → Z → Prop) (R : Graph X Z) : Graph X Z :=
  ⟨Head A B G R,Branch R,Piece A B R⟩

structure Pres (A : Book X) (B : Book Z) (R : Graph X Z) : Prop where
  tip : Preserves (tips A.side) (tips B.side) R.tip
  tree : Preserves (trees A.side) (trees B.side) R.tree
  packet : Preserves (packets A.side) (packets B.side) R.packet

variable {R : Graph X Z}

theorem Pres.cost (p : Pres A B R) : Preserves (fee (packets A.side)) (fee (packets B.side)) (Cost R) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ ⟨k,w⟩ ⟨l,z⟩ h g
  change i = j ∧ _ at h
  change k = l ∧ _ at g
  obtain ⟨rfl,h⟩ := h
  obtain ⟨rfl,g⟩ := g
  simp only [Same,fee,Prod.mk.injEq];exact (Same.pair (a:=i) (b:=k) (x:=i) (y:=k)
    (r:=(· < ·)) (s:=(· < ·)) ⟨Iff.rfl,Iff.rfl⟩ (p.packet h g))

theorem Head.grade {a : Tip X} {b : Tip Z} (h : Head A B G R a b) : a.k = b.k := by cases h <;> rfl

theorem Pres.head (p : Pres A B R) (g : Preserves (· < ·) (· < ·) G) :
    Preserves (tips A.side) (tips B.side) (Head A B G R) := by
  intro a b x y u v
  have e := u.grade
  have f := v.grade
  by_cases h : a.k = x.k
  · rcases same_kind h with ⟨rfl,rfl⟩|⟨i,_,_,_,_,rfl,rfl⟩|⟨i,_,_,_,_,rfl,rfl⟩
    · cases u;cases v;simp [Same,tip_eq,tie]
    · cases u with
      | odd _ s t =>
        cases v with
        | odd _ l r =>
          have z := (Same.list s l p.cost).pair (Same.list t r p.tree)
          simpa [Same,tip_eq,tie,Tip.k] using z
    cases u with
    | even _ s t =>
      cases v with
      | even _ l r => simpa [Same,tip_eq,tie,Tip.k] using joint s l g p.tip t r
  have i : b.k ≠ y.k := by rwa [←e,←f]
  simp only [Same,tip_eq,i,false_and,or_false,ne_of_apply_ne Tip.k h,
    ne_of_apply_ne Tip.k i,e,f,iff_self,and_self]

theorem small_lt {x u : X} {y v : Z} (a : R5ZTipTails.Tail A.N x) (b : R5ZTipTails.Tail A.N u)
    (e : A.C.changeSmall B.C x = some y) (f : A.C.changeSmall B.C u = some v) :
    x < u ↔ y < v := by
  obtain ⟨_,j,_,⟨c,rfl,_⟩,h,_⟩ := R5ZTipTails.change A.native.ready B.native.ready a
  obtain ⟨_,l,_,⟨d,rfl,_⟩,k,_⟩ := R5ZTipTails.change A.native.ready B.native.ready b
  obtain rfl := Option.some.inj (j.symm.trans e)
  obtain rfl := Option.some.inj (l.symm.trans f)
  obtain ⟨i,rfl,_⟩ := a
  obtain ⟨t,rfl,_⟩ := b
  rw [B.N.read,A.N.read] at h k
  rw [← A.native.raw,← B.native.raw,h,k]

theorem Pres.step (p : Pres A B R) (g : Preserves (· < ·) (· < ·) G) :
    Pres A B (step A B G R) := by
  refine ⟨p.head g,?_,?_⟩
  · intro _ _ _ _ a b
    cases a with
    | mk h k =>
      cases b with
      | mk j l =>
        simp only [Same,tree_eq,Tree.mk.injEq];exact (p.tip h j).pair (p.packet k l)
  intro _ _ _ _ a b
  cases a with
  | mk h k e =>
    cases b with
    | mk j l f =>
      simp only [Same,packet_eq,Packet.mk.injEq]
      exact (Same.list h j p.tree).pair
        (Same.linear (small_lt k l e f) (small_lt l k f e))

end R5ZTipOrder
