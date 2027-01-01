import R5ZTipExtend
import R5ZHullDescent
import R5ZCantorLiftHullTransfer

namespace R5ZTipRoom
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipStruct (Grade Tip Packet Packed fresh tails)
open R5ZTipOrder (Book)
open R5ZTipExtend (Frames Room)
open R5ZHullDescent (U Native)
set_option maxHeartbeats 2100000
variable {X Z : Type} [LinearOrder X] {F : Face X} {N : Names X} {c d h : X} {m : ℕ}
  {A : LiftRun X} {D : LiftRun Z} {S : X → Prop}

/-- 只压父头实际占用的旧号。高名从父头新宽度起顺排。 -/
def close (F : Face X) (c : X) (m i : ℕ) :=
  if i < m then (F.q.support c).idxOf (F.c.tag i) else (F.q.support c).length + (i-m)

def joint (F : Face X) (c : X) (m : ℕ) := R5ZTipDescent.change F (close F c m)

/-- 低号来自父头。空档上无须保序，也无须填满低号。 -/
theorem joint_on (a : F.Model N) (v : F.Fin c) (r : F.Fin h)
    (old : ∀ i < m, F.c.tag i ∈ F.q.support h → F.c.tag i ∈ F.q.support c) :
    On N N (joint F c m) (F.q.support h ++ F.q.support c) := by
  have tags : Tagged F.c (F.q.support h ++ F.q.support c) := List.forall_mem_append.mpr ⟨r.2,v.2⟩
  have mem (i : ℕ) (j : F.c.tag i ∈ F.q.support h ++ F.q.support c) (l : i < m) :=
    (List.mem_append.mp j).elim (old i l) id
  have e (i : ℕ) : joint F c m (F.c.tag i) = some (F.c.tag (close F c m i)) :=
    R5ZTipDescent.change_tag a _ _
  constructor
  · intro x j
    obtain ⟨i,rfl⟩ := tags _ j
    refine ⟨?_,_,e i,?_⟩ <;> rw [Fixed,a.ready.tag,Small.epsilon]
  intro x j y k lt b z u w
  obtain ⟨i,rfl⟩ := tags _ j
  obtain ⟨l,rfl⟩ := tags _ k
  rw [← Option.some.inj ((e i).symm.trans u),← Option.some.inj ((e l).symm.trans w)]
  by_cases q : l < m
  · have il : i < l := by rwa [a.ready.tag,a.ready.tag,Small.increase.lt_iff_lt] at lt
    have p : i < m := il.trans q
    rw [close,if_pos p,close,if_pos q]
    exact (Reletter.indexed a.ready.toCorrect (a.law.valid _ v.1)).lt _ (mem i j p) _
      (mem l k q) lt _ _ (Reletter.indexed_tag _ (mem i j p)) (Reletter.indexed_tag _ (mem l k q))
  rw [a.ready.tag,a.ready.tag,Small.increase.lt_iff_lt] at lt ⊢
  rw [close,close,if_neg q]
  split
  · next p => have := List.idxOf_lt_length_of_mem (mem i j p);omega
  omega

theorem parent (a : F.Model N) (v : F.Fin c) (e : F.dense c = some d)
    (width : ∀ i, F.c.tag i ∈ F.q.support c → i < m) : F.rename (joint F c m) c = some d := by
  refine a.law.compose _ v.1 _ (On.identical (a.law.valid _ v.1).fixed) _
    (a.law.identity _ v.1 some (fun _ _ => rfl)) _
    (Reletter.indexed a.ready.toCorrect (a.law.valid _ v.1)) _ e _ ?_
  intro x j
  obtain ⟨i,rfl⟩ := v.2 _ j
  rw [Option.bind_some,Reletter.indexed_tag _ j,joint,R5ZTipDescent.change_tag a,close,if_pos (width i j)]

def Short (F : Face X) (c d : X) (m : ℕ) (h : X) :=
  ∃ y, F.rename (joint F c m) h = some y ∧ y < d

theorem compare (a : F.Model N) (v : F.Fin c) (e : F.dense c = some d)
    (width : ∀ i, F.c.tag i ∈ F.q.support c → i < m) (r : F.Fin h)
    (old : ∀ i < m, F.c.tag i ∈ F.q.support h → F.c.tag i ∈ F.q.support c) :
    Short F c d m h ↔ h < c := by
  have o := joint_on a v r old
  have p := parent a v e width
  constructor
  · rintro ⟨y,q,l⟩
    rcases lt_trichotomy h c with lt|rfl|lt
    · exact lt
    · exact (l.ne (Option.some.inj (q.symm.trans p))).elim
    exact (l.asymm (a.law.strict _ _ v.1 r.1 lt _ (o.sub (by simp [List.subset_def,or_comm])) _ _ p q)).elim
  intro l
  obtain ⟨y,q,_⟩ := a.law.run _ r.1 _ (o.sub (fun _ j => List.mem_append_left _ j))
  exact ⟨y,q,a.law.strict _ _ r.1 v.1 l _ o _ _ q p⟩

theorem below (a : Native A D F N S) (v : F.Fin c) (r : F.Fin h)
    (old : ∀ i < m, F.c.tag i ∈ F.q.support h → F.c.tag i ∈ F.q.support c)
    (s : Short F c d m h) : R5ZHullDescent.Below F d h := by
  obtain ⟨y,e,l⟩ := s
  have o := (joint_on a.rules.model v r old).sub (show F.q.support h ⊆ _ from fun _ j => List.mem_append_left _ j)
  obtain ⟨z,q,t,g⟩ := a.rules.model.law.run _ r.1 _ o
  obtain rfl := Option.some.inj (e.symm.trans q)
  refine (a.below_iff r).mpr ⟨_,_,o,e,⟨t,?_⟩,l⟩
  intro u i
  obtain ⟨x,j,k⟩ := Table.memberRight (Table.map_iff.mp g) i
  obtain ⟨b,rfl⟩ := r.2 _ j
  exact ⟨_,Option.some.inj (k.symm.trans (R5ZTipDescent.change_tag a.rules.model _ _))⟩

variable [SizeOf X] {E : Book X} {k : Grade} {x : X} {w : List (Packet X)} {as : List (Tip X)}

theorem finite (a : Frames E F) (src : E.Admits m x w)
    (read : E.code.compressTip m k x w = some (h,as)) (r : F.real h) :
    F.Fin h ∧ Packed E.code m k x w h as := by
  obtain ⟨_,_,p,_,_,i,j,_⟩ := Book.packed src k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans p.read))
  refine ⟨⟨r,?_⟩,p⟩
  rw [← a.support,← a.codec]
  apply (R5ZTipTails.batch_domain E.native.ready i).mp
  intro y l
  obtain ⟨u,rfl⟩ := i _ l
  exact ⟨u,rfl,by have z := j _ l;rwa [E.N.read] at z⟩

theorem old_tags (a : Frames E F) (v : F.Fin c) (r : F.Fin h) (p : Packed E.code m k x w h as)
    (sub : tails E.code.leaves w ⊆ E.code.headLeaves c) :
    ∀ i < m, F.c.tag i ∈ F.q.support h → F.c.tag i ∈ F.q.support c := by
  intro i l j
  exact (R5ZTipTails.head_width a.model v a.leaves).2.1 i |>.mp
    (sub ((p.low i).mpr ⟨l,((R5ZTipTails.head_width a.model r a.leaves).2.1 i).mpr j⟩))
end R5ZTipRoom
