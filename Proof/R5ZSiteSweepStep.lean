import R5ZSiteSweepY
import R5ZSiteSweepB

/-! 任意无叶字母族的非增词双向提升。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSiteSweep
open R5Z.Cantor R5Z.Cantor.Queries
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {P S H : α → Prop} {Q T K : β → Prop} {f : α → Option β} {g : β → Option α}
  {A : LiftRun α} {D : LiftRun β}

structure Sends (P : α → Prop) (Q : β → Prop) (f : α → Option β) (g : β → Option α) : Prop where
  out : ∀ d, P d → ∃ y, Q y ∧ f d = some y ∧ g y = some d
  lt : ∀ d e, P d → P e → d < e → ∀ x y, f d = some x → f e = some y → x < y

theorem Sends.words (a : Sends P Q f g) {w : List α} (i : OrderedWord P w) :
    ∃ v, OrderedWord Q v ∧ w.mapM f = some v ∧ v.mapM g = some w := by
  obtain ⟨v,e⟩ := (Table.map_all (xs:=w) (f:=f)).mpr (by
    intro d m;obtain ⟨y,_,u,_⟩ := a.out _ (i.1 d m);exact ⟨_,u⟩)
  refine ⟨v,⟨?_,mapped_desc i.2 e (fun _ j _ k => a.lt _ _ (i.1 _ j) (i.1 _ k))⟩,e,Table.reverse_map e ?_⟩
  · intro y m
    obtain ⟨_,j,r⟩ := Table.memberRight (Table.map_iff.mp e) m
    obtain ⟨_,p,k,_⟩ := a.out _ (i.1 _ j);rw [Option.some.inj (r.symm.trans k)];exact p
  intro d m y r
  obtain ⟨_,_,k,p⟩ := a.out _ (i.1 d m);rw [Option.some.inj (r.symm.trans k)];exact p

structure Free (A : LiftRun α) (H S P : α → Prop) : Prop where
  sub : ∀ d, P d → S d
  empty : ∀ d, P d → A.site.q.support d = []
  live : ∀ d, P d → H d → A.stable d = false

def Sweep (A : LiftRun α) (H P : α → Prop) (h : α) := H h ∧
  ∃ w, A.raise h = some (⟨[],[]⟩,w) ∧ OrderedWord P w

namespace Image
variable (a : Image A H S) (p : Free A H S P) {h : α} {w : List α}
include a p

theorem make (v : OrderedWord P w) : ∃ h, Sweep A H P h ∧ A.raise h = some (⟨[],[]⟩,w) := by
  obtain ⟨h,t,e⟩ := a.invert w ⟨⟨fun _ m => p.sub _ (v.1 _ m),v.2⟩,fun _ m => p.empty _ (v.1 _ m)⟩
  exact ⟨h,⟨t,_,e,v⟩,e⟩

theorem clear (v : Sweep A H P h) : A.site.q.support h = [] ∧ A.stable h = false := by
  obtain ⟨u,w,e,i⟩ := v
  have n := (a.blank h u _ _ e fun _ m => p.empty _ (i.1 _ m)).2
  refine ⟨n,Bool.eq_false_iff.mpr fun s => ?_⟩
  obtain rfl := a.self _ u n s _ e
  rw [p.live _ (i.1 _ (.head _)) u] at s;contradiction

theorem initial (k : SupplyCut S P) : SupplyCut H (Sweep A H P) := by
  refine ⟨fun _ v => v.1,?_⟩
  rintro x y v ⟨u,w,e,i⟩ l
  obtain ⟨b,t,r,o⟩ := a.read _ v
  have g := (a.compare _ _ v u _ _ _ r e).mp l
  have m : ∀ d ∈ t, P d := by
    intro d j
    cases w with
    | nil => exact (List.not_lt_nil _ g).elim
    | cons y ys =>
      have q := i.1 _ (List.mem_cons_self)
      cases t with
      | nil => contradiction
      | cons x xs =>
        have h : x ≤ y := by rcases List.cons_lt_cons_iff.mp g with h|h;exact h.le;exact h.1.le
        have f : d ≤ x := (List.mem_cons.mp j).elim (fun r => r.le) ((List.pairwise_cons.mp o.2).1 d)
        rcases (f.trans h).eq_or_lt with rfl|z
        · exact q
        exact k.down _ _ (o.1 _ j) q z
  rw [(a.blank _ v _ _ r (fun _ j => p.empty _ (m _ j))).1] at r
  exact ⟨v,t,r,m,o.2⟩

variable (b : Image D K T) (q : Free D K T Q) {r : α → Option β} {s : β → Option α}
include b q

omit q in
theorem turn {k : β} {z : List β}
    (u : Sweep A H P h) (v : Sweep D K Q k)
    (e : A.raise h = some (⟨[],[]⟩,w)) (j : D.raise k = some (⟨[],[]⟩,z))
    (m : w.mapM (A.finite D (A.head D r)) = some z) : A.head D r h = some k := by
  rw [a.declines.equation D r u.1,LiftRun.step,(a.clear p u).2,if_neg (by decide),e,Option.bind_some,
    LiftRun.act,LiftRun.transfer]
  simp only [List.mapM_nil,Option.pure_def,Option.bind_eq_bind,Option.bind_some,m]
  exact b.down _ v.1 _ _ j

theorem lift (l : Sends P Q (A.finite D (A.head D r)) (D.finite A (D.head A s))) :
    Sends (Sweep A H P) (Sweep D K Q) (A.head D r) (D.head A s) where
  out h u := by
    obtain ⟨w,e,i⟩ := u.2
    obtain ⟨z,t,m,n⟩ := l.words i
    obtain ⟨k,v,j⟩ := b.make q t
    exact ⟨k,v,a.turn p b u v e j m,b.turn q a v u j e n⟩
  lt h k u v d x y c f := by
    obtain ⟨w,e,i⟩ := u.2
    obtain ⟨z,t,m,n⟩ := l.words i
    obtain ⟨_,j,o⟩ := b.make q t
    obtain rfl := Option.some.inj (c.symm.trans (a.turn p b u j e o m))
    obtain ⟨w',e',i'⟩ := v.2
    obtain ⟨z',t',m',n'⟩ := l.words i'
    obtain ⟨_,j',o'⟩ := b.make q t'
    obtain rfl := Option.some.inj (f.symm.trans (a.turn p b v j' e' o' m'))
    exact (b.compare _ _ j.1 j'.1 _ _ _ o o').mpr (strict_list
      ((a.compare _ _ u.1 v.1 _ _ _ e e').mp d) m m' (fun _ i₁ _ i₂ => l.lt _ _ (i.1 _ i₁) (i'.1 _ i₂)))
end Image
end R5ZSiteSweep
