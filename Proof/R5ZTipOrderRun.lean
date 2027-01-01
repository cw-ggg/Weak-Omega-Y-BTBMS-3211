import R5ZTipOrderEntry

namespace R5ZTipOrder
open R5ZTipStruct
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {G : X → Z → Prop} {p q : Scope X}
  {f : Pass X Z} {m n r : ℕ}

noncomputable def trace (A : Book X) (B : Book Z) (G : X → Z → Prop) : ℕ → Graph X Z
  | 0 => ⟨fun _ _ => False,fun _ _ => False,fun _ _ => False⟩
  | n+1 => step A B G (trace A B G n)

theorem preserves (A : Book X) (B : Book Z) (g : Preserves (· < ·) (· < ·) G) (n : ℕ) :
    Pres A B (trace A B G n) := by
  induction n with
  | zero => constructor <;> intro _ _ _ _ h <;> exact False.elim h
  | succ _ ih => exact ih.step g

/-- `order` 不在输入中。只对一次真实偶头调用给出本侧局部条件及其扩表自然性。 -/
structure Local (A : Book X) (B : Book Z) (G : X → Z → Prop) (f : Pass X Z)
    (p : Scope X) (m : ℕ) : Prop where
  small : f.small = A.C.changeSmall B.C
  tail : ∀ {kids x}, p.packet (.mk kids x) → R5ZTipTails.Tail A.N x
  tree : ∀ {t l}, p.tree (.mk t l) → p.tip t ∧ p.packet l
  kids : ∀ {kids x}, p.packet (.mk kids x) → All p.tree kids
  fees : ∀ {i c h}, p.tip (.odd i c h) → ∀ r ∈ c, p.packet r.2
  high : ∀ {i c h}, p.tip (.odd i c h) → All p.tree h
  atom : ∀ {k x w}, p.tip (.even k x w) → All p.tip (collect w)
  even : ∀ {k x w}, p.tip (.even k x w) → ∀ {h as log bs z y v n},
    A.code.compressTip m k x w = some (h,as) →
    batch (stage A.code B.code f m n).convertTip as = some (log,bs) →
    f.head h = some z → B.code.expandTip m k z bs = some (y,v) →
    EntryAt A B G m x w y v h as z bs

variable {U V : Type}
omit [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z] in
theorem batch_rel {go : U → Out X Z V} {a : U → Prop} {E : U → V → Prop}
    {l : List U} {t : List V} {log : List (X × Z)} (h : All a l) (e : batch go l = some (log,t))
    (k : ∀ {x r y}, a x → go x = some (r,y) → E x y) : List.Forall₂ E l t := by
  induction l generalizing t log with
  | nil => rw [batch_nil] at e;cases e;exact .nil
  | cons x l ih =>
    obtain ⟨_,_,_,_,u,v,rfl,rfl⟩ := unbatch e
    exact .cons (k (h _ (.head _)) u) (ih (fun _ i => h _ (.tail _ i)) v)

structure Runs (A : Book X) (B : Book Z) (G : X → Z → Prop) (f : Pass X Z)
    (p : Scope X) (m n : ℕ) : Prop where
  tip : ∀ {x r y}, p.tip x → (stage A.code B.code f m n).convertTip x = some (r,y) →
    (trace A B G n).tip x y
  tree : ∀ {x r y}, p.tree x → (stage A.code B.code f m n).cross x = some (r,y) →
    (trace A B G n).tree x y
  packet : ∀ {x r y}, p.packet x → (stage A.code B.code f m n).change x = some (r,y) →
    (trace A B G n).packet x y

theorem runs (g : Preserves (· < ·) (· < ·) G) (a : Local A B G f p m) (n : ℕ) : Runs A B G f p m n := by
  induction n with
  | zero => constructor <;> intro _ _ _ _ h <;> contradiction
  | succ n ih =>
    let s := stage A.code B.code f m n
    constructor
    · rintro (_|⟨i,c,h⟩|⟨j,x,w⟩) r y l e
      · change some ([],Tip.dual) = some (r,y) at e
        cases e;exact Head.dual
      · obtain ⟨_,_,_,_,u,v,d⟩ := read_odd (s:=s) (a:=A.code) (b:=B.code) (f:=f) (m:=m) e
        cases d
        refine Head.odd i (batch_rel (a:=fun t : ℕ × Packet X => p.packet t.2) (a.fees l) u ?_)
          (batch_rel (a.high l) v (fun b k => ih.tree b k))
        intro t log z b run
        obtain ⟨⟨_,_⟩,m',g⟩ := Option.map_eq_some_iff.mp run
        cases g;exact ⟨rfl,ih.packet b m'⟩
      obtain ⟨_,_,_,_,_,_,_,u,v,k,t,d⟩ := read_even (s:=s) (a:=A.code) (b:=B.code) (f:=f) (m:=m) e
      cases d
      have z := a.even l u v k t
      obtain ⟨_,_,src,_⟩ := Book.packed z.src j
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (src.read.symm.trans u))
      have r := batch_rel (a:=p.tip) (E:=(trace A B G n).tip)
        (fun i p => a.atom l i ((src.cover i).mp p)) v (fun b r => ih.tip b r)
      exact Head.even j (entry z u t r (preserves A B g n).tip) r
    · rintro ⟨t,q⟩ r y l e
      obtain ⟨_,_,_,_,u,v,d⟩ := read_cross (s:=s) e
      cases d;exact Branch.mk (ih.tip (a.tree l).1 u) (ih.packet (a.tree l).2 v)
    rintro ⟨t,x⟩ r y l e
    obtain ⟨_,_,_,u,v,d⟩ := read_change (s:=s) (f:=f) e
    cases d
    exact Piece.mk (batch_rel (a.kids l) u (fun b k => ih.tree b k)) (a.tail l) (a.small ▸ v)

variable {u v : Tip X} {i j : Tip Z} {l t : List (Tree X)} {x y : List (Tree Z)}
  {log recs : List (X × Z)}

theorem convert (a : Local A B G f p m) (b : Local A B G f q n)
    (g : Preserves (· < ·) (· < ·) G) (h : p.tip u) (k : q.tip v) {s : ℕ}
    (e : (stage A.code B.code f m r).convertTip u = some (log,i))
    (d : (stage A.code B.code f n s).convertTip v = some (recs,j)) :
    Same (tips A.side) (tips B.side) u v i j :=
  (preserves A B g (max r s)).tip
    ((runs g a _).tip h ((grows (le_max_left r s)).tip _ _ e))
    ((runs g b _).tip k ((grows (le_max_right r s)).tip _ _ d))

theorem law_order {out : Scope Z} (a : Local A B G f p m) (g : Preserves (· < ·) (· < ·) G)
    (src : p.less = tips A.side) (dst : out.less = tips B.side) :
    ∀ {k x w}, p.tip (.even k x w) → ∀ t ∈ collect w, ∀ u ∈ collect w,
      p.less t u → ∀ n r s t' u', (stage A.code B.code f m n).convertTip t = some (r,t') →
        (stage A.code B.code f m n).convertTip u = some (s,u') → out.less t' u' := by
  intro k x w h t l u j e n r s t' u' q z
  rw [src] at e;rw [dst]
  exact (convert a a g (a.atom h _ l) (a.atom h _ j) q z).1.mp e

theorem change_forest (g : Preserves (· < ·) (· < ·) G) (a : Local A B G f p m) (h : All p.tree l)
    (e : forest A.code B.code f m r l = some (log,x)) : List.Forall₂ (trace A B G r).tree l x :=
  batch_rel h e (fun i j => (runs g a r).tree i j)

theorem forests (a : Local A B G f p m) (b : Local A B G f q n)
    (g : Preserves (· < ·) (· < ·) G) (h : All p.tree l) (k : All q.tree t) {s : ℕ}
    (e : forest A.code B.code f m r l = some (log,x))
    (d : forest A.code B.code f n s t = some (recs,y)) :
    Same (forestLT A.side) (forestLT B.side) l t x y :=
  Same.list (change_forest g a h ((grows (le_max_left r s)).tree.batch _ _ e))
    (change_forest g b k ((grows (le_max_right r s)).tree.batch _ _ d)) (preserves A B g _).tree

theorem siblings (a : Local A B G f p m) (g : Preserves (· < ·) (· < ·) G) (h : All p.tree l)
    (e : forest A.code B.code f m r l = some (log,x)) : Desc A.side l ↔ Desc B.side x := by
  have u := change_forest g a h e
  obtain ⟨w,k⟩ := List.forall₂_iff_get.mp u
  unfold Desc
  rw [List.pairwise_iff_getElem,List.pairwise_iff_getElem]
  have z (i j) (b : i < l.length) (c : j < l.length) (d : i < x.length) (f : j < x.length) :=
    (preserves A B g r).tree (k j c f) (k i b d)
  constructor
  · intro o i j d f v
    have b : i < l.length := by omega
    have c : j < l.length := by omega
    exact (o i j b c v).imp (z i j b c d f).1.mp (z i j b c d f).2.mp
  intro o i j b c v
  have d : i < x.length := by omega
  have f : j < x.length := by omega
  exact (o i j d f v).imp (z i j b c d f).1.mpr (z i j b c d f).2.mpr
end R5ZTipOrder
