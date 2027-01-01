import R5ZFrontWeakOrderRead

/-! 不同实表的根按原父 2 公布的价串比较。同价才读取高孩子。 -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace R5ZFrontWeakOrder
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5Z.Outer
open R5ZStableScanY R5ZStableLineY R5ZStableEntryY
open R5Z.Letter.SupportY (Input)
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5ZTipOrder (Same trees packets)
open R5ZTipOrder.Y (weak)
variable {s t : Expr} {x y : ℕ} {a b : YTree} {u : ℕ × ℕ}

def postedPrice (u : ℕ × ℕ) := [Projection.mark 2 (Projection.lowFee u.1 (light u.2))]

theorem posted (i : Input s) (r : Root s x) (v : Forest.Relative.Readable (code s) Forest.original)
    (h : amount s.val x = some u) : ledger s x = postedPrice u := by
  rw [←(seen r v).back,(amount_spec i r v h).1,List.map_singleton]
  have e : unrank (code s) x 0 = 2 := by rw [unrank,r.trail];rfl
  change [Projection.mark (unrank (code s) x 0) (Projection.lowFee u.1 (light u.2))] = _
  rw [e];rfl

theorem posted_lt (u v : ℕ × ℕ) : postedPrice u < postedPrice v ↔ packets weak (up u) (up v) := by
  rw [billed]
  simp [postedPrice,List.cons_lt_cons_iff,payment,Projection.mark,Prod.Lex.lt_iff]

theorem posted_eq (u v : ℕ × ℕ) : postedPrice u = postedPrice v ↔ u = v := by
  rw [le_antisymm_iff,← not_lt,← not_lt,posted_lt,posted_lt,(price _ _ _ _).1,(price _ _ _ _).1,
    Prod.ext_iff]
  omega

def high (s : Expr) (x : ℕ) := if outerStop s.val x = ystop s.val x then 0 else 1

theorem local_read (i : Input s) (r : Root s x) (v : Forest.Relative.Readable (code s) Forest.original)
    (h : child s.val x = some a) : ∃ u, ledger s x = postedPrice u ∧
      a = tree u.1 u.2 (List.replicate (high s x) evenTree) := by
  simp only [child,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨u,g,p,k,rfl⟩ := h
  refine ⟨u,posted i r v g,?_⟩
  unfold high
  rw [R5ZStableScanY.lower] at k
  split at k
  next e => obtain rfl := (Option.some.inj k).symm;rw [if_pos e];rfl
  next e =>
    split at k
    · obtain rfl := (Option.some.inj k).symm;rw [if_neg e];rfl
    contradiction

theorem physical (i : Input s) (r : Root s x) (v : Forest.Relative.Readable (code s) Forest.original)
    (h : child s.val x = some a)
    (j : Input t) (p : Root t y) (w : Forest.Relative.Readable (code t) Forest.original)
    (k : child t.val y = some b) :
    Same (· < ·) (trees weak) (toLex (ledger s x,high s x)) (toLex (ledger t y,high t y)) a b := by
  obtain ⟨u,e,rfl⟩ := local_read i r v h
  obtain ⟨z,f,rfl⟩ := local_read j p w k
  have m := root u.1 u.2 (high s x) z.1 z.2 (high t y)
  simp only [R5ZTipOrder.Same,e,f,Prod.Lex.lt_iff,ofLex_toLex,posted_lt,posted_eq,toLex.injective.eq_iff,
    and_self,(price _ _ _ _).1,m.1,m.2,Prod.ext_iff]

open R5ZZoneYRun (fullHead)
open R5ZHeadWF (yFace)
open R5ZStableY (stable)

noncomputable def tag (s : Expr) (x : ℕ) := toLex (ledger s x,high s x)

def Issue (p : Lex (List Payment × ℕ)) (a : YTree) :=
  ∃ s : Expr, ∃ x, Input s ∧ Root s x ∧ Forest.Relative.Readable (code s) Forest.original ∧
    child s.val x = some a ∧ tag s x = p

theorem issued {w : Y} {l : List YTree} (f : yFace.Fin w) (h : stable w = true)
    (u : read w = some l) : ∃ s : Expr, s.val = fullHead w ∧
    List.Forall₂ Issue ((visibleRoots w).map (tag s)) l := by
  obtain ⟨s,e,i,_,v,_,_,_,k⟩ := R5ZStableScanY.first f h
  refine ⟨s,e,?_⟩
  rw [R5ZStableScanY.read,← e,Cantor.Table.map_iff,Cantor.Table.Parallel] at u
  generalize visibleRoots w = xs at k u ⊢
  induction u with
  | nil => exact .nil
  | cons run _ ih =>
    exact .cons ⟨s,_,i,(k _ (.head _)).root,v,run,rfl⟩ (ih (fun _ j => k _ (.tail _ j)))

theorem accounts {w z : Y} {l r : List YTree}
    (f : yFace.Fin w) (h : stable w = true) (u : read w = some l)
    (g : yFace.Fin z) (k : stable z = true) (v : read z = some r) :
    ∃ s t : Expr, s.val = fullHead w ∧ t.val = fullHead z ∧
      R5ZTipOrder.Same (· < ·) (· < ·) w z ((visibleRoots w).map (tag s)) ((visibleRoots z).map (tag t)) := by
  obtain ⟨s,e,p⟩ := issued f h u
  obtain ⟨t,b,q⟩ := issued g k v
  have a := R5ZTipOrder.Same.list (r:=(· < ·)) (s:=trees weak) p q (by
    rintro _ _ _ _ ⟨_,_,i,j,c,d,rfl⟩ ⟨_,_,i',j',c',d',rfl⟩
    exact physical i j c d i' j' c' d')
  have m := (actual f h u).same (actual g k v)
  exact ⟨s,t,e,b,m.1.trans a.1.symm,m.2.trans a.2.symm⟩
end R5ZFrontWeakOrder
