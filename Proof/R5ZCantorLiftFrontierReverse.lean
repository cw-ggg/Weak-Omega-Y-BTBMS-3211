import R5ZCantorLiftFrontierPlain
/-! Recover both order-book presentations from the actual forest run. Its
    successful budget need not majorize the serialized size of the forest. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
open R5ZTipOrder (Book All plain)
open R5ZTipTails (PlainTree plain_resolve)
open R5ZTipStruct (forest grows fresh)
variable {α β : Type} [LinearOrder α] [LinearOrder β] [SizeOf α] [SizeOf β]
  {a : R5ZTipStruct.Codec α} {b : R5ZTipStruct.Codec β}
  {f : R5ZTipStruct.Pass α β} {l : Trees α} {r : Trees β} {m n : ℕ}
  {log : List (α × β)}

abbrev Send (A : Book α) (B : Book β) (g : α → Option β) (l : Trees α) (r : Trees β) :=
  Moved A B (fun _ _ => False) ⟨A.C.changeSmall B.C,g⟩ l r

theorem exchange (A : Book α) (B : Book β) (g : α → Option β) (h : β → Option α)
    (same : f.small = A.C.changeSmall B.C) (v : All (PlainTree A.N) l)
    (e : forest a b f m n l = some (log,r)) :
    log = [] ∧ All (PlainTree B.N) r ∧ Send A B g l r ∧ Send B A h r l ∧
      LeavesAgree A.code B.code l r := by
  let k := max n (sizeOf l + 1)
  have lt : sizeOf l < k := Nat.lt_of_succ_le (le_max_right _ _)
  obtain ⟨t,p,q,u⟩ := plain_resolve (a:=A.code) (b:=B.code) A.native.ready B.native.ready
    rfl rfl g h A.zero B.zero v lt
  have j : forest a b f m k l = some ([],t) := rebook same.symm p
  have w := (grows (a:=a) (b:=b) (f:=f) (m:=m) (le_max_left n (sizeOf l + 1))).tree.batch _ _ e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (w.symm.trans j))
  have t' := result A.native.ready B.native.ready same v e
  exact ⟨rfl,t',⟨_,_,_,_,plain A B g (fresh (A.code.headLeaves A.zero)),v,p⟩,
    ⟨_,_,_,_,plain B A h (fresh (B.code.headLeaves B.zero)),t',q⟩,u⟩

open R5ZTipOrder (Same forestLT)
open R5ZTipDepth (Machine limit)
variable {A : LiftRun α} {D : LiftRun β} {P : Machine α β} {Q : Machine β α}
  {x z : α} {y w : β} {t : Trees α} {u : Trees β}

theorem send (L : Book α) (R : Book β) (same : A.site.c.changeSmall D.site.c = L.C.changeSmall R.C)
    (i : All (PlainTree L.N) l) (e : Trace A D P x y l r) :
    Send L R (limit A D P) l r ∧ Send R L (limit D A Q) r l ∧ LeavesAgree L.code R.code l r := by
  obtain ⟨_,h⟩ := e.move
  exact (exchange L R (limit A D P) (limit D A Q) (f:=callback A D P) same i h).2.2

theorem compare (L : Book α) (R : Book β) (g : α → Option β)
    (s : Same (· < ·) (forestLT L.side) x z l t)
    (d : Same (· < ·) (forestLT R.side) y w r u)
    (i : Send L R g l r) (j : Send L R g t u) : Compared x z y w l t r u :=
  ⟨L,R,_,_,s,d,fun _ _ _ _ e => e.elim,i,j⟩
end R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
