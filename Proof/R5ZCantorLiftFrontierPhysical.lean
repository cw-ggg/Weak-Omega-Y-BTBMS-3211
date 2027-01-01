import R5ZCantorLiftFrontierAny
/-! A comparison against an older conversion only needs a book for that older
    conversion if the new physical reading has no general even tips. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
open R5ZTipOrder (Book All Same forestLT)
open R5ZTipTails (PlainTree Represents)
open R5ZTipDepth (Machine inner limit)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
variable {α β : Type} [LinearOrder α] [LinearOrder β] [SizeOf α] [SizeOf β]
  {A : LiftRun α} {D : LiftRun β} {P : Machine α β}
  {x z : α} {y w : β} {l t : Trees α} {r u : Trees β}

def Prior (A : LiftRun α) (D : LiftRun β) (P : Machine α β) (U : α → Prop)
    (x : α) (y : β) (l : Trees α) (r : Trees β) :=
  ∀ a, U a → ∀ b t u, Trace A D P a b t u →
    ∃ (L : Book α) (R : Book β) (G : α → β → Prop) (f : R5ZTipStruct.Pass α β),
      A.site.c.changeSmall D.site.c = L.C.changeSmall R.C ∧ f.small = L.C.changeSmall R.C ∧
      All (PlainTree L.N) l ∧ Same (· < ·) (forestLT L.side) a x t l ∧
      Same (· < ·) (forestLT R.side) b y u r ∧ R5ZTipOrder.Preserves (· < ·) (· < ·) G ∧
      Moved L R G f t u

theorem assemble {F : Face α} {G : Face β} {U : α → Prop} {V : β → Prop}
    (s : Silent A D P x y l r) (t : Tracks F G x y) (p : Pending D G V y)
    (old : Prior A D P U x y l r) : LocalStep A D F G P U V x y l r := by
  refine ⟨?_,s.trace,t,p,?_⟩
  · intro z h;rw [s.empty] at h;contradiction
  intro a i b v w h
  obtain ⟨L,R,H,f,m,q,c,e,d,k,g⟩ := old a i b v w h
  have n := s.any L R H (fun _ _ => False) q (g:=⟨R.C.changeSmall L.C,fun _ => none⟩) rfl m c
  exact ⟨L,R,H,f,e,d,k,g,n.1⟩

theorem Silent.aligned (s : Silent A D P x y l r) (L : Book α) (R : Book β)
    (m : A.site.c.changeSmall D.site.c = L.C.changeSmall R.C)
    (h : All (PlainTree L.N) l) : LeavesAgree L.code R.code l r :=
  (exchange L R (fun _ => none) (fun _ => none)
    (f:=⟨A.site.c.changeSmall D.site.c,fun _ => none⟩) m h s.2.1).2.2.2.2

theorem prior {U : α → Prop} (L : Book α) (R : Book β)
    (m : A.site.c.changeSmall D.site.c = L.C.changeSmall R.C)
    (v : All (PlainTree L.N) l)
    (e : ∀ a, U a → ∀ b t u, Trace A D P a b t u → All (PlainTree L.N) t ∧
      Same (· < ·) (forestLT L.side) a x t l ∧ Same (· < ·) (forestLT R.side) b y u r) :
    Prior A D P U x y l r := by
  intro a i b t u j
  obtain ⟨k,p,q⟩ := e a i b t u j
  obtain ⟨_,h⟩ := j.move
  have s := exchange L R (limit A D P) (fun _ => none) (f:=callback A D P) m k h
  exact ⟨L,R,fun _ _ => False,⟨L.C.changeSmall R.C,limit A D P⟩,m,rfl,v,p,q,
    fun _ _ _ _ w => w.elim,s.2.2.1⟩

noncomputable def YBook : Book Word := R5ZTipOrder.weak [] (fun _ m => (List.not_mem_nil m).elim) 0
noncomputable def BBook : Book Forest := R5ZTipOrder.regular [] (fun _ m => (List.not_mem_nil m).elim) 0

variable {p : Machine Word Forest} {q : Machine Forest Word}
    {L : Trees Word} {R : Trees Forest} {a : Word} {b : Forest}

theorem tracksY (s : Silent yRun bRun p a b L R) (h : All (PlainTree Y) L)
    (i : Represents yFace YBook.code a L) (j : Represents bFace BBook.code b R) : Tracks yFace bFace a b :=
  (supportY i j (s.aligned YBook BBook rfl h)).1

theorem tracksB (s : Silent bRun yRun q b a R L) (h : All (PlainTree B) R)
    (i : Represents bFace BBook.code b R) (j : Represents yFace YBook.code a L) : Tracks bFace yFace b a :=
  (supportY j i (fun n => (s.aligned BBook YBook rfl h n).symm)).2
end R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
