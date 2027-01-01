import R5ZCantorLiftFrontierEndpoints
import R5ZFrontBook
/-! Extract the support from the actual resolution after enlarging the comparison
books. The machine is never required to use the enlarged depth. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZFrontBound (J)
open R5ZTipOrder (Book All)
open R5ZTipStruct (Tip Tree)
open R5ZTipDepth (Machine limit)
open R5ZTipDescent (Entry)
open R5ZTipRoom (pass)
open R5ZTipTails (Represents)
open R5ZTipExtend (Frames Below)
open R5ZFrontTipRoom (Parent code cost)
open R5ZFrontBook (Stock Setup Reads ReadTree Physical DistinctGrade Checked extract)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {D : Book Z} {a : Tip X → ℕ} {b : Tip Z → ℕ}
  {R : LiftRun X} {S : LiftRun Z} {P : Machine X Z} {Q : Machine Z X} {F : Face X} {G : Face Z}
  {h : Option X} {k : Option Z} {x : X} {y : Z} {l : Trees X} {r : Trees Z}

theorem Moved.leaves (pair : Pair F G F.Fin G.Fin (limit R S P) (limit S R Q) (J F h) (J G k))
    (mv : Moved A D (Below (J F h) (limit R S P)) (pass A D (limit R S P)) l r) :
    LeavesAgree A.code D.code l r := by
  obtain ⟨p,m,n,_,loc,v,e⟩ := mv
  have back := (undo (cost D) (cost A).separate (R5ZTipExtend.preserves pair.send) loc
    (g:=pass D A (limit S R Q)) rfl (fun t z j => pair.undo t j.1 z j.2) n).2.1
  exact (receipts (l:=l) (fun t i => back t (v _ i)) e).2.2

structure Material (A : Book X) (F : Face X) (G : Face Z) (P : Machine X Z)
    (x : X) (y : Z) (l : Trees X) (r : Trees Z) : Prop where
  read : All (ReadTree A (Physical A)) l
  grade : All (ReadTree A (DistinctGrade X)) l
  source : Represents F P.src x l
  target : Represents G P.dst y r

theorem Material.reads (s : Setup A D a b R S P) (u : Frames A F) (c : F.Fin x)
    (v : Material A F G P x y l r) : Reads A x l := by
  have j := v.source
  rw [s.src] at j
  have w : Represents F A.code x l := j
  exact ⟨v.read,fun i e => ((R5ZTipTails.represents u.model c.1 w u.leaves).2 i).mpr e⟩

theorem Material.check (s : Setup A D a b R S P) (u : Frames A F) (w : Frames D G)
    (px : Parent F h x) (seg : Segment F G (J F h) (J G k) (limit R S P))
    (e : Entry F P x) (t : Trace R S P x y l r) (v : Material A F G P x y l r)
    (ka : a = Tip.k) (kb : b = Tip.k) : Checked A D a b R S P x l :=
  (extract s w px seg e t (v.reads s u px.1)).fromRead ka kb v.grade

theorem Material.agree (s : Setup A D a b R S P) (u : Frames A F) (w : Frames D G)
    (px : Parent F h x)
    (pair : Pair F G F.Fin G.Fin (limit R S P) (limit S R Q) (J F h) (J G k))
    (nat : NaturalOn F A.N G D.N (J F h) (limit R S P))
    (e : Entry F P x) (t : Trace R S P x y l r) (v : Material A F G P x y l r)
    (ka : a = Tip.k) (kb : b = Tip.k) : LeavesAgree P.src P.dst l r := by
  have j := extract s w px pair.send e t (v.reads s u px.1)
  obtain ⟨I,K,p⟩ := Stock.pair j.good
  have c := j.moved u w px pair.send nat e p (j.fromRead ka kb v.grade)
  rw [s.src,s.dst]
  exact Moved.leaves (A:=I.book) (D:=K.book) pair c
end R5Z.Cantor.Queries.LiftRun.Frontier
