import R5ZFrontTipRoomRun
import R5ZFrontTipRoomCompare

/-! §11.5 的两个实际比较入口。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontTipRoom
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (J)
open R5ZTipOrder (Book Same forestLT)
open R5ZTipStruct (Tree fresh)
open R5ZTipDepth (Machine limit)
open R5ZTipDescent (Entry)
open R5ZTipExtend (Frames Below)
open Frontier (Trace First Paired Compared)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {F : Face X} {D : Face Z} {h : Option X} {k : Option Z}
  {R : LiftRun X} {S : LiftRun Z} {P : Machine X Z} {Q : Machine Z X}
  {U : X → Prop} {V : Z → Prop} {x u : X} {y v : Z}
  {l t : List (Tree X)} {r s : List (Tree Z)}

/-- 同时兼容已有的联合压紧来源证明。 -/
theorem supply {d : X} {m : ℕ} {f : X → Option Z} (s : R5ZTipRoom.Supply A B F x d m f) :
    Bounds A B f (R5ZTipRoom.scope A F x d m) m where
  tail := by rintro _ _ ⟨⟨_,i⟩,_⟩;exact i
  tree := R5ZTipRoom.tree
  kids := R5ZTipRoom.kids
  fees i := (R5ZTipRoom.odd i).1
  high i := (R5ZTipRoom.odd i).2
  atom i := (R5ZTipRoom.even i).2.2.2
  src i := (R5ZTipRoom.even i).1
  cost := s.fuel
  pool := by
    intro j _ _ i _ _ _ _ _ _ read go _ y mem
    obtain ⟨_,_,p,_⟩ := Book.packed (R5ZTipRoom.even i).1 j
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans p.read))
    obtain ⟨a,l,_,q⟩ := R5ZTipStruct.batch_member go _ mem
    exact s.pool i _ ((p.cover a).mp l) _ _ _ q

omit [SizeOf X] in
theorem first (a : First (R.Level F 0) U x) : Parent F (some x) x :=
  ⟨a.live.fin,fun _ i => le_of_eq (Option.some.inj i)⟩

/-- 同向两次。两份实际 Trace 的预算和旧名支撑可各异。 -/
theorem compared (a : Frames A F) (b : Frames B D)
    (seg : Segment F D (J F h) (J D k) (limit R S P))
    (nat : NaturalOn F A.N D B.N (J F h) (limit R S P))
    (px : Parent F h x) (pu : Parent F h u)
    (ex : Entry F P x) (eu : Entry F P u) (tx : Trace R S P x v l r) (tu : Trace R S P u y t s)
    (fx : Fits A B R S P x l) (fu : Fits A B R S P u t)
    (src : Same (· < ·) (forestLT A.side) x u l t)
    (dst : Same (· < ·) (forestLT B.side) v y r s) : Compared x u v y l t r s :=
  ⟨A,B,_,_,src,dst,R5ZTipExtend.preserves seg,moved a b px seg nat fx ex tx,
    moved a b pu seg nat fu eu tu⟩

/-- 直接供 LocalStep.earlier 使用。只要求原先的自返配对和本次 (11.8)。 -/
theorem earlier (a : Frames A F) (b : Frames B D)
    (p : Paired R S F D P Q U V) (i : First (R.Level F 0) U u)
    (seg : Segment F D (J F (some u)) (J D k) (limit R S P))
    (nat : NaturalOn F A.N D B.N (J F (some u)) (limit R S P))
    (eu : Entry F P u) (tu : Trace R S P u y t s) (fu : Fits A B R S P u t)
    (old : U x) (tx : Trace R S P x v l r) (ex : Entry F P x) (fx : Fits A B R S P x l)
    (src : Same (· < ·) (forestLT A.side) x u l t)
    (dst : Same (· < ·) (forestLT B.side) v y r s) : Compared x u v y l t r s := by
  have px : Parent F (some u) x := ⟨(p.left.mem old).fin,fun _ j =>
    (i.above p.left old).le.trans (le_of_eq (Option.some.inj j))⟩
  exact compared a b seg nat px (first i) ex eu tx tu fx fu src dst

/-- 相反方向各一次真实换树。由 y 新造的候选 u 不需要小于 x，
    由 x 新造的候选 v 也不需要小于 y。 -/
theorem mixed (a : Frames A F) (b : Frames B D)
    (pair : Frontier.Pair F D F.Fin D.Fin (limit R S P) (limit S R Q) (J F h) (J D k))
    (nat : NaturalOn F A.N D B.N (J F h) (limit R S P))
    (back : NaturalOn D B.N F A.N (J D k) (limit S R Q))
    (px : Parent F h x) (py : Parent D k y)
    (ex : Entry F P x) (ey : Entry D Q y) (tx : Trace R S P x v l r) (ty : Trace S R Q y u s t)
    (fx : Fits A B R S P x l) (fy : Fits B A S R Q y s) :
    Same (forestLT A.side) (forestLT B.side) l t r s := by
  obtain ⟨_,_,_,_,pa,la,ra⟩ := moved a b px pair.send nat fx ex tx
  obtain ⟨_,_,_,_,pb,lb,rb⟩ := moved b a py pair.back back fy ey ty
  exact opposite pair pa pb la lb ra rb
end R5ZFrontTipRoom
