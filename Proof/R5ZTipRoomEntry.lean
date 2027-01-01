import R5ZTipRoomGap

namespace R5ZTipRoom
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDepth (Machine limit)
open R5ZTipStruct (Grade Tip Packet Pass Packed batch stage fresh tails)
open R5ZTipOrder (Book EntryAt)
open R5ZTipExtend (Frames Room)
open R5ZHullDescent (U Native)
set_option maxHeartbeats 2200000
variable {X Z : Type} [LinearOrder X] {F : Face X} {N : Names X} {c d h : X} {m : ℕ}
  {A : LiftRun X} {D : LiftRun Z} {S : X → Prop} {P : Machine X Z}

abbrev Domain (A : LiftRun X) (F : Face X) (d : X) := A.Hull F (U A F d)

abbrev Graph (A : LiftRun X) (D : LiftRun Z) (F : Face X) (d : X) (P : Machine X Z) :=
  R5ZTipExtend.Below (Domain A F d) (limit A D P)

theorem canon (a : Native A D F N S) (v : F.Fin c) (t : A.stable c = true)
    (e : F.dense c = some d) : F.Fin d ∧ A.stable d = true ∧ F.dense d = some d ∧ ¬ Domain A F d c := by
  obtain ⟨_,u,j,b,l⟩ := a.canonical v t
  obtain rfl := Option.some.inj (e.symm.trans u)
  refine ⟨j,b,l,?_⟩
  rw [Domain,Native.stable_iff t]
  simp [R5ZHullDescent.Below,e]

/-- 稳定表只在压紧严格段上保留成功项，即可替代数学极限。 -/
theorem table (a : Native A D F N S) {s : X → Option Z} (i : Domain A F d h)
    (inc : ∀ z, U A F d z → ∀ y, limit A D P z = some y → s z = some y)
    (out : ∀ z, U A F d z → ∃ y, limit A D P z = some y) :
    limit A D P h = A.head D s h := by
  have v := (a.basis d).fin i
  rw [limit_agree a.lift.drop P D v]
  apply R5ZHullDescent.head_eq (P:=P) a.lift v
  intro z f
  have u := (R5ZHullDescent.hull_iff a.lift (a.basis d) P).mp i |>.2 _ f
  obtain ⟨y,e⟩ := out _ u
  exact e.trans (inc _ u _ e).symm

variable [SizeOf X] {E : Book X} {k : Grade} {x : X} {w : List (Packet X)} {as : List (Tip X)}

/-- 本次压名的原号界、稠密界和可供共同扩表使用的域。 -/
theorem placed (a : Native A D F N S) (b : Frames E F) (v : F.Fin c) (t : A.stable c = true)
    (e : F.dense c = some d) (width : fresh (E.code.headLeaves c) ≤ m)
    (src : E.Admits m x w) (read : E.code.compressTip m k x w = some (h,as))
    (real : F.real h) (sub : tails E.code.leaves w ⊆ E.code.headLeaves c)
    (s : Short F c d m h) : F.Fin h ∧ h < c ∧ R5ZHullDescent.Below F d h ∧ Domain A F d h := by
  obtain ⟨r,p⟩ := finite b src read real
  have old := old_tags b v r p sub
  have l := below a v r old s
  obtain ⟨u,z,_⟩ := canon a v t e
  exact ⟨r,(compare b.model v e (((R5ZTipTails.head_width b.model v b.leaves).2.2 m).mp width)
    r old).mp s,l,a.hull_dense u z r l⟩

variable [LinearOrder Z] [SizeOf Z] {J : Book Z} {bs : List (Tip Z)} {G : Face Z} {T : Z → Prop}
  {Q : Machine Z X} {bnd y z : Z} {n : ℕ} {r : Pass X Z} {log : List (X × Z)} {u : List (Packet Z)}

theorem room (a : Native A D F E.N S) (b : Frames E F) (i : Domain A F d h) :
    Room E J F (Domain A F d) m h as bs :=
  R5ZTipExtend.room b ((a.basis d).hull_inv a.rules) i ((a.basis d).fin i)

variable (l : Bridge A D F G E.N J.N S T) (g : Bridge D A G F J.N E.N T S)
  (pair : Hull.Coupled A D F G E.N J.N (U A F d) (U D G bnd) P Q)
include l g pair

theorem two_way :
    Align A D F G E.N J.N S T (Domain A F d) (Domain D G bnd) (limit A D P) ∧
    Align D A G F J.N E.N T S (Domain D G bnd) (Domain A F d) (limit D A Q) ∧
    (∀ x y, Graph A D F d P x y ↔ Graph D A G bnd Q y x) := by
  obtain ⟨p,q⟩ := pair.results l g
  exact ⟨pair.align l g,(pair.flip l).align g l,fun _ _ =>
    ⟨fun ⟨i,e⟩ => ⟨(p.seg.result i e).1,p.ret _ i _ e⟩,
     fun ⟨i,e⟩ => ⟨(q.seg.result i e).1,q.ret _ i _ e⟩⟩⟩

/-- 对实际扩表只要求当前成功调用的正确性，不要求失败调用与极限相等。 -/
theorem entry (a : Frames E F) (b : Frames J G) (i : Domain A F d h)
    (src : E.Admits m x w) (read : E.code.compressTip m k x w = some (h,as))
    (go : batch (stage E.code J.code r m n).convertTip as = some (log,bs))
    (run : r.head h = some z) (write : J.code.expandTip m k z bs = some (y,u))
    (ok : limit A D P h = some z) (pool : bs ⊆ J.pool)
    (budget : R5ZTipCompress.demand J.C (J.side.F.values z) ≤ J.fuel)
    (size : J.Ordered bs → sizeOf u < J.fuel) :
    EntryAt E J (Graph A D F d P) m x w y u h as z bs := by
  have p := pair.align l g
  exact R5ZTipExtend.segment_entry a b p.fin p.target p.inv p.seg p.nat src read go run write i
    (ok.trans run.symm) pool budget size

/-- 旧稳定表在严格段外的改动不影响内头，重装后的两头也同在反向图。 -/
theorem extended (a : Native A D F E.N S) {s : X → Option Z}
    (inc : ∀ x, U A F d x → ∀ y, limit A D P x = some y → s x = some y)
    (i : Domain A F d h) :
    limit A D P h = A.head D s h ∧ ∃ y, A.head D s h = some y ∧ Graph D A G bnd Q y h := by
  obtain ⟨p,_,rev⟩ := two_way (E:=E) (J:=J) l g pair
  obtain ⟨y,e,_⟩ := p.seg.out _ i
  have j := table a i inc (fun z u => by obtain ⟨w,k,_⟩ := pair.send.out z u;exact ⟨w,k⟩)
  exact ⟨j,_,j.symm.trans e,(rev h y).mp ⟨i,e⟩⟩
end R5ZTipRoom
