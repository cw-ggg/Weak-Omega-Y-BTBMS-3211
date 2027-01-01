import R5ZTipRoomScope

namespace R5ZTipRoom
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipStruct (Grade Tip Packet Pass batch stage fresh collect)
open R5ZTipOrder (Book Local EntryAt)
open R5ZTipExtend (Frames Room)
open R5ZHullDescent (U Native)
open R5ZTipDepth (Machine limit inner returns resolve)
set_option maxHeartbeats 2300000
variable {X Z : Type} [LinearOrder X] [SizeOf X] {F : Face X} {N : Names X} {c d h : X} {m : ℕ}
  {A : LiftRun X} {D : LiftRun Z} {S : X → Prop} {P : Machine X Z} {E : Book X}

/-- 扩充稳定表仅核本次实际再入的成功项。不给新表在其余地方加条件。 -/
theorem batch_table (a : Native A D F N S) (v : F.Fin c) (t : A.stable c = true)
    (e : F.dense c = some d) (r : Read P F c d) {s : X → Option Z}
    (inc : ∀ z ∈ returns A P c, ∀ y, limit A D P z = some y → s z = some y)
    (out : ∀ z, U A F d z → ∃ y, limit A D P z = some y) :
    (∀ z ∈ returns A P c, U A F d z) ∧
    R5ZTipDepth.Agree (limit A D P) (A.head D s) (inner P c) ∧
    resolve A D P (limit A D P) c = resolve A D P (A.head D s) c := by
  have k := requests a v t e r
  obtain ⟨j,u,_⟩ := canon a v t e
  have g := a.requests j u (P:=P) (h:=c) (fun _ i => ⟨(k _ i).1,(k _ i).2.2.1⟩)
  suffices w : R5ZTipDepth.Agree (limit A D P) (A.head D s) (inner P c) from
    ⟨g,w,R5ZTipDepth.resolve_eq w⟩
  have y := R5ZHullDescent.unchanged (r:=limit A D P) (s:=s) a.lift (P:=P) (h:=c)
    (fun _ i => (k _ i).1) (fun z i => by
      obtain ⟨_,q⟩ := out _ (g z i)
      exact q.trans (inc _ i _ q).symm)
  exact fun _ i => (limit_agree a.lift.drop P D (k _ i).1).trans (y.1 _ i)

variable [LinearOrder Z] [SizeOf Z] {J : Book Z} {G : Face Z} {T : Z → Prop} {Q : Machine Z X}
  {bnd : Z} {f : X → Option Z}

noncomputable def pass (E : Book X) (J : Book Z) (f : X → Option Z) : Pass X Z :=
  ⟨E.C.changeSmall J.C,f⟩

/-- 在收集到的单个子头上检查池，在实际解名结果上检查两项独立预算。 -/
structure Supply (E : Book X) (J : Book Z) (F : Face X) (c d : X) (m : ℕ) (f : X → Option Z) : Prop where
  pool : ∀ {k x w}, (scope E F c d m).tip (.even k x w) → ∀ t ∈ collect w, ∀ n log y,
    (stage E.code J.code (pass E J f) m n).convertTip t = some (log,y) → y ∈ J.pool
  fuel : ∀ {k x w}, (scope E F c d m).tip (.even k x w) → ∀ {h as log bs z y u n},
    E.code.compressTip m k x w = some (h,as) →
    batch (stage E.code J.code (pass E J f) m n).convertTip as = some (log,bs) →
    f h = some z → J.code.expandTip m k z bs = some (y,u) →
    R5ZTipCompress.demand J.C (J.side.F.values z) ≤ J.fuel ∧ (J.Ordered bs → sizeOf u < J.fuel)

variable (a : Native A D F E.N S) (b : Frames E F) (q : Frames J G)
  (l : Bridge A D F G E.N J.N S T) (g : Bridge D A G F J.N E.N T S)
  (pair : Hull.Coupled A D F G E.N J.N (U A F d) (U D G bnd) P Q)
  (v : F.Fin c) (t : A.stable c = true) (e : F.dense c = some d)
  (width : fresh (E.code.headLeaves c) ≤ m)
include a b q l g pair v t e width

/-- 单次成功即可调用，无需给其它树提供目标池或预算。第二份 EntryAt
仍按此次源、目标顺序排列，重装后由反向极限把目标送回源。 -/
theorem finite_entry {k : Grade} {x : X} {w : List (Packet X)} {h : X}
    {as : List (Tip X)} {bs : List (Tip Z)} {log : List (X × Z)} {z y : Z} {u : List (Packet Z)} {n j : ℕ}
    (src : E.Admits m x w) (read : E.code.compressTip m k x w = some (h,as))
    (real : F.real h) (sub : R5ZTipStruct.tails E.code.leaves w ⊆ E.code.headLeaves c)
    (short : Short F c d m h)
    (go : batch (stage E.code J.code (pass E J (R5ZTipDepth.run A D P j)) m n).convertTip as = some (log,bs))
    (run : R5ZTipDepth.run A D P j h = some z) (write : J.code.expandTip m k z bs = some (y,u))
    (pool : bs ⊆ J.pool) (budget : R5ZTipCompress.demand J.C (J.side.F.values z) ≤ J.fuel)
    (size : J.Ordered bs → sizeOf u < J.fuel) :
    Room E J F (Domain A F d) m h as bs ∧
    EntryAt E J (Graph A D F d P) m x w y u h as z bs ∧
    EntryAt E J (fun x y => Graph D A G bnd Q y x) m x w y u h as z bs := by
  have i := (placed a b v t e width src read real sub short).2.2.2
  have p := entry l g pair b q i src read go run write (R5ZTipDepth.success.mpr ⟨_,run⟩) pool budget size
  refine ⟨room a b i,p,?_⟩
  have rev := (two_way (E:=E) (J:=J) l g pair).2.2
  rw [show (fun x y => Graph D A G bnd Q y x) = Graph A D F d P from
    funext fun x => funext fun y => propext (rev x y).symm]
  exact p

theorem order_local (s : Supply E J F c d m f)
    (ok : ∀ h, Domain A F d h → ∀ z, f h = some z → limit A D P h = some z) :
    Local E J (Graph A D F d P) (pass E J f) (scope E F c d m) m where
  small := rfl
  tail := by rintro _ _ ⟨⟨_,i⟩,_⟩;exact i
  tree := tree
  kids := kids
  fees i := (odd i).1
  high i := (odd i).2
  atom i := (even i).2.2.2
  even := by
    intro k x w u h as log bs z y vs n read go run write
    obtain ⟨src,test,sub,_⟩ := even u
    obtain ⟨real,short⟩ := test _ _ read
    have i := (placed a b v t e width src read real sub short).2.2.2
    obtain ⟨budget,size⟩ := s.fuel u read go run write
    refine entry l g pair b q i src read go run write (ok _ i _ run) ?_ budget size
    obtain ⟨_,_,p,_⟩ := Book.packed src k
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans p.read))
    intro z j
    obtain ⟨x,h,_,k⟩ := R5ZTipStruct.batch_member go _ j
    exact s.pool u _ ((p.cover _).mp h) _ _ _ k

/-- 任意统一头预算。图始终取极限，两个比较对象不需要同一结构预算。 -/
theorem finite_local (n : ℕ) (s : Supply E J F c d m (R5ZTipDepth.run A D P n)) :
    Local E J (Graph A D F d P) (pass E J (R5ZTipDepth.run A D P n)) (scope E F c d m) m :=
  order_local a b q l g pair v t e width s (fun _ _ _ z => R5ZTipDepth.success.mpr ⟨_,z⟩)

theorem extended_local {r : X → Option Z} (s : Supply E J F c d m (A.head D r))
    (inc : ∀ h, U A F d h → ∀ z, limit A D P h = some z → r h = some z) :
    Local E J (Graph A D F d P) (pass E J (A.head D r)) (scope E F c d m) m :=
  order_local a b q l g pair v t e width s fun _ i _ p =>
    (extended (E:=E) (J:=J) l g pair a inc i).1.trans p
end R5ZTipRoom
