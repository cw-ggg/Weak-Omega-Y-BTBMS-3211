import R5ZCantorLiftFrontierMatch
import R5ZFrontTipRoomNative
import R5ZFrontTipRoomJoint
/-! Recover the original, unshifted graph entry of a successful even tip.
Both packet dictionaries are the ones in the computation. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipOrder (Book All Local Shift)
open R5ZTipStruct (Tip Scope Packed stage)
variable {α β : Type} [LinearOrder α] [LinearOrder β] [SizeOf α] [SizeOf β]
  {A : Book α} {D : Book β} {G : α → β → Prop}
  {f : R5ZTipStruct.Pass α β} {p : Scope α} {m n : ℕ}

theorem packed {k x w y v h z log as bs}
    (s : R5ZTipOrder.Preserves (· < ·) (· < ·) G) (a : Local A D G f p m)
    (ok : p.tip (.even k x w)) (e : A.code.compressTip m k x w = some (h,as))
    (c : R5ZTipStruct.batch (stage A.code D.code f m n).convertTip as = some (log,bs))
    (b : f.head h = some z) (d : D.code.expandTip m k z bs = some (y,v)) :
    Packed A.code m k x w h as ∧ Packed D.code m k y v z bs ∧ G h z ∧
    (∀ i, i ∈ A.code.headLeaves h ↔ i ∈ D.code.headLeaves z) ∧ as ⊆ A.pool ∧ D.Admits m y v := by
  have t := a.even ok e c b d
  obtain ⟨_,_,l,o,i,_⟩ := Book.packed t.src k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (l.read.symm.trans e))
  have ord : D.Ordered bs := by
    refine ⟨t.pool,R5ZTipStruct.batch_order c o.2 ?_⟩
    intro u j v q lt _ _ _ _ r₁ r₂
    exact (R5ZTipOrder.convert a a s (a.atom ok u ((l.cover u).mp j))
      (a.atom ok v ((l.cover v).mp q)) r₁ r₂).1.mp lt
  have len := (R5ZFrontTipRoom.call s a ok l.read c b d (le_refl _)).2.2.length_eq
  have high : ∀ i, m ≤ i → (i ∈ D.code.headLeaves z ↔ i < m + bs.length) := by
    intro j hj; rw [←t.names,l.high j hj,len]
  obtain ⟨v',u⟩ := R5ZTipCompress.unpack (F:=D.side.F) (key:=D.cost) D.native.ready k
    t.values t.back (List.pairwise_map.mp (Book.sorted ord)) high
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (u.write.symm.trans d))
  obtain ⟨_,_,r,_,j,_⟩ := Book.packed (t.dst ord) k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (r.read.symm.trans u.read))
  exact ⟨l,u,t.natural o ord _ _ o ord len m le_rfl id
    ⟨fun _ _ => rfl,strictMono_id,fun a _ _ q w => ⟨a,rfl,q,w⟩⟩ _ _ i j,t.names,o.1,t.dst ord⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
