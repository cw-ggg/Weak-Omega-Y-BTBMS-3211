import R5ZRaiseImageBTLow
import R5ZGraftBT
set_option maxHeartbeats 2100000
namespace R5ZRaiseImageBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZRaisedBT R5ZRaiseDescBT
open R5ZTreeBT (book depth raiseHead)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5ZRenameBT (On Graph Result)
variable {d e y z : Forest} {S : List Forest} {w : List Forest} {b : Book}

/-- 高册只要求严格递增且各名都是实头，先不要求任何反装结果。 -/
structure Legal (b : Book) : Prop where
  order : Named.BookOrder forests B b
  real : ∀ h ∈ b.high, RealHead h

open R5ZTreeBT (T packet unpack)

theorem match_layer {a : R5Z.ChargeLabel.Layer} (q : Legal b)
    (v : R5Z.ChargeLabel.Valid b.old.length a)
    (k : ∀ i ∈ R5Z.Charge.trace a, i < b.high.length) :
    ∃ t : T, Named.Matched forests B b t a ∧ ∀ h ∈ Named.heads t, h ∈ b.high := by
  induction v with
  | @low l p r =>
    let z := R5Z.ChargeLabel.sized (number l)
    obtain ⟨s,e⟩ := (Table.expand_iff (w:=b.old) (t:=z)).mpr r
    have t : Normal B.score s.term := (Across.change e).lawful q.order.old.back p
    obtain ⟨x,m,_⟩ := forests_ok.write s t
    obtain ⟨u,j,a⟩ := (Table.roundtrip q.order.old.order (forests.read (forests.write s)) z).mpr
      ⟨s,e,(forests_ok.fixed_write t).symm⟩
    have h : parts u.term = l := by rw [a];exact parts_number l
    have f : Named.Assigned forests b (.tail (forests.write s)) (.low l) := by
      have g := Named.Assigned.tail (C:=forests) (w:=b) j
      rw [h] at g;exact g
    exact ⟨_,⟨f,List.forall_mem_singleton.mpr ⟨x,m.symm⟩⟩,by simp [Named.heads]⟩
  | @tree i a c _ _ _ _ u v =>
    change ∀ j ∈ i :: (R5Z.Charge.trace a ++ R5Z.Charge.trace c), _ at k
    obtain ⟨r,h⟩ := List.forall_mem_cons.mp k
    obtain ⟨x,y⟩ := List.forall_mem_append.mp h
    obtain ⟨s,⟨ga,na⟩,sa⟩ := u x
    obtain ⟨t,⟨gc,nc⟩,sc⟩ := v y
    exact ⟨_,⟨.node ((Table.lookup q.order.high).mpr (List.getElem?_eq_getElem r)) ga gc,
      List.forall_mem_append.mpr ⟨na,nc⟩⟩,
      List.forall_mem_cons.mpr ⟨List.getElem_mem r,List.forall_mem_append.mpr ⟨sa,sc⟩⟩⟩

theorem price_inverse (q : Legal b) (x : B.point)
    (sub : leaves (forests.read (B.raw x)).term ⊆ labels (b.old.length + b.high.length)) :
    ∃ l : Layer, Charged b l (B.raw x) ∧ R5ZGraftBT.Prepared l ∧
      ∀ h ∈ Named.heads (packet l), h ∈ b.high := by
  have small := (forests_ok.safe x).mpr (fun _ m => by
    obtain ⟨i,_,rfl⟩ := label_mem.mp (sub m)
    exact ⟨_,rfl,forests_ok.index i⟩)
  obtain ⟨a,_,v,r,_,write⟩ := forests_ok.layer small b.old.length
  have bound (i) (m : i ∈ R5Z.Charge.trace a) : i < b.high.length := by
    have y := (forests_ok.layer_member v le_rfl (write _ le_rfl) (forests.tag (b.old.length+i))).mpr
      ⟨_,.inr ⟨_,m,rfl⟩,rfl,forests_ok.index _⟩
    obtain ⟨j,l,e⟩ := label_mem.mp (sub y)
    rw [forest_ready.tag_order.injective e] at l;omega
  obtain ⟨t,h,k⟩ := match_layer q v bound
  have f : R5ZGraftBT.Form t := ⟨fun _ m => q.real _ (k _ m),h.2⟩
  have p := R5ZGraftBT.prepared f ((q.order.ordered h).mpr v)
  have back := Named.recover forests_ok h v q.order.old q.order.high le_rfl (write _ le_rfl)
  refine ⟨unpack t,⟨p.data,by rw [f.shape.inverse];exact back,?_⟩,p,?_⟩
  · rw [f.shape.inverse];exact ⟨a,x,h,v,rfl,r⟩
  rw [f.shape.inverse];exact k
end R5ZRaiseImageBT
