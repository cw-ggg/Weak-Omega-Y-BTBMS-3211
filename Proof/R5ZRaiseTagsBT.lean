import R5ZRaiseTagsBTExact
set_option maxHeartbeats 2200000
namespace R5ZRaiseTagsBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (packet tree book packets raiseHead)
open R5Z.Cantor (Named B Codec)
open R5Z.Cantor.Codec (forests forest_ready)
open R5Z.Cantor.Queries (Tagged)
open R5ZHeadWF (bFace)
variable {b : Book} {d e h x y : Forest} {w : Layer}
open R5Z.Cantor (leaves)
open R5ZRaiseDescBT (Stable rank)

/-- 任一实价的第 i 标签来自本片普通尾或本片实际节点头。并册也成立。 -/
theorem price_iff (o : Named.BookOrder forests B b) (r : Charged b w x) (i : ℕ) :
    forests.tag i ∈ leaves (forests.read x).term ↔
      (∃ v ∈ Named.values (packet w), ∃ a ∈ leaves (forests.read v).term, b.old[i]? = some a) ∨
      ∃ j, (∃ h ∈ Named.heads (packet w), b.high[j]? = some h) ∧ i = b.old.length+j := by
  obtain ⟨a,z,m,k,rfl,q⟩ := r.price
  obtain ⟨v,t,f,_⟩ := Codec.forests_ok.place k le_rfl
  obtain rfl := B.unique (q.trans f.symm)
  rw [Codec.forests_ok.layer_member k le_rfl t,← m.1.low o.correct o.old m.2]
  constructor
  · rintro ⟨j,h,e,_⟩
    obtain rfl := Codec.forests_ok.tag_inj e
    exact h.imp_right (fun ⟨l,p,a⟩ => ⟨_,(m.1.high o.high l).mp p,a⟩)
  intro h
  exact ⟨_,h.imp_right (fun ⟨l,p,a⟩ => ⟨_,(m.1.high o.high l).mpr p,a⟩),rfl,forest_ready.index _⟩

theorem pricedAt (a : Raised b d y) (i : ℕ) (m : i < (lifted d).2.length) :
    ∃ x, (vals y)[i]? = some x ∧ Charged b (lifted d).2[i] x ∧ Positive x ∧
      B.score x < R5Z.Cantor.Small.limit := by
  obtain ⟨l,p⟩ := List.forall₂_iff_get.mp (scans a).2
  have k : i < (vals y).length := l ▸ m
  exact ⟨_,List.getElem?_eq_getElem k,(p i m k).1,(p i m k).2,(prices a (List.getElem_mem k)).2.2⟩

/-- 两类递归参数和两类直接转写输入同时来自单头实际运行。 -/
theorem run (u : bFace.Fin d) :
    ∃ y, raiseHead d = some y ∧ Raised (book d) d y ∧ encode d = some (scanLetters y) ∧
      Installed (book d) d (scanLetters y) ∧ joinLetters (scanLetters y) = y ∧
      (∀ x ∈ (book d).old, ∃ i, x = forests.tag i ∧ forests.index x = some i ∧
        forests.moveSmall Codec.words x = some (Codec.words.tag i)) ∧
      (∀ h ∈ (book d).high, bFace.Fin h ∧ h < d ∧ rank h < rank d) ∧
      Named.SmallTails B ((scanLetters y).map tree) ∧
      (∀ h, Calls d (scanLetters y) h → bFace.Fin h ∧ (¬ Stable d → rank h < rank d)) := by
  obtain ⟨y,g,a⟩ := raise u.1.1
  obtain ⟨v,j⟩ := R5ZRaiseNativeBT.read a u.1
  have e := encode_iff.mpr ⟨u.1,y,g,R5ZRaiseNativeBT.interior a u.1,rfl⟩
  exact ⟨_,g,a,e,v,j,fun _ m => indexed (old u) m,
    fun _ m => ⟨high u m,(R5ZRaiseDescBT.highRank u.1.1 m).2⟩,smallTails a u.1,
    fun _ m => ⟨calls a u m,fun f => (R5ZRaiseDescBT.encoded e f m).2⟩⟩
end R5ZRaiseTagsBT
