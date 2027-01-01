import R5ZRaiseImageBTMirror
set_option maxHeartbeats 2300000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRaiseNativeBT (Place Height Bank key_cmp forest_cmp cursor_at suffix_cmp)
open R5ZRenameBTFull (Before cursorAt Trail Ticket Rule Law Head Lead Above Cover past past_num col_mem in_height in_return high_ticket base_step)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r a p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

/-- 一裸查询在保留列上必有响应，离开保留列前先抵达双裸首列。 -/
structure Active (E : Forest) (c : ColAddr) (s : Forward) : Prop where
  first : c.resolve 0 1 = some (outer 1)
  anchor : E.colAt (outer 1) = some doubleRoot
  above : ∀ p, Live s p → 1 < p → ∃ o C, c.resolve 0 p = some o ∧ E.colAt o = some C ∧
    C ≠ [] ∧ trigger true C = none ∧ ∀ e ∈ C, Live s e.1 ∧ 0 < e.1 ∧ e.1 < p

theorem Route.active (e : Route R E F c z s t f) (a : Law F)
    (first : c.resolve 0 1 = some (outer 1)) (anchor : E.colAt (outer 1) = some doubleRoot) : Active E c s := by
  refine ⟨first,anchor,?_⟩
  intro p l h
  obtain ⟨o,w,u,v,g,n,es,x,y,b,m,_,k,_⟩ := e.bank p l (by omega)
  refine ⟨_,_,x,m.source,?_,(k h).1,?_⟩
  · obtain ⟨j,r⟩ := a.nonempty w (col_mem m.target) (by rw [ColAddr.resolve_num y];exact (e.pos l).mpr (by omega))
    rw [Head,parents,m.target] at r
    cases es with
    | nil => contradiction
    | cons => simp [src]
  intro j t
  obtain ⟨w,r,rfl⟩ := List.mem_map.mp t
  exact ⟨b.live _ (m.live _ r),(k h).2 _ r,((m.live _ r).lt.trans_eq m.old.symm).trans_eq (ColAddr.resolve_num x)⟩

theorem resolve_after (u : c.resolve 0 p = some o) (x : ColAddr) : (underCol c x).resolve 0 p = some o := by
  have h := (ColAddr.resolve_spec _ _ _ _).mp u
  exact (ColAddr.resolve_spec _ _ _ _).mpr ⟨(onStack_underCol _ _ _).mpr (.inl h.1),h.2⟩

theorem Active.after (a : Active E c s) (x : ColAddr) : Active E (underCol c x) s := by
  refine ⟨resolve_after a.first _,a.anchor,?_⟩
  intro p l k;obtain ⟨o,C,t,h⟩ := a.above p l k;exact ⟨_,_,resolve_after t _,h⟩

theorem Active.answer (a : Active E c s) (l : Live s p) (h : 1 < p) :
    ∃ q, Live s q ∧ 0 < q ∧ q < p ∧ Edge E (actualKeys E) c (unitQ.map (↑)) p q := by
  obtain ⟨o,C,t,r,n,g,b⟩ := a.above p l h
  obtain ⟨q,H,m,k⟩ := R5ZBTMaterial.reply n (port_none g) (o.num 0)
  obtain ⟨y,i,j⟩ := b _ m
  refine ⟨q,y,i,j,(read_edge _ _ _ _ _).mpr ⟨o,t,?_⟩⟩
  rw [read_g,parents,R5Z.Phys.row,R5Z.Phys.raw,r,Option.getD_some,List.getElem?_map]
  simpa [respond,R5ZSupportBT.whole] using k

theorem Active.toZero (a : Active E c s) (l : Live s p) (h : 0 < p) : GPath E c unitQ p 0 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases (show 1 ≤ p from h).eq_or_lt with rfl|k
    · exact .single ((read_edge _ _ _ _ _).mpr ⟨_,a.first,by
        rw [read_g,parents,R5Z.Phys.row,R5Z.Phys.raw,a.anchor];change [0,0][cursor [Tree.empty,Tree.empty] unitQ]? = some (0 : ℕ);simp [unitQ,cursor,cursor_nil_right]⟩)
    obtain ⟨q,r,t,u,b⟩ := a.answer l k
    exact .head b (ih q u r t)

theorem Active.walk (a : Active E c s) (l : Live s p) (pos : 0 < q) (path : GPath E c unitQ p q)
    (ve : CondV E) : Live s q := by
  induction path with
  | refl => exact l
  | @tail i q _ e ih =>
    have lt := edge_lt ve e
    have h := a.answer (ih (by omega)) (by omega)
    obtain ⟨j,r,_,_,o,x,b⟩ := h
    obtain ⟨w,y,k⟩ := e
    obtain rfl := Option.some.inj (x.symm.trans y)
    rwa [← Option.some.inj (b.symm.trans k)]

theorem Active.atPositive (a : Active E c s) (l : Live s p) (h : 0 < p)
    (r : c.resolve 0 p = some o) : R5ZRenameBTFull.StrongAt E o := by
  rcases (show 1 ≤ p from h).eq_or_lt with rfl|k
  · obtain rfl := Option.some.inj (r.symm.trans a.first)
    exact ⟨_,a.anchor,by decide,rfl⟩
  obtain ⟨_,C,t,e,n,g,_⟩ := a.above p l k
  obtain rfl := Option.some.inj (t.symm.trans r)
  exact ⟨C,e,n,port_none g⟩
end R5ZRaiseImageBT
