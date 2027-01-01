import R5ZRaiseNativeBTEntry
set_option maxHeartbeats 2200000
namespace R5ZRaiseNativeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRenameBTFull (Head past past_num past_cols past_slot head_front zone_lead)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

/-- 各片中的首父只能是挂点或片内位置。 -/
theorem put_heads {w : Layer} (l : p < r) (shape : R5ZTreeBT.Blocks w) :
    ∀ C ∈ putLayer r p w, ∃ q, C.head?.map Prod.fst = some q ∧ (q = p ∨ r ≤ q) := by
  obtain ⟨es,v⟩ := w
  induction es generalizing r with
  | nil =>
    intro C m;obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    cases a with
    | nil => exact ⟨p,rfl,.inl rfl⟩
    | cons e a => rw [paint_cons];exact ⟨e.1+r,rfl,.inr (Nat.le_add_left _ _)⟩
  | cons d es ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp shape.2
    rw [put_cons]
    intro C m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨p,rfl,.inl rfl⟩
    rcases List.mem_append.mp m with m|m
    · have z := R5ZTreeBT.high_shift (show r-1 < r by omega) h _ m
      cases C with
      | nil => contradiction
      | cons x xs => exact ⟨x.1,rfl,.inr (by have : r-1+1 ≤ x.1 := of_decide_eq_true z;omega)⟩
    obtain ⟨q,e,a⟩ := ih (by omega) ⟨shape.1,t⟩ _ m
    exact ⟨q,e,a.imp_right fun b => by omega⟩

theorem source_lead (a : InL E) (l : p < c.num 0) (h : 0 < as.length)
    (x : (localSuffix E c).cols = as ++ cs)
    (heads : ∀ C ∈ as, ∃ q, C.head?.map Prod.fst = some q ∧ (q = p ∨ c.num 0 ≤ q)) :
    Base E (past c as.length) ((past c as.length).num 0-1) p := by
  apply (R5ZRenameBTFull.band_lead (r:=c.num 0) (by rw [past_num];omega) _ l).1.path
  intro i m v
  rw [past_num] at v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le m
  have n : k < as.length := by omega
  have eq : E.colAt (past c k) = some as[k] :=
    past_slot (by rw [x,List.getElem?_append_left n,List.getElem?_eq_getElem n])
  obtain ⟨q,e,hq⟩ := heads _ (List.getElem_mem n)
  have u : Head E (past c k) q := by
    rw [Head,parents,eq,Option.getD_some,List.getElem?_map,← List.head?_eq_getElem?];exact e
  refine ⟨past c k,q,?_,u,by rw [← past_num];exact parent_lt a.1 u,hq⟩
  rw [← past_num];exact same_resolve _ (Nat.add_lt_add_left n c.col)

theorem Entry.skip (e : Entry R E F c z s t f) (l : Live s p) (a : InL E) (b : InL Y)
    (x : (localSuffix E c).cols = as ++ cs)
    (heads : ∀ C ∈ as, ∃ q, C.head?.map Prod.fst = some q ∧ (q = p ∨ c.num 0 ≤ q))
    (y : (localSuffix F z).cols = paintAll (z.num 0) (f p) Y.cols ++ ds)
    (hx : 0 < as.length) (hy : 0 < Y.cols.length) (ex : Exit p cs) (ey : Exit (f p) ds) :
    Entry R E F (past c as.length) (past z Y.cols.length) (skip s as.length) (skip t Y.cols.length) f ∧
    (localSuffix E (past c as.length)).cols = cs ∧ (localSuffix F (past z Y.cols.length)).cols = ds := by
  have v : (localSuffix E (past c as.length)).cols = cs := by rw [past_cols,x,List.drop_left]
  have w : (localSuffix F (past z Y.cols.length)).cols = ds := by
    rw [past_cols,y];simp [paintAll]
  have j := (zone_lead b ((e.link.live l).lt.trans_eq e.new.symm) y hy le_rfl).1
  refine ⟨⟨e.bank.skip _ _,e.link.skip _ _,by simp [past_num,e.old,R5ZZoneBTRun.skip],
    by simp [past_num,e.new,R5ZZoneBTRun.skip],e.anchor.next ⟨by simp,by simp [R5ZZoneBTRun.skip],
      fun _ h => h.append _,fun _ _ => rfl⟩ _,p,l.append _,
    source_lead a (l.lt.trans_eq e.old.symm) hx x heads,j,?_,?_⟩,v,w⟩
  · intro q h;exact (ex _ (v ▸ head_front h)).le
  intro i o q h path r
  exact (j.split _ _ path r).imp_right fun ⟨a,g,t⟩ => ⟨a,g,(ey _ (w ▸ head_front h)).trans_le t⟩
end R5ZRaiseNativeBT
