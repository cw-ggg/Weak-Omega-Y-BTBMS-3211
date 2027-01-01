import R5ZRaiseImageBTValues
set_option maxHeartbeats 2100000
namespace R5ZRaiseImageBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZRaisedBT R5ZRaiseDescBT
open R5ZTreeBT (book depth raiseHead)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5ZRenameBT (On Graph Result)
variable {d e y z : Forest} {S : List Forest} {w : List Forest} {b : Book}
open R5ZTreeBT (packet)
variable {l : Layer} {ls : List Layer} {xs : List Forest}

theorem tags (q : Legal b) (p : Charged b l y) :
    (∀ i < b.old.length, forests.tag i ∈ leaves (forests.read y).term ↔
      ∃ x ∈ Named.values (packet l), ∃ a ∈ leaves (forests.read x).term, b.old[i]? = some a) ∧
    (∀ i, forests.tag (b.old.length+i) ∈ leaves (forests.read y).term ↔
      ∃ h ∈ Named.heads (packet l), b.high[i]? = some h) := by
  obtain ⟨a,z,h,v,rfl,r⟩ := p.price
  obtain ⟨x,_,t,_,e⟩ := forests_ok.place v le_rfl
  obtain rfl := B.unique (r.trans t.symm)
  have j (i) : forests.tag i ∈ leaves (forests.read (B.raw z)).term ↔
      i ∈ leaves (R5Z.ChargeLabel.write b.old.length a).term := by
    rw [forests_ok.exact e]
    exact ⟨by rintro ⟨_,k,w,_⟩;rwa [forest_ready.tag_order.injective w],
      fun k => ⟨_,k,rfl,forests_ok.index _⟩⟩
  exact ⟨fun i k => (j i).trans ((v.low_members k).trans
    (Named.Assigned.low forests_ok q.order.old h.1 h.2 i)),
    fun i => (j _).trans ((v.high i).trans (h.1.high q.order.high i))⟩

theorem actual_tag (a : forests.directory xs = labels (b.old.length+b.high.length))
    (p : Paired (Charged b) ls xs) {i : ℕ} (k : i < b.old.length+b.high.length) :
    ∃ l ∈ ls, ∃ x, Charged b l x ∧ forests.tag i ∈ leaves (forests.read x).term := by
  have t : forests.tag i ∈ forests.directory xs := by rw [a];exact label_mem.mpr ⟨i,k,rfl⟩
  obtain ⟨z,m,v⟩ := Table.inside.mp t
  obtain ⟨x,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨l,w,r,_⟩ := Table.memberRight p j
  exact ⟨l,w,x,r,v⟩

theorem used {t : R5ZTreeBT.T} {a : R5Z.ChargeLabel.Layer} (q : Legal b)
    (f : Named.Assigned forests b t a) : Named.heads t ⊆ b.high ∧
    ∀ x ∈ Named.values t, leaves (forests.read x).term ⊆ b.old := by
  induction f with
  | tail e => exact ⟨List.nil_subset _,List.forall_mem_singleton.mpr (fun _ m => Table.accepts_iff.mp ⟨_,e⟩ _ m)⟩
  | node k _ _ l r =>
    refine ⟨?_,List.forall_mem_append.mpr ⟨l.2,r.2⟩⟩
    intro y m;rcases List.mem_cons.mp m with rfl|m
    · exact List.mem_of_getElem? ((Table.lookup q.order.high).mp k)
    exact (List.mem_append.mp m).elim (fun h => l.1 h) (fun h => r.1 h)

theorem directory_eq (q : Legal b) (a : forests.directory xs = labels (b.old.length+b.high.length))
    (p : Paired (Charged b) ls xs) (s : ∀ l ∈ ls, Solid l) : directory (cost ls) ls = b := by
  have h := Named.covers forest_ready (batch_of_solid s).ok.toInput
  have part (l) (m : l ∈ ls) : Named.heads (packet l) ⊆ b.high ∧
      ∀ x ∈ Named.values (packet l), leaves (forests.read x).term ⊆ b.old := by
    obtain ⟨_,_,r,_⟩ := Table.memberLeft p m
    obtain ⟨_,_,f,_⟩ := r.price
    exact used q f.1
  unfold directory
  apply congrArg₂ Named.Books.mk (x:=(Named.books forests (cost ls) (ls.map packet)).high)
    (x':=b.high) (y:=(Named.books forests (cost ls) (ls.map packet)).old) (y':=b.old)
  · apply List.Pairwise.eq_of_mem_iff h.high_order q.order.high
    intro d;rw [h.high]
    constructor
    · intro m;obtain ⟨_,j,k⟩ := List.mem_flatMap.mp m
      obtain ⟨l,t,rfl⟩ := List.mem_map.mp j;exact (part l t).1 k
    intro m
    obtain ⟨i,r⟩ := List.mem_iff_getElem?.mp m
    have k := (List.getElem?_eq_some_iff.mp r).1
    obtain ⟨l,t,_,g,j⟩ := actual_tag a p (Nat.add_lt_add_left k b.old.length)
    obtain ⟨x,v,e⟩ := ((tags q g).2 i).mp j
    obtain rfl := Option.some.inj (e.symm.trans r)
    exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem t,v⟩
  apply List.Pairwise.eq_of_mem_iff h.valid.order q.order.old.order
  intro d;rw [h.old,Codec.directory,Table.inside]
  constructor
  · rintro ⟨_,j,k⟩;obtain ⟨x,i,rfl⟩ := List.mem_map.mp j
    obtain ⟨_,g,e⟩ := List.mem_flatMap.mp i
    obtain ⟨l,t,rfl⟩ := List.mem_map.mp g;exact (part l t).2 x e k
  intro m
  obtain ⟨i,r⟩ := List.mem_iff_getElem?.mp m
  have k := (List.getElem?_eq_some_iff.mp r).1
  obtain ⟨l,t,_,g,j⟩ := actual_tag a p (k.trans_le (Nat.le_add_right _ _))
  obtain ⟨x,v,_,u,e⟩ := ((tags q g).1 i k).mp j
  obtain rfl := Option.some.inj (e.symm.trans r)
  exact ⟨_,List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem t,v⟩),u⟩
end R5ZRaiseImageBT
