import R5ZRaisedBTCompare
set_option maxHeartbeats 2000000
namespace R5ZRaisedBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5Z.Cantor
open R5Z.Cantor.Codec (forests forest_ready)
open R5ZTreeBT (T packet Ready packets depth)
abbrev Book := Named.Books Forest Forest
variable {n : ℕ} {ws us : List Layer} {xs : List Forest} {b : Book} {d e : Forest}

structure Charged (b : Book) (w : Layer) (x : Forest) : Prop where
  ready : Ready w
  back : Named.demoteOne forests b x = some (packet w)
  price : ∃ a z, Named.Matched forests B b (packet w) a ∧ R5Z.ChargeLabel.Valid b.old.length a ∧
    x = B.raw z ∧ B.rank z = (R5Z.ChargeLabel.table b.old.length).val a

theorem price_order (q : Named.BookOrder forests B b) : Preserves (Charged b) := by
  refine ⟨fun _ _ r => r.ready,?_⟩
  intro u x v y g h
  obtain ⟨a,i,l,k,rfl,f⟩ := g.price
  obtain ⟨c,j,r,s,rfl,t⟩ := h.price
  rw [q.order l r k s,← f,← t,q.native]

structure Batch (n : ℕ) (ws : List Layer) : Prop where
  depth : ∀ w ∈ ws, Named.height (packet w) ≤ n
  ready : ∀ w ∈ ws, Ready w
  nonempty : ∀ w ∈ ws, packet w ≠ R5ZTreeBT.nilT

theorem batch (u : Supplied d) : Batch (depth d) (lifted d).2 :=
  ⟨fun _ m => R5ZTreeBT.depth_spec u m, fun _ m => R5ZTreeBT.prepared u m,
    fun _ m t => R5ZTreeBT.packets_pos u (List.mem_map.mpr ⟨_,m,t⟩)⟩

theorem Batch.add {m : ℕ} (l : Batch n ws) (r : Batch m us) : Batch (max n m) (ws ++ us) := by
  constructor <;> intro w h <;> rcases List.mem_append.mp h with a|a
  · exact (l.depth w a).trans (le_max_left _ _)
  · exact (r.depth w a).trans (le_max_right _ _)
  · exact l.ready w a
  · exact r.ready w a
  · exact l.nonempty w a
  · exact r.nonempty w a

theorem Batch.ok (h : Batch n ws) : Named.Admissible B n (ws.map packet) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t m;obtain ⟨w,l,rfl⟩ := List.mem_map.mp m;exact h.depth _ l
  · intro x m;obtain ⟨t,l,y⟩ := List.mem_flatMap.mp m
    obtain ⟨w,a,rfl⟩ := List.mem_map.mp l;exact (h.ready _ a).native _ y
  intro t m;obtain ⟨w,l,rfl⟩ := List.mem_map.mp m;exact (h.ready _ l).ordered

def directory (n : ℕ) (ws : List Layer) := Named.books forests n (ws.map packet)
def prices (n : ℕ) (ws : List Layer) := Named.promote forests n (ws.map packet)

theorem Batch.run (h : Batch n ws) :
    Named.BookOrder forests B (directory n ws) ∧
    ∃ xs, prices n ws = some xs ∧ Paired (Charged (directory n ws)) ws xs := by
  obtain ⟨us,g,z⟩ := Named.indexed forest_ready h.ok.toInput
  have k := z.fit forest_ready.toCorrect Named.forests_order h.ok.depth h.ok.ordered
  obtain ⟨xs,e⟩ := forest_ready.toCorrect.layers k
  refine ⟨⟨forest_ready.toCorrect,Named.forests_order,z.valid,z.high_order⟩,xs,
    by rw [prices,Named.promote,g,Option.bind_some,e],?_⟩
  obtain ⟨l,a⟩ := List.forall₂_iff_get.mp (List.forall₂_map_left_iff.mp z.paired)
  obtain ⟨r,c⟩ := List.forall₂_iff_get.mp (Table.map_iff.mp e)
  refine List.forall₂_iff_get.mpr ⟨l.trans r,fun i v t => ?_⟩
  have j : i < us.length := by omega
  obtain ⟨va,b⟩ := k _ (List.getElem_mem j)
  have f : Named.Matched forests B (directory n ws) (packet ws[i]) us[i] :=
    ⟨a i v j,(h.ready _ (List.getElem_mem v)).native⟩
  have y := Named.recover forest_ready.toCorrect f va z.valid z.high_order b (c i j t)
  obtain ⟨o,p,eq,_⟩ := forest_ready.toCorrect.place va b
  have x : xs[i] = B.raw o := Option.some.inj ((c i j t).symm.trans p)
  refine ⟨⟨h.ready _ (List.getElem_mem v),y,_,_,f,va,x,eq⟩,?_⟩
  change Positive xs[i];rw [x];apply native_pos o
  intro em
  change Named.demoteOne forests _ xs[i] = _ at y
  rw [x,show B.raw o = Tree.empty from em,R5ZTreeBT.empty] at y
  exact h.nonempty _ (List.getElem_mem v) (Option.some.inj y.symm)

end R5ZRaisedBT
