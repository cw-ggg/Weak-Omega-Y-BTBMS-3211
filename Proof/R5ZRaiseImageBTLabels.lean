import R5ZRaiseImageBTClear
set_option maxHeartbeats 2100000
namespace R5ZRaiseImageBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZRaisedBT R5ZRaiseDescBT
open R5ZTreeBT (book depth raiseHead)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5ZRenameBT (On Graph Result)
variable {d e y z : Forest} {S : List Forest} {w : List Forest} {b : Book}

/-- 有序使用全部低名，不接受独立跳号的上层名表。 -/
abbrev labels (n : ℕ) := (List.range n).map forests.tag

theorem label_mem {n : ℕ} : y ∈ labels n ↔ ∃ j < n, forests.tag j = y := by
  simp [labels]

theorem high_on (v : Table.Valid B.score S) : On (labels S.length) (forests.high S) := by
  constructor
  · intro a m
    obtain ⟨i,t,rfl⟩ := label_mem.mp m
    exact ⟨S[i],by rw [Codec.high,forests_ok.index,Option.bind_some,List.getElem?_eq_getElem t],v.fixed _ (List.getElem_mem _)⟩
  intro a b x y ma mb l r lt
  obtain ⟨i,_,rfl⟩ := label_mem.mp ma
  obtain ⟨j,_,rfl⟩ := label_mem.mp mb
  rw [Codec.high,forests_ok.index,Option.bind_some] at l r
  exact (Table.lookup_lt v.order l r).mp (forest_ready.tag_order.lt_iff_lt.mp lt)

theorem high_graph (v : Table.Valid B.score S) (h : Graph (labels S.length) (forests.high S) y z) :
    z ∈ S ∧ forests.low S z = some y := by
  obtain ⟨m,r⟩ := h
  obtain ⟨i,_,rfl⟩ := label_mem.mp m
  rw [Codec.high,forests_ok.index,Option.bind_some] at r
  exact ⟨List.mem_of_getElem? r,by rw [Codec.low,(Table.lookup v.order).mpr r,Option.map_some]⟩

theorem expand (v : Table.Valid B.score S) (u : RealHead d) (a : atoms d = labels S.length)
    (c : ClearPairs d.cols.tail) : ∃ e, R5ZZoneBTRun.rename (forests.high S) d = some e ∧
      RealHead e ∧ ClearPairs e.cols.tail ∧ atoms e = S ∧ lower e = some d ∧
      (values e).length = (values d).length := by
  have h := high_on v
  obtain ⟨e,r,_,g⟩ := R5ZRenameBTFull.renamed u.1 (show On (atoms d) (forests.high S) by rw [a];exact h)
  have t := tail_align u.1.1 r
  have clr := (aligned_clear t (root_link.push 1) ⟨0,rfl⟩ rfl).mp c
  rw [a] at r
  have eq : atoms e = S := by
    have ord := forest_ready.valid r.native;rw [support_eq] at ord
    apply List.Pairwise.eq_of_mem_iff ord.order v.order
    intro z;rw [r.support,a]
    constructor
    · rintro ⟨_,_,b⟩;exact (high_graph v b).1
    intro m
    obtain ⟨i,k⟩ := List.mem_iff_getElem?.mp m
    have j := label_mem.mpr ⟨i,(List.getElem?_eq_some_iff.mp k).1,rfl⟩
    exact ⟨_,j,j,by rw [Codec.high,forests_ok.index,Option.bind_some,k]⟩
  have l : (values e).mapM (forests.rename (forests.low S)) = some (values d) := by
    apply Table.map_iff.mpr
    have q := r.pairs
    generalize values d = xs at q ⊢
    generalize values e = ys at q ⊢
    induction q with
    | nil => exact .nil
    | cons k _ ih => exact .cons (k.inverse (fun _ _ w => (high_graph v w).2)) ih
  refine ⟨e,r.run,g u,clr,eq,?_,r.pairs.length_eq.symm⟩
  rw [R5ZRenameBT.lower_eq,eq,R5ZZoneBTRun.rename,l,Option.bind_some,r.change.back]
end R5ZRaiseImageBT
