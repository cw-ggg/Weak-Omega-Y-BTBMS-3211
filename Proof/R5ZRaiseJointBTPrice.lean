import R5ZRaiseJointBTLabel
set_option maxHeartbeats 2200000
namespace R5ZRaiseJointBT
open BTBMS (Forest)
open R5Z.Cantor R5Z.Cantor.Codec R5ZRaisedBT R5ZZoneBTRun
open R5ZTreeBT (book depth packet)
open R5ZRaiseImageBT (labels label_mem)
variable {b c : Book} {d e x y : Forest} {a : Layer} {ts : List Layer} {xs ys : List Forest}

/-- 分别对两段取有序并，同一头重复出现只占一个位置。 -/
def unite (b c : Book) : Book :=
  ⟨((b.high ++ c.high).insertionSort (· ≤ ·)).dedup,((b.old ++ c.old).insertionSort (· ≤ ·)).dedup⟩

theorem union (u : Batch (depth d) (lifted d).2) (v : Batch (depth e) (lifted e).2) :
    common d e = unite (book d) (book e) := by
  have p : Named.Covers B forests ((lifted d).2.map packet) (book d) := Named.covers forest_ready u.ok.toInput
  have q : Named.Covers B forests ((lifted e).2.map packet) (book e) := Named.covers forest_ready v.ok.toInput
  have r : Named.Covers B forests (((lifted d).2 ++ (lifted e).2).map packet) (common d e) :=
    Named.covers forest_ready (u.add v).ok.toInput
  have ord (l : List Forest) : (l.insertionSort (· ≤ ·)).dedup.Pairwise (· < ·) :=
    List.Pairwise.imp₂ (fun _ _ k n => lt_of_le_of_ne k n)
      ((List.pairwise_insertionSort _ _).sublist (List.dedup_sublist _)) (List.nodup_dedup _)
  apply congrArg₂ Named.Books.mk (x:=(common d e).high) (y:=(common d e).old)
  · apply List.Pairwise.eq_of_mem_iff r.high_order (ord _)
    intro h;rw [r.high,List.map_append,List.flatMap_append,List.mem_dedup,List.mem_insertionSort,
      List.mem_append,List.mem_append,p.high,q.high]
  apply List.Pairwise.eq_of_mem_iff r.valid.order (ord _)
  intro h;rw [r.old,List.map_append,List.flatMap_append,List.mem_dedup,List.mem_insertionSort,
    List.mem_append,p.old,q.old,R5ZTreeSB.dir_append]

theorem extensions (u : Batch (depth d) (lifted d).2) (v : Batch (depth e) (lifted e).2) :
    Extension (book d) (common d e) ∧ Extension (book e) (common d e) := by
  have o : Named.BookOrder forests B (common d e) := (u.add v).run.1
  refine ⟨⟨u.run.1,o,?_,?_⟩,⟨v.run.1,o,?_,?_⟩⟩ <;> intro x m <;>
    simp only [union u v,unite,List.mem_dedup,List.mem_insertionSort,List.mem_append,m,true_or,or_true]

abbrev tags (b : Book) := labels (b.old.length+b.high.length)

theorem Extension.value (h : Extension b c) (p : Charged b a x) (q : Charged c a y) :
    R5ZRenameBT.Related (tags b) (relabel b c) x y := by
  obtain ⟨i,s,r,l,rfl,m⟩ := p.price
  obtain ⟨j,t,z,k,rfl,n⟩ := q.price
  obtain ⟨s',_,l',_,g⟩ := forests_ok.place l le_rfl
  obtain ⟨t',_,k',_,f⟩ := forests_ok.place k le_rfl
  obtain rfl := B.unique (l'.trans m.symm)
  obtain rfl := B.unique (k'.trans n.symm)
  rw [Encoded,l.written] at g;rw [Encoded,k.written] at f
  refine ⟨⟨_,rfl⟩,⟨_,rfl⟩,?_⟩
  apply ((g.reverse.compose (h.across r z p.ready.ordered)).compose f).sub
  rintro _ _ ⟨j,⟨i,u,v⟩,w⟩
  refine ⟨label_mem.mpr ⟨i,?_,u.symm⟩,TaggedMap.exec ⟨_,_,u,w,v⟩⟩
  rcases cases_index h v with ⟨_,t,_⟩|⟨_,_,_,rfl,_,t,_⟩
  · exact (List.getElem?_eq_some_iff.mp t).1.trans_le (Nat.le_add_right _ _)
  exact Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp t).1 _

theorem Extension.values (h : Extension b c) (p : Paired (Charged b) ts xs)
    (q : Paired (Charged c) ts ys) : List.Forall₂ (R5ZRenameBT.Related (tags b) (relabel b c)) xs ys := by
  induction p generalizing ys with
  | nil => cases q;exact .nil
  | cons k _ ih => cases q with | cons j a => exact .cons (h.value k.1 j.1) (ih a)
end R5ZRaiseJointBT
