import R5ZRaiseImageBT
import R5ZRaiseTagsBT
/-! 两段下标的证明沿用 R5ZRaiseJointYLabel 的首项吸收论证。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZRaiseJointBT
open BTBMS (Forest)
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZRaisedBT
open R5ZRaiseImageBT (labels label_mem)
variable {b c : Book} {i j : ℕ} {x y : Forest}

/-- 旧名在前，高名在后。共同册可含本头未用的名。 -/
def reindex (b c : Book) (i : ℕ) : Option ℕ :=
  if i < b.old.length then b.old[i]?.bind (Table.number c.old)
  else (b.high[i-b.old.length]?.bind (Table.number c.high)).map (c.old.length + ·)

def relabel (b c : Book) (x : Forest) := ((forests.index x).bind (reindex b c)).map forests.tag

structure Extension (b c : Book) : Prop where
  src : Named.BookOrder forests B b
  dst : Named.BookOrder forests B c
  old : b.old ⊆ c.old
  high : b.high ⊆ c.high

theorem Extension.low (e : Extension b c) (a : Table.number b.old x = some i)
    (d : Table.number c.old x = some j) : reindex b c i = some j := by
  have h := (Table.lookup e.src.old.order).mp a
  rw [reindex,if_pos (List.getElem?_eq_some_iff.mp h).choose,h,Option.bind_some,d]

theorem Extension.top (e : Extension b c) (a : Table.number b.high x = some i)
    (d : Table.number c.high x = some j) : reindex b c (b.old.length+i) = some (c.old.length+j) := by
  rw [reindex,if_neg (by omega),Nat.add_sub_cancel_left,(Table.lookup e.src.high).mp a,Option.bind_some,d];rfl

theorem Extension.total (e : Extension b c) (h : i < b.old.length+b.high.length) :
    ∃ j, reindex b c i = some j := by
  by_cases a : i < b.old.length
  · exact ⟨_,e.low ((Table.lookup e.src.old.order).mpr (List.getElem?_eq_getElem a))
      ((Table.lookup e.dst.old.order).mpr (List.getElem?_idxOf (e.old (List.getElem_mem a))))⟩
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt a)
  have g : r < b.high.length := by omega
  exact ⟨_,e.top ((Table.lookup e.src.high).mpr (List.getElem?_eq_getElem g))
    ((Table.lookup e.dst.high).mpr (List.getElem?_idxOf (e.high (List.getElem_mem g))))⟩

theorem cases_index (e : Extension b c) (a : reindex b c i = some j) :
    (∃ x, b.old[i]? = some x ∧ c.old[j]? = some x) ∨
    ∃ x k l, i = b.old.length+k ∧ j = c.old.length+l ∧ b.high[k]? = some x ∧ c.high[l]? = some x := by
  rw [reindex] at a;split at a
  · obtain ⟨_,p,q⟩ := Option.bind_eq_some_iff.mp a
    exact .inl ⟨_,p,(Table.lookup e.dst.old.order).mp q⟩
  next h =>
    obtain ⟨l,p,rfl⟩ := Option.map_eq_some_iff.mp a
    obtain ⟨_,q,v⟩ := Option.bind_eq_some_iff.mp p
    exact .inr ⟨_,_,l,(Nat.add_sub_of_le (le_of_not_gt h)).symm,rfl,q,(Table.lookup e.dst.high).mp v⟩

theorem Extension.inc (e : Extension b c) :
    Increasing Small.score Small.score (fun i j => reindex b c i = some j) := by
  refine ⟨fun _ _ => Small.epsilon _,?_⟩
  intro i k j l p q
  rw [Small.increase.lt_iff_lt,Small.increase.lt_iff_lt]
  rcases cases_index e p with ⟨x,h,t⟩|⟨x,_,_,rfl,rfl,h,t⟩ <;>
    rcases cases_index e q with ⟨y,u,v⟩|⟨y,_,_,rfl,rfl,u,v⟩
  · rw [Table.lookup_lt e.src.old.order h u,Table.lookup_lt e.dst.old.order t v]
  · have := (List.getElem?_eq_some_iff.mp h).choose;have := (List.getElem?_eq_some_iff.mp t).choose;omega
  · have := (List.getElem?_eq_some_iff.mp u).choose;have := (List.getElem?_eq_some_iff.mp v).choose;omega
  rw [Nat.add_lt_add_iff_left,Nat.add_lt_add_iff_left,Table.lookup_lt e.src.high h u,Table.lookup_lt e.dst.high t v]

def TaggedMap (b c : Book) (x y : Forest) := ∃ i j, x = forests.tag i ∧ y = forests.tag j ∧ reindex b c i = some j

theorem TaggedMap.exec (p : TaggedMap b c x y) : relabel b c x = some y := by
  obtain ⟨_,_,rfl,rfl,h⟩ := p;rw [relabel,forests_ok.index,Option.bind_some,h];rfl

theorem Extension.onLabels (e : Extension b c) :
    R5ZRenameBT.On (labels (b.old.length+b.high.length)) (relabel b c) := by
  constructor
  · intro x m
    obtain ⟨i,k,rfl⟩ := label_mem.mp m
    obtain ⟨j,g⟩ := e.total k
    exact ⟨_,TaggedMap.exec ⟨i,j,rfl,rfl,g⟩,by rw [forests_ok.tag,Small.epsilon]⟩
  intro x y a d m n l r t
  obtain ⟨i,_,rfl⟩ := label_mem.mp m
  obtain ⟨k,_,rfl⟩ := label_mem.mp n
  rw [relabel,forests_ok.index,Option.bind_some] at l r
  obtain ⟨_,h,rfl⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨_,g,rfl⟩ := Option.map_eq_some_iff.mp r
  exact forest_ready.tag_order (Small.increase.lt_iff_lt.mp ((e.inc.lt h g).mp
    (Small.increase (forest_ready.tag_order.lt_iff_lt.mp t))))

open ChargeLabel (Term Layer Valid prefixName prefix_eq skip skip_iff)
variable {G : ℕ → ℕ → Prop} {s t u v : Term} {a d : Layer} {p q : Small.Label}

theorem across_put (h : Across G s t) (k : Across G u v) : Across G (put s u) (put t v) := by
  cases h <;> cases k <;> first | exact .entry (by assumption) | exact .join (by constructor <;> assumption) (by constructor <;> assumption)

theorem skip_forward (h : Increasing Small.score Small.score G) (m : G i j)
    (r : Across G p.term q.term) (l : Normal Small.score p.term) (k : Normal Small.score q.term)
    (z : skip i (pieces p) = true) : skip j (pieces q) = true := by
  obtain ⟨x,a,b⟩ := (skip_iff l).mp z
  obtain ⟨y,d,f⟩ := r.reverse.part a
  exact (skip_iff k).mpr ⟨_,d,((Across.entry m).strict h f.reverse (.leaf (Small.epsilon i)) (l.member a).1).mp b⟩

/-- 首项被吸收的判断也随同一重标运输。 -/
theorem across_prefix (h : Increasing Small.score Small.score G) (m : G i j)
    (r : Across G p.term q.term) (l : Normal Small.score p.term) (k : Normal Small.score q.term) :
    Across G (prefixName i p).term (prefixName j q).term := by
  have e := Bool.eq_iff_iff.mpr (show skip i (pieces p) = true ↔ skip j (pieces q) = true from
    ⟨skip_forward h m r l k,skip_forward (G:=fun y x => G x y)
      ⟨fun _ _ => Small.epsilon _,fun a b => (h.lt a b).symm⟩ m r.reverse k l⟩)
  rw [prefix_eq _ l,prefix_eq _ k,e];split
  · exact r
  exact across_put (.entry m) r

variable {tree : R5ZTreeBT.T}
theorem Extension.across (e : Extension b c) (p : Named.Matched forests B b tree a)
    (q : Named.Matched forests B c tree d) (o : Named.Ordered tree) :
    Across (fun i j => reindex b c i = some j)
      (ChargeLabel.promote b.old.length a).term (ChargeLabel.promote c.old.length d).term := by
  induction tree generalizing a d with
  | tail x =>
    obtain ⟨z,rfl⟩ := p.2 _ (List.mem_singleton_self _)
    cases p.1 with
    | tail h =>
      cases q.1 with
      | tail k =>
        simp only [ChargeLabel.promote,ChargeLabel.sized,(Table.compressed e.src.old (forests_ok.read z).1 h).1.rebuild,
          (Table.compressed e.dst.old (forests_ok.read z).1 k).1.rebuild]
        exact ((Across.change h).reverse.compose (Across.change k)).sub (by rintro _ _ ⟨_,l,r⟩;exact e.low l r)
  | node x t s ih jh =>
    obtain ⟨_,_,_,rfl,h,l,r⟩ := p.split
    obtain ⟨_,_,_,rfl,k,y,z⟩ := q.split
    cases o with
    | node i j _ _ =>
      rw [ChargeLabel.tree_eq,ChargeLabel.tree_eq]
      exact across_put (across_prefix e.inc (e.top h k) (ih l y i) ((e.src.ordered l).mp i).spec.1
        ((e.dst.ordered y).mp i).spec.1) (jh r z j)

end R5ZRaiseJointBT
