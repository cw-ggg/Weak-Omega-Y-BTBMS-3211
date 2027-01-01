import R5ZPhysCopied
import R5ZPhysOYCursor
import R5ZAmount

/-! 带父实额与 Y 分配器所读的旧列。游标在任意未归约列上严格一致。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan R5Z.BT R5Z.PhysBT
variable {α : Type} [LinearOrder α] {W : List α} {S A : Stack} {E : Forest} {c o : ColAddr} {m i p : ℕ}

omit [LinearOrder α] in
theorem costs (r : Row α) : (tokens r).map OY.Physical.cost = keys r := by
  simp [tokens,keys,OY.Physical.cost,Function.comp_def]

theorem same_amount (r : Row α) : OY.Physical.amount (tokens r) = amount r := by
  rw [OY.Physical.amount,costs,OY.walk_credit (by simp [OY.Desc]),OY.nil_credit,Guard.amount_reduce]

theorem real_scan (r : Row α) (n : Noninc W) :
    OY.Physical.scan W [] (tokens r) = tokens (rest r W) := by
  let k := pos r W
  have z : OY.Physical.amount (tokens (r.take k)) = cutQuery (keys r) k := by
    rw [same_amount,amount,keys,cutQuery,List.map_take];rfl
  have st := OY.Physical.scan_prefix (P := tokens (r.take k)) (R := [])
    (z.trans_le (cursor_spec _ _ n).1) (tokens (r.drop k))
  rw [← tokens_append,List.take_append_drop] at st
  rw [st]
  change OY.Physical.scan W (OY.Physical.amount (tokens (r.take k))) (tokens (r.drop k)) = tokens (r.drop k)
  cases e : r.drop k with
  | nil => rfl
  | cons a t =>
    have f : r[k]? = some a := by rw [← List.head?_drop,e];rfl
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp f
    have hi : W < cutQuery (keys r) (k+1) := (cursor_spec _ _ n).2 (by rw [keys_length];exact lt)
    rw [cutQuery,keys,← List.map_take,← List.take_append_getElem lt,eq,List.map_append,
      List.map_singleton,Guard.nu_credit,List.map_take] at hi
    change W < OY.credit (cutQuery (keys r) k) [OY.Physical.cost (toLex a)] at hi
    rw [tokens_cons,OY.Physical.scan,z,if_neg hi.not_ge]

def prices (S : Stack) (p : ℕ) := tokens (PhysBT.read S p)

def whereLive (S : Stack) := (· < S.length)

noncomputable def answers (S : Stack) (W : List Key) := OY.Physical.query (prices S) (whereLive S) W

theorem rel_read (s : StackAt E c A) (pre : A <+: S) (r : c.resolve 0 p = some o) :
    PhysBT.read S p = row E o := by
  have l := ColAddr.resolve_lt r
  rw [← s.len] at l
  obtain ⟨t,rfl⟩ := pre
  rw [← s.earlier r,PhysBT.read,PhysBT.read,List.getElem?_append_left l]

theorem real_rest {W : List Key} (s : StackAt E c A) (pre : A <+: S)
    (r : c.resolve 0 p = some o) (n : Noninc W) :
    (answers S W).rest p = tokens (rest (row E o) W) := by
  change OY.Physical.scan W [] (tokens (PhysBT.read S p)) = _
  rw [rel_read s pre r,real_scan _ n]

theorem real_step {W : List Key} (s : StackAt E c A) (pre : A <+: S) (n : Noninc W)
    (e : Edge E (actualKeys E) c (W.map (↑)) p i) : (answers S W).step p i := by
  obtain ⟨o,r,u⟩ := (read_edge _ _ _ _ _).mp e
  have h := ColAddr.resolve_lt r
  rw [← s.len] at h
  refine ⟨h.trans_le pre.length_le,?_⟩
  rw [real_rest s pre r n]
  rw [g] at u
  obtain ⟨⟨m,a⟩,get,rfl⟩ := Option.map_eq_some_iff.mp u
  obtain ⟨z,eq⟩ := List.head?_eq_some_iff.mp get
  exact ⟨a,tokens z,by rw [eq];rfl⟩

theorem real_reach {W : List Key} (s : StackAt E c A) (pre : A <+: S) (n : Noninc W)
    (path : GPath E c W m p) : (answers S W).reach m p := by
  induction path with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (real_step s pre n h)

theorem StackAt.prefix (s : StackAt E c A) (r : c.resolve 0 p = some o) :
    StackAt E o (A.take p) := by
  have l := ColAddr.resolve_lt r
  rw [← s.len] at l
  refine ⟨by rw [List.length_take,min_eq_left l.le,ColAddr.resolve_num r],?_⟩
  intro j h
  rw [List.length_take,min_eq_left l.le] at h
  obtain ⟨u,r',k⟩ := s.slot j (h.trans l)
  exact ⟨u,(ColAddr.resolve_of_resolve_lt r h).trans r',by rwa [List.getElem?_take_of_lt h]⟩

end R5Z.Phys
