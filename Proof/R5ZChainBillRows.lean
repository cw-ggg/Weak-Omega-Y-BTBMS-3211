import R5ZChainBillLocal

/-! 露出末裸头，实际第 n+1 列保留同一材料；第 n 列以前的整词不变。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale (Table Addr)
open OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment R5ZChainContinue
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5TriProbe (R)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open Ordinal
noncomputable section
variable {T U : Table} {r a p j i n : ℕ} {g : OmegaY.Normalization.Scale.Addr} {q : T.Peak p g a}
  {c : Column} {z x t : Cut} {α : Ordinal.{0}}

theorem Book.last (b : Book i j T p c α) (u : 4 < p) :
    ∃ d x, c = put j d x ∧ R x = α := by
  cases b with
  | start => omega
  | push => exact ⟨_,_,rfl,rfl⟩

theorem row_growth (b : Book i j T p c α) (l : 0 < j) (w : code z = blank j c) (n : ℕ) :
    code (child z (n+1)) = (code (child z n)).snoc (raiseColumn (j+1) n c) ∧
      (code (child z n)).columns.length = j+1+n := by
  constructor
  · apply Scope.cols_inj
    rw [Expr.columns,repeats b l w,repeats b l w,List.range_succ,List.map_append,List.map_singleton,List.append_assoc]
  rw [repeats b l w,List.length_append,List.length_map,List.length_range,Cap.size]

theorem Surface.issued (b : Surface i j T p c α z r q) (l : 0 < j) :
    ∃ d x, R x = α ∧ ∀ n, code (child z (n+1)) =
      Height.put (code (child z n)) (raiseColumn (j+1) n d) (j+1+n) x := by
  obtain ⟨d,x,e,h⟩ := b.book.last (b.left.trans_lt (b.root.trans_lt q.left))
  refine ⟨d,x,h,fun n => ?_⟩
  obtain ⟨s,k⟩ := row_growth b.book l b.word n
  rw [s,e,put,raiseColumn,Height.put,k,Cap.size,Height.shift x n (Nat.le_succ _),
    bump,if_neg (lt_irrefl _),show j+1+1+n = j+1+n+1 by omega]

structure Slot (d : ℕ) (V : Table) (s : Cut) (c : Column) (f : ℕ) (x t : Cut) : Prop where
  word : code t = Height.put (code s) c f x
  tag : wt d V ≤ R x

theorem Slot.reply {d f : ℕ} {s : Cut} (h : Slot d T s c f x t) (e : Edge d U T) :
    ∃ y v, R y = wt d U ∧ Slot d U s c f y v ∧ R v < R t ∧
      ∀ n, ∃ w : Cut, code w = Height.copies (code s) c f y n ∧ R w < R t := by
  obtain ⟨y,r⟩ := Height.obtain_rank ((lt_wt e).trans_le h.tag)
  have m := Height.supply h.word (r.trans_lt ((lt_wt e).trans_le h.tag))
  obtain ⟨v,a,b⟩ := m 0
  exact ⟨_,_,r,⟨a,r.ge⟩,b,m⟩

theorem Slot.floor {d f : ℕ} {s : Cut} (h : Slot d T s c f x t) : R s ≤ R t := by
  apply Zero.lower;rw [h.word,Height.put,Expr.columns];exact List.prefix_append _ _

theorem Surface.slots (b : Surface i j T p c α z r q) (l : 0 < j) :
    ∃ d x, R x = α ∧ ∀ n, Slot (cutoff r a p n) (term q (n+1)) (child z (n+1))
      (raiseColumn (j+1) (n+1) d) (j+1+(n+1)) x (child z (n+2)) := by
  obtain ⟨d,x,e,h⟩ := b.issued l
  exact ⟨_,_,e,fun n => ⟨h _,(b.local_cost n).1.trans_le ((b.local_cost n).2.trans_eq e.symm)⟩⟩
end
end R5ZChainBill
