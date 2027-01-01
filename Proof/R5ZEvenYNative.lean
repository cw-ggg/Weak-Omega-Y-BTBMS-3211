import R5ZEvenYRows
import R5ZSelfWriteY
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace R5ZEvenY
open R5Z R5Z.Fee R5Z.Outer R5ZStableScanY R5ZFullWriteY
open R5ZHeadWF R5ZStableY
open R5ZZoneYRun (fullHead)
open R5ZSelfWriteY (Valid Returns from_rows cells)
open OmegaY.Normalization.Scale Table Machine
open OmegaY.Expansion.Dynamics (Expr)
open R5Z.LetterRun (Grid)
open R5Z.StrongRun (rows)
open R5Z.Fee.Pieces R5Z.Failure.FeeStar
open R5Z.Cantor.Queries (weak)
open R5Z.OY (Projection.mark Projection.pureFee)

/-- 是否带一棵偶孩子。两端的 1 号根、名次与费用完全相同。 -/
def head (p : Bool) : Y := if p then sample else [4,8]
def source (p : Bool) : YTree := if p then branch else R5ZStableLineY.tree 0 0
def original (p : Bool) := fullHead (head p)

theorem shape (p : Bool) : source p = root p.toNat := by cases p <;> rfl

theorem permission (p : Bool) : yFace.Fin (head p) ∧ stable (head p) = true ∧
    read (head p) = some [source p] := by
  cases p
  · obtain ⟨f,s,r,_⟩ := R5ZStableLineY.eight
    exact ⟨f,s,r⟩
  exact ⟨test_head.1,test_head.2,actual⟩

def table (p : Bool) : Grid := anchors ++ [[some ground,some secondRow,some publicRow]] ++
  if p then [[some ground,some secondRow,some secondRow,some secondRow]] else []

theorem table_ok (p : Bool) : Valid (table p) ∧ Returns (table p) 2 ∧ Returns (table p) 1 := by
  unfold Valid Returns; cases p <;> decide +kernel

theorem filled (p : Bool) : fill (recordsAt 3 p.toNat) = some (table p) := by
  cases p <;> decide +kernel

theorem decoded (p : Bool) : LetterRun.decode (table p) = original p := by
  rw [digits_eq]; cases p <;> decide +kernel

theorem written (p : Bool) : writeY [source p] = some (head p) := by
  rw [writeY,shape,rendered,Option.bind_some,filled,Option.map_some,decoded];rfl

/-- 核查同一整数表的两种返回许可和实际账目。从物理父 2 压到名次 0。 -/
theorem native_trace (p : Bool) : ∃ s : Expr, s.val = original p ∧
    Failure.Local (code s) 2 ∧ Letter.Relative s ∧ Correct s 3 (source p) ∧
    ledger s 3 = [OY.Projection.mark 2 (OY.Projection.pureFee 0)] ∧
    ranked s 3 = [OY.Projection.mark 0 (OY.Projection.pureFee 0)] ∧
    render 3 [source p] = some (after (code s) 2) ∧
    (render 3 [source p]).bind fill = some (rows (quickInput s)) ∧
    LetterRun.decode (rows (quickInput s)) = s.val := by
  obtain ⟨g,h,k⟩ := table_ok p
  obtain ⟨s,e,a,t,b⟩ := from_rows g h
  obtain ⟨u,i,_,l,_⟩ := from_rows g k
  have iu : u = s := Subtype.ext (i.trans e.symm)
  subst u
  obtain ⟨f,v,r⟩ := permission p
  obtain ⟨w,x,j,_,c⟩ := R5ZStableScanY.scan f v r
  have iw : w = s := Subtype.ext (x.trans (e.trans (decoded p)).symm)
  subst w
  obtain ⟨y,q,_,_,_,d,m,_⟩ := R5ZStableScanY.first f v
  have iy : y = s := Subtype.ext (q.trans x.symm)
  subst y
  obtain ⟨xs,y⟩ := List.head?_eq_some_iff.mp d
  rw [←m,y] at c
  have z : Correct s 3 (source p) := by cases c with | cons h _ => exact h
  obtain ⟨o,n⟩ := base_fee z.1.root j (by rw [x];cases p <;> rfl)
  refine ⟨s,x,t,l,z,o,n,?_⟩
  rw [shape,rendered,b,Option.bind_some,filled,a,e]
  exact ⟨by cases p <;> decide +kernel,rfl,rfl⟩

end R5ZEvenY
