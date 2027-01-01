import R5ZChainZeroPeak

/-! 末叶的高步统一送到同一个 p。普通树上每一支有实际落点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Zero
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal Payment
noncomputable section
variable {g j : ℕ} {z y x t : Cut} {b : Expr} {cs : List Column}

open Segment
open OmegaY.Normalization.Scale (Table)
variable {V : Table} {a i n : ℕ} {s : List ℕ}

def output (j : ℕ) (b : Expr) (m : ℕ) := b.columns ++ packets b
  (shell b (j+1) (child C j)) (j+3) (Cap.pair (j+2) (j+1)) m

structure Launch (j : ℕ) (b : Expr) (t : Cut) (n : ℕ) : Prop where
  ledger : Ledger j b n
  code_eq : code t = fire b j (j+3)
  bound : R t < R (child C (j+4))

theorem Launch.reply (l : Launch j b t n) (m : ℕ) :
    (code (child t m)).columns = output j b m ∧
    (code (child t m)).columns.length = j+4+n+m*(n+2) ∧
    R (child C (j+3)) ≤ R (child t m) ∧ R (child t m) < R t := by
  have p := l.ledger.facts.2.2.1
  have k : b.columns.length = j+4+n := by
    obtain ⟨cs,e,h,_⟩ := l.ledger;rw [e,List.length_append,Cap.size,h]
  have e : b.columns[j+3-1]? = some (Cap.pair (j+2) (j+1)) := by
    obtain ⟨cs,h⟩ := p
    rw [← h,List.getElem?_append_left (by rw [Cap.size];omega),Cap.grow,Expr.columns,
      List.getElem?_append_left (by rw [Cap.size];omega),Cap.grow,Expr.columns,
      show j+3-1=(Cap.prefixB (j+1)).columns.length by rw [Cap.size];omega,
      List.getElem?_concat_length]
  have u : (code (child t m)).columns = output j b m := by
    have g := cut (by omega : 0 < j+3) e (shell b (j+1) (child C j)) m
    have q := l.code_eq;unfold fire at q;rw [← q] at g
    rw [R5PointAnchor.next_code g,TBMSY.Band.list_columns];rfl
  refine ⟨u,?_,lower ?_,R5PointAnchor.smaller (by simp [l.code_eq,fire]) _⟩
  · rw [u,output,List.length_append,count_packets (by omega),k,show j+4+n+1-(j+3)=n+2 by omega]
  rw [u];exact p.trans (List.prefix_append _ _)

theorem launch (d : Cover (j+1) V (a::s) (code z)) (q : Ledger j (code z) (s.length+1))
    (h : R z < R (child C (j+4))) : ∃ b t, Launch j b t s.length ∧ R t < R z ∧
      Cover (j+1) (V.take a) s b := by
  obtain ⟨b,y,c,_,_,w⟩ := expose d
  have e : Ledger j b s.length := by obtain ⟨_,u,_⟩ := w;rw [u] at q;exact q.pop
  obtain ⟨a',l,p,cs,v,o⟩ := e.facts
  obtain ⟨x,f,k⟩ := prepare w l a' v o p (R5PointAnchor.increasing Cap.active (by omega : j < j+3))
  have y' := p.length_le;rw [Cap.size] at y'
  obtain ⟨t,i,r⟩ := down (b:=b) (j:=j) (r:=b.columns.length) (z:=x) f (route c e) (by omega) le_rfl
  exact ⟨b,t,⟨e,i,r.trans_lt (k.trans h)⟩,r.trans_lt k,c⟩
end
end R5ZChain.HZY.Zero
