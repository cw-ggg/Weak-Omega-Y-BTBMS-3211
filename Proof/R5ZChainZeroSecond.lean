import R5ZChainZeroTip

/-! 第一轮的末列仍为双头。将第二头截成裸头即得紧前控制。 -/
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

variable {i u r d n : ℕ} {c a : Column} {es : List Entry}

def initial (n : ℕ) := output 1 (Cap.prefixB 4) n

theorem tip_col (p : 4 ≤ i) (n : ℕ) :
    raiseColumn 4 n (Cap.pair i (i-1)) = Cap.pair (i+n) (i+n-1) := by
  simp [Cap.pair,price,R5PointAnchor.bare,raise,raiseColumn,bump,show ¬ i < 4 by omega,
    show ¬ i+1 < 4 by omega,show i-1+1=i by omega,show i+n-1+1=i+n by omega];omega

theorem last (n : ℕ) : ∃ cs : List Column,
    initial n = cs ++ [Cap.pair (4+n*2) (3+n*2)] := by
  cases n with
  | zero => exact ⟨(Cap.prefixB 3).columns,by rw [initial,output,packets,List.range_zero,List.flatMap_nil,List.append_nil,
      Cap.grow,Expr.columns,zero_mul,add_zero,add_zero]⟩
  | succ n =>
    have e : (Cap.prefixB 4).columns.drop 4 = [Cap.pair 4 3] := by
      rw [Cap.grow,Expr.columns,← show (Cap.prefixB 3).columns.length = 4 from Cap.size 3,List.drop_left,Cap.size]
    rw [initial,output,packets,Cap.size,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,burst,e,List.map_cons,List.map_nil,tip_col (by decide : 4 ≤ 4),← List.append_assoc]
    change ∃ cs, _ ++ _ :: [Cap.pair (4+(n+1)*2) (4+(n+1)*2-1)] = cs ++ _
    rw [show 4+(n+1)*2-1=3+(n+1)*2 by omega]
    exact (fun (l : List Column) (a b : Column) => (show ∃ cs, l ++ a :: [b] = cs ++ [b] from ⟨l ++ [a],by rw [List.append_assoc];rfl⟩)) _ _ _

def head (i : ℕ) := Column.nil.snoc i (Cap.price i (i-1))
def trunk (n : ℕ) := Expr.ofColumns ((initial n).take (4+n*2))
def stage (n : ℕ) := (trunk n).snoc ((head (4+n*2)).snoc (4+n*2) .nil)

theorem base (p : Ticket (branch 0 0) 1 7 [] (Cap.prefixB 4) z) (n : ℕ) :
    (trunk n).columns.length = 4+n*2 ∧ code (child z n) = (trunk n).snoc (Cap.pair (4+n*2) (3+n*2)) := by
  obtain ⟨_,_,e,h,_⟩ := p.both n
  change _ = initial n at e
  obtain ⟨cs,d⟩ := last n
  rw [e,d,List.length_append,List.length_singleton] at h
  change cs.length+1 = 5+n*2 at h
  have u : (trunk n).columns = cs := by
    rw [trunk,TBMSY.Band.list_columns,d,← show cs.length = 4+n*2 by omega,List.take_left]
  exact ⟨by rw [u];omega,by apply Scope.cols_inj;rw [e,d,Expr.columns,u]⟩

theorem truncate (p : Ticket (branch 0 0) 1 7 [] (Cap.prefixB 4) z) (n : ℕ) :
    ∃ y, code y = stage n ∧ R y ≤ R (child z n) := by
  have e := (base p n).2
  have o := R5PointAnchor.gen (child z n);rw [e] at o
  have h : R4Prefix.Path (stage n) (code (child z n)) := by
    rw [e,stage,head,show 4+n*2-1=3+n*2 by omega]
    exact R4Prefix.head_bare o (List.prefix_refl _)
  exact R5PointAnchor.of_path h
end
end R5ZChain.HZY.Zero
