import R5SeriesThree

/-! 弱裸词和普通零基森林的闭式生成器。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series.Program
open OmegaY.Expansion.Dynamics (GeneratedExpr next_run)
open R5WReselectReview (Cut)
open R5PointAnchor (code child duo bare)
open R5TriProbe (R node L)
open R5Series.Ord (Jk Mk slot)
open TBMS.Native R4Validity

inductive Key where
  | seed (K : ℕ)
  | five (K : ℕ)
  | row (K m : ℕ)
  | first (K m : ℕ)
  | inner (K m n : ℕ)
  deriving Repr

def v (K : ℕ) : List ℕ := [1,K+4,2,K+6]
def w (K m : ℕ) := v K ++ List.replicate (m+1) 4

def weak : Key → List ℕ
  | .seed K => [1,K+4]
  | .five K => v K ++ [4,5]
  | .row K m => w K m
  | .first K 0 => v K
  | .first K (m+1) => (OmegaY.Expansion.expand (w K m ++ [3]) 1).toOption.getD []
  | .inner K m n => (OmegaY.Expansion.expand (w K m) (n+1)).toOption.getD []

def D : Col := [(0,.empty),(0,.empty)]
def header (K : ℕ) := (L (K+1)).cols
def chain (K m : ℕ) : BTBMS.Forest := .node (header K ++ List.replicate (m+1) D)

def ordinary : Key → BTBMS.Forest
  | .seed K => L (K+1)
  | .five K => .node (header K ++ [D,[(2,.empty)]])
  | .row K m => chain K m
  | .first K m => (BTBMS.expand (chain K m) 1).getD .empty
  | .inner K m n => (BTBMS.expand (chain K m) (n+2)).getD .empty

noncomputable section

def Y : Key → GeneratedExpr
  | .seed K => OmegaY.PTO.root (K+2)
  | .five K => R5Series.five (K+1)
  | .row K m => wrow (K+1) m
  | .first K 0 => OmegaY.PTO.child (wrow (K+1) 0) 0
  | .first K (m+1) => OmegaY.PTO.child (three (K+1) (m+1)) 1
  | .inner K m n => OmegaY.PTO.child (wrow (K+1) m) (n+1)

def B : Key → Cut
  | .seed K => node (K+1)
  | .five K => Mk (K+1)
  | .row K m => orow (K+1) m
  | .first K m => child (orow (K+1) m) 1
  | .inner K m n => child (orow (K+1) m) (n+2)

theorem ranks (a : Key) : OmegaY.PTO.rho (Y a) = R (B a) := by
  cases a with
  | seed K => exact (base_eq K).symm
  | five K => exact m_value K
  | row K m => exact m_row K m
  | first K m =>
    cases m with
    | succ m => exact bridge K m
    | zero => rw [Y,B,wrow_zero,orow,Ord.M_zero];exact J_shift K 0
  | inner K m n => exact interior K m n

theorem w_val (K m : ℕ) : (wrow (K+1) m).val.val = w K m := by
  rw [wrow_val,w,List.replicate_succ]; rfl

theorem weak_val (a : Key) : (Y a).val.val = weak a := by
  cases a with
  | seed K => rfl
  | five K => rw [Y,five_val];rfl
  | row K m => exact w_val K m
  | first K m =>
    cases m with
    | succ m =>
      have z : (three (K+1) (m+1)).val.val = w K m ++ [3] := by rw [val_three];rfl
      rw [weak,← z,next_run];rfl
    | zero => rw [Y,wrow_zero,R5PointWeak.Seam.entry_zero (by omega : 1 ≤ K+2),
      R5PointWeak.Seam.first (by omega : 1 ≤ K+2)];rfl
  | inner K m n => rw [weak,← w_val,next_run];rfl

theorem encD : col D = duo := by
  simp only [D,col,List.map_cons,List.map_nil,cell,enc_empty];rfl

theorem chain_val (K m : ℕ) : (orow (K+1) m).val.val = chain K m := by
  apply enc_injective
  change code (orow (K+1) m) = _
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [orow,Ord.M_children,Ord.codeJ,Expr.columns,chain,columns,BTBMS.Tree.cols,
    List.map_append,List.map_replicate,encD,header,← columns,List.replicate_succ,List.append_assoc]
  rfl

theorem ordinary_val (a : Key) : (B a).val.val = ordinary a := by
  cases a with
  | seed K => rfl
  | row K m => exact chain_val K m
  | five K =>
    apply enc_injective
    change code (Mk (K+1)) = enc (.node ((header K ++ [D]) ++ [[(2,.empty)]]))
    rw [Ord.codeM,Ord.codeJ,enc_snoc,enc_snoc,encD]
    simp only [col,List.map_cons,List.map_nil,cell,enc_empty]; rfl
  | first K m => rw [ordinary,← chain_val,R5PointAnchor.expand]; rfl
  | inner K m n => rw [ordinary,← chain_val,R5PointAnchor.expand]; rfl

end
end R5Series.Program
