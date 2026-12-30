import R5SeriesFigureFallFamily

/-! 由父列对直接写出样本，避免构造基础母项时执行展开。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Series.Figure.Gate.Fall
open BTBMS (Forest)

def directB (K i : ℕ) : Forest := .node ((Program.chain K 0).cols ++
  (List.range (i+1)).map (fun n => [(2+n,.empty),(0,.empty)]))

def directBase (K i : ℕ) : Data := (All.decode (directB K i),directB K i)

theorem directB_eq (K i : ℕ) : directB K i = (Nest.basePoint K i).2 := by
  apply R4Validity.enc_injective;apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [Nest.basePoint,raw_seed,raw_next,Nest.first_child]
  change (R4Validity.enc _).columns = (R5PointAnchor.code (R5PointAnchor.child (Ord.V (K+1) 1) (i+1))).columns
  rw [Ord.Vcols,directB,R4Validity.columns,BTBMS.Tree.cols,List.map_append,All.base_eq,List.map_map]
  congr 1
  apply List.map_congr_left;intro n _
  simp only [Function.comp_apply,R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty,show 2+n+1=3+n by omega];rfl

theorem directBase_eq (K i : ℕ) : directBase K i = Nest.basePoint K i := by
  rw [directBase,directB_eq,All.decode_eq (Nest.base_last K i).2.good]

def direct (K i m n : ℕ) : Data :=
  let p := Nest.Floor.many (directBase K i) m
  sample K (pack (3+i+m) (2+i) p (unit K)) n

theorem direct_eq (K i m n : ℕ) : direct K i m n = specimen K i m n := by
  rw [direct,directBase_eq];rfl

theorem direct_pairs (K i m n : ℕ) :
    Added (direct K i m n) ∧ width (direct K i m n) = (n+1)*(3+i+m+1)+1 := by
  rw [direct_eq];exact examples K i m n

end R5Series.Figure.Gate.Fall
