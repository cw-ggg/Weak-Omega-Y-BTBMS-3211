import R5ZBareNativeWindow
/-! 普通母项在 D 以下的原生路径。计算任意支及其全部孩子。 -/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000
namespace R5ZBareNative
open R5ZChain.HZY TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor hiding D

open R5TriProbe (R)
noncomputable section

def trail := Roof.trail.take 17
def X := R5ZChain.Path.step D trail
def J0 := (code A).snoc duo
def V (n : ℕ) := child X n

theorem seed : code X = J0.snoc (.snoc .nil 3 (.snoc .nil (bare 4))) := by
  let f : BTBMS.Forest := .node [[],[headD],[(0,.empty),(0,.empty)],[(2,.node [[(3,.empty)]])]]
  have a : R5TriProbe.follow D.val.val trail = some f := by
    apply (R5TriProbe.decode D.val.property _).1
    rw [double_eq]
    simp only [doubleRaw,f,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,
      R4Validity.enc_empty,List.map_cons,List.map_nil]
    decide +kernel
  have b : X.val.val = f := Option.some.inj ((R5ZChain.Path.run D trail).symm.trans a)
  rw [code,b,J0,code,A,R5ZChain.RankBridge.baseX,R5ZChain.Path.raw,R5ZCheck.Chain.encoded]
  simp only [f,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,
    R4Validity.enc_empty,List.map_cons,List.map_nil]
  rfl

theorem width : (code A).columns.length = 2 := R5ZChain.RankBridge.width_two 0 1

theorem live : Live (code X) := ⟨_,_,_,_,seed⟩

theorem ready : Ready (code A).columns := by
  let c := R4Validity.col [headD]
  have a : (code A).columns = [.nil,c] := by
    rw [code,A,R5ZChain.RankBridge.baseX,R5ZChain.Path.raw,R5ZCheck.Chain.encoded]
    simp only [c,headD,R4Validity.col,R4Validity.cell,R4Validity.enc_empty,R4Validity.enc_node,
      List.map_cons,List.map_nil];rfl
  refine ⟨by rw [width];decide,[c],a,?_⟩
  intro v m;obtain rfl := List.mem_singleton.mp m
  exact R5Series.Outlet.clear (y:=A) (by rw [a];simp) (by
    simp only [c,headD,R4Validity.col,R4Validity.cell,R4Validity.enc_empty,R4Validity.enc_node,
      List.map_cons,List.map_nil];decide)

theorem three : J0.columns.length = 3 := by rw [J0,Expr.columns,List.length_append,width];rfl

theorem row (n : ℕ) : code (V n) = J0.snoc (band 3 (n+1)) := by
  apply next_code;rw [seed]
  have b := LetterHeight.special J0 .nil 2 .nil (n+1) (Nat.succ_pos _)
  have f : TBMS.Floor.refine .nil 3 (List.replicate (n+1) .nil) = band 3 (n+1) := by
    apply column_eq; simp [TBMS.Floor.refine_entries,band_entries,Column.entries]
  rw [three,f] at b;exact b

theorem vLive (n : ℕ) : Live (code (V n)) := by
  rw [row,band_succ];exact ⟨_,_,_,_,rfl⟩

theorem next (t n : ℕ) : (code (child (V t) n)).columns =
    J0.columns ++ (List.range n).map (R5PointAnchor.seam t) := by
  have eq : code (V t) = J0.snoc ((band 3 t).snoc 3 .nil) := by rw [row,band_succ]
  have h := public_child (p:=2) (c:=duo) eq
    (by simp [Naked,duo,bare,Column.entries])
    (by intro v a;rw [band_entries] at a;rw [List.eq_of_mem_replicate a])
    (by rw [J0,Expr.columns,List.getElem?_append_right width.le,width];rfl) n
  rw [h,three,List.drop_eq_nil_of_le three.le]
  congr 1
  have f (j : ℕ) : pieceAt 2 1 j (band 3 t) duo [] = [R5PointAnchor.seam t j] := by
    rw [pieceAt,front,raised_entries,band_entries,List.map_replicate,List.length_replicate]
    have q : duo.entries = List.replicate 2 (1,Expr.nil) := rfl
    rw [q,List.drop_replicate]
    simp [R5PointAnchor.seam,raised,bump,raise]
  change ((List.range n).flatMap fun j => pieceAt 2 1 j (band 3 t) duo []) = _
  simp_rw [f]
  generalize List.range n = v
  induction v <;> simp_all

theorem more (t n : ℕ) : (code (child (V t) (n+1))).columns =
    (code (child (V t) n)).columns ++ [R5PointAnchor.seam t n] := by
  rw [next,next,List.range_succ,List.map_append,List.map_singleton,List.append_assoc]
end
end R5ZBareNative
