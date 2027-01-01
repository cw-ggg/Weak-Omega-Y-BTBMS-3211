import R5ZChainZeroSeed
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain.HZY.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5WReselectReview (Cut)
open R5PointAnchor (child)
open R5TriProbe (R)
open R5Global.Layers Ordinal
open scoped Ordinal
noncomputable section
local notation "B" => R5Series.board
local notation "F" => R5PointAnchor.code
local notation "ch" => OmegaY.PTO.child
variable {a h : ℕ} {v t : GeneratedExpr} {x y : Cut}

open R5PointAnchor (duo)
local notation "bar" => R5PointAnchor.bare

theorem rawX : F X = (TBMS.Native.Expr.ofColumns Roof.rootCols).snoc (bar 4) := by
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [seed,TBMS.Native.Expr.columns,TBMSY.Band.list_columns]

theorem colX (n : ℕ) : (F (child X n)).columns = tail (F A).columns (n+1) := by
  have u : Roof.rootCols[3]? = some (bar 3) := by
    rw [Roof.rootCols,A,RankBridge.baseX,List.getElem?_append_right (by rw [RankBridge.width_two];decide),RankBridge.width_two];rfl
  rw [R5PointAnchor.public_child (p:=3) (q:=.nil) rawX (c:=bar 3)
    (by simp [R5PointAnchor.Naked,R5PointAnchor.bare,TBMS.Native.Column.entries])
    (by simp [R5PointAnchor.Naked,TBMS.Native.Column.entries]) (by rw [TBMSY.Band.list_columns];exact u),
    TBMSY.Band.list_columns,List.drop_eq_nil_of_le Roof.root_size.le]
  have k : (fun i => R5PointAnchor.pieceAt 3 (Roof.rootCols.length-3) i .nil (bar 3) []) =
      fun _ => [bar 3] := by funext i;rfl
  have l : (List.range n).flatMap (fun _ => [bar 3]) = List.replicate n (bar 3) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ,List.flatMap_append,ih,List.replicate_succ'];rfl
  rw [k,l,tail,Roof.rootCols,A,RankBridge.baseX,RankBridge.width_two,List.append_assoc,List.replicate_succ];rfl

theorem front (n : ℕ) : (ch Y n).val.val.take 8 = Roof.base ++ [4] := by
  have q : OmegaY.Expansion.Dynamics.take (ch Y n).val 8 = OmegaY.Expansion.Dynamics.take Y.val 8 := by
    apply code_injective;rw [code_take,code_take,← R5Series.board,R5Series.native _ sizeY peakY.1];exact term_cut _ _ (by decide)
  change (OmegaY.Expansion.Dynamics.take (ch Y n).val 8).val = _
  rw [q];change Y.val.val.take 8 = _;rw [word];rfl

theorem shape (n : ℕ) : Flat (ch Y n) 7 (n+1) := by
  have l : (B (ch Y n)).n = 8+1+n := by
    rw [R5Series.native _ sizeY peakY.1,term_n,border];omega
  refine ⟨by decide,by omega,?_,?_⟩
  · rw [← List.getElem?_take_of_lt (by decide : 7 < 8),front];rfl
  intro j g q
  have u := Figure.Nest.Floor.copies (x:=8) peakY.1 (i:=j) (n:=n) g (by omega)
  rw [R5Series.native _ sizeY peakY.1]
  exact ⟨u.last.mp peakY.2.bit,fun e => peakY.2.high (u.last.mpr e)⟩

theorem anchor : ∃ v : GeneratedExpr, v.val.val = Roof.base ∧ Pair v A := by
  obtain ⟨v,x,a,b,e⟩ := R5ZChain.Path.second
  obtain rfl : x = A := Subtype.ext (Subtype.ext b)
  exact ⟨v,a,by rw [show v.val.val = Roof.base from a];decide,
    by rw [A,RankBridge.baseX,RankBridge.width_two];decide,e,RankBridge.positive_limit 0 0⟩

theorem first (n : ℕ) : ∃ v, Pair v A ∧ Block v A (ch Y n) (child X n) (n+1) := by
  obtain ⟨v,e,q⟩ := anchor
  refine ⟨v,q,?_,by rw [e];exact shape _,colX _⟩
  rw [e,show Roof.base.length = 7 from rfl,← show min 7 8 = 7 from rfl,← List.take_take,front];rfl

theorem pair (n : ℕ) : Pair (ch Y n) (child X n) := by
  obtain ⟨_,q,r⟩ := first n;exact block q r

theorem equal : Pair Y X :=
  pairSup peakY.1 sizeY ⟨_,_,_,_,rawX⟩ (by rw [word];decide) (by rw [seed];simp) pair
end
end R5ZChain.HZY.Zero
