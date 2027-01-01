import R5ZSelfRankOrder
/-! 在普通侧以第二列三槽的真母项和整条取支作校准。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZSelfRank
open R5ZSelfPassBT (B₀)
open R5TriProbe (R A follow)
open R5PointAnchor (child code blocks)
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R4Validity (enc enc_node enc_empty col cell)
open R5ZFullPairRank (row pair endSlot target)
open R5Z.Cantor.Queries.LiftRun.Tower (image output)
noncomputable section

def array (n : ℕ) : BTBMS.Forest := .node ([] :: (List.range n).map fun j => row j 0 true)

theorem tile (j n : ℕ) : blocks [] (col (row 0 0 true)) 1 j n =
    (List.range' j n).map (fun i => col (row i 0 true)) := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    have z : raiseColumn 1 j (col (row 0 0 true)) = col (row j 0 true) := by
      simp [row,pair,endSlot,cell,enc_node,enc_empty,col,Expr.ofColumns,Column.ofEntries,
        raise,raiseColumn,bump,Nat.add_comm];omega
    rw [R5PointAnchor.blocks,Nat.mul_one,z,ih,List.range'_succ];rfl

theorem live : R5PointAnchor.Live (code dst) := by
  rw [code,right,R5ZSelfPassBT.spelled];exact ⟨_,_,_,_,rfl⟩

theorem rows (n : ℕ) : (child dst n).val.val = array n := by
  have z : code dst = one.snoc ((col (row 0 0 true)).snoc 1 .nil) := by
    rw [code,right,R5ZSelfPassBT.spelled]
    simp [row,pair,endSlot,cell,enc_node,enc_empty,col,Expr.ofColumns,Column.ofEntries,one]
  apply R4Validity.enc_injective
  apply R5PointAnchor.next_code
  rw [z,R5PointAnchor.cut_root (x:=one) (cs:=[]) rfl,show one.columns.length = 1 from rfl,
    tile,array,enc_node,List.map_cons,List.map_map,List.range_eq_range'];rfl

theorem expand (n : ℕ) : BTBMS.expand B₀ n = some (array n) := by
  rw [←right,R5PointAnchor.expand,rows]

theorem first : child dst 1 = image 2 := by
  apply Subtype.ext;apply Subtype.ext
  rw [rows,R5Z.Cantor.Queries.LiftRun.Tower.image_word];rfl

def higher : BTBMS.Forest := .node [[],row 0 0 true ++ [endSlot 0 true]]

def prefixPath : List ℕ := [1,1,0,0,1,1,0,1,2]

theorem route : follow (A 1 2) prefixPath = some higher := by
  apply (R5TriProbe.decode (R5TriProbe.children 1 1).1 _).1
  simp only [higher,A,R5TriProbe.pairs,enc_node,col,cell,enc_empty,List.map_cons,List.map_nil,
    List.replicate_succ,List.replicate_zero,row,pair,endSlot,List.cons_append,List.nil_append,if_true]
  decide +kernel

def base : R5WReselectReview.Cut := R5ZChain.Path.step (R5TriProbe.child 1 1) prefixPath

theorem baseWord : base.val.val = higher :=
  Option.some.inj ((R5ZChain.Path.run _ _).symm.trans route)

def slots (n : ℕ) : BTBMS.Forest := .node [[],row 0 0 true ++ List.replicate n (0,.empty)]

theorem baseCode : code base = one.snoc ((col (row 0 0 true)).snoc 1 (Expr.nil.snoc (Column.nil.snoc 2 .nil))) := by
  rw [code,baseWord]
  simp [higher,row,pair,endSlot,cell,enc_node,enc_empty,col,Expr.ofColumns,Column.ofEntries,one]

theorem baseLive : R5PointAnchor.Live (code base) := by
  rw [baseCode];exact ⟨_,_,_,_,rfl⟩

theorem descend (n : ℕ) : (child base n).val.val = slots n := by
  apply R4Validity.enc_injective
  apply R5PointAnchor.next_code
  rw [baseCode,slots,enc_node,List.map_cons,List.map_cons,List.map_nil]
  have z : col (row 0 0 true ++ List.replicate n (0,.empty)) =
      TBMS.Floor.refine (col (row 0 0 true)) 1 (List.replicate n .nil) := by
    apply column_eq
    rw [R4Validity.entries,TBMS.Floor.refine_entries,R4Validity.entries,List.map_append,
      List.map_replicate,List.map_replicate]
    simp only [cell,enc_empty]
  have ne : col (row 0 0 true) ≠ .nil := by
    simp [row,pair,endSlot,cell,enc_node,enc_empty,col,Expr.ofColumns,Column.ofEntries]
  rw [z,Raw.fs,run]
  simp [locate,ne,dropLast,one,Expr.columns]
  try rfl

theorem baseZero : child base 0 = image 2 := by
  apply Subtype.ext;apply Subtype.ext
  rw [descend,R5Z.Cantor.Queries.LiftRun.Tower.image_word];rfl

theorem baseOne : child base 1 = dst := by
  apply Subtype.ext;apply Subtype.ext
  rw [descend,right];rfl

theorem baseNumeral (n : ℕ) : BTBMS.expand higher n = some B₀ ↔ n = 1 := by
  rw [←baseWord,R5PointAnchor.expand,←right,←baseOne,Option.some.injEq]
  constructor
  · intro g
    exact (R5PointAnchor.increasing baseLive).injective
      (congrArg R (show child base n = child base 1 from Subtype.ext (Subtype.ext g)))
  rintro rfl;rfl

theorem baseBracket : R dst < R base ∧ R base < R (R5TriProbe.child 1 1) := by
  rw [←baseOne]
  refine ⟨R5PointAnchor.smaller baseLive.ne _,?_⟩
  rw [R5TriProbe.compare,baseWord];change higher < A 1 2
  decide +kernel

theorem baseCuts (i : ℕ) : (R (child base i) < R dst ↔ i = 0) ∧
    (R (child base i) = R dst ↔ i = 1) ∧ (R dst < R (child base i) ↔ 1 < i) := by
  rw [←baseOne,(R5PointAnchor.increasing baseLive).lt_iff_lt,
    (R5PointAnchor.increasing baseLive).injective.eq_iff,(R5PointAnchor.increasing baseLive).lt_iff_lt]
  omega

theorem dstCuts (i : ℕ) : (R (child dst i) < R (image 2) ↔ i = 0) ∧
    (R (child dst i) = R (image 2) ↔ i = 1) ∧ (R (image 2) < R (child dst i) ↔ 1 < i) := by
  rw [←first,(R5PointAnchor.increasing live).lt_iff_lt,
    (R5PointAnchor.increasing live).injective.eq_iff,(R5PointAnchor.increasing live).lt_iff_lt]
  omega
end
end R5ZSelfRank
