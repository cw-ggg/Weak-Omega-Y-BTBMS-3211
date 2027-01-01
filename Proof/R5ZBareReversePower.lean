import R5ZBareReverseWindow
/-! 新端点的全体原生孩子。每个周期先复制带动态下标的双头，再补齐前面的 S 列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZBareReverse
open R5ZHZYBare R5ZHZYCut
open R5PointAnchor (code child)
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5TriProbe (R)
open R5WReselectReview (Cut)
noncomputable section
variable {n k : ℕ} {x : Cut}

def body (n : ℕ) := (List.range n).map (fun i => R5ZHZYCut.physical (i+1) [(i,S)])

theorem base (n : ℕ) : (code (A n)).columns = .nil :: body n := by
  simp only [code,rawA,R5ZFullPairRank.array,R4Validity.enc_node,TBMSY.Band.list_columns,
    List.map_cons,List.map_map,body,Function.comp_def,R5ZHZYMountain.line_code]
  rfl

def period (n i : ℕ) : List Column :=
  let v := n+i*(n+1)
  R5ZHZYCut.physical (v+1) (baseRow v) :: (body n).map (raiseColumn 1 ((i+1)*(n+1)))

theorem cycle (n i : ℕ) : block 0 (n+1) (baseRow n) [] (body n) i = period n i := by
  have eq : (i+1)*(n+1) = n+i*(n+1)+1 := by rw [Nat.succ_mul];omega
  simp only [R5ZHZYCut.block,Nat.zero_add,List.append_nil,period,baseRow,List.map_cons,List.map_nil,
    shift,bump,Nat.not_lt_zero,if_false,move_d,move_e]
  rw [eq]

theorem powers (n k : ℕ) : (code (child (W n) k)).columns = (code (A n)).columns ++
    (List.range k).flatMap (period n) := by
  have h := fs_blocks (c:=0) (L:=n+1) (s:=[]) (q:=baseRow n) [] (body n) (base n) rfl (by simp [body])
    (by simp [Good]) (by rw [Nat.zero_add];exact (read_base n).good) k
  rw [Nat.zero_add] at h
  change Raw.fs (gateCode n 0) k = _ at h
  rw [←codeW] at h
  rw [R5PointAnchor.next_code h,TBMSY.Band.list_columns,List.range_eq_range']
  rw [show survivors [] (baseRow n) = [] by simp [survivors]]
  exact congrArg (fun f => (code (A n)).columns ++ (List.range' 0 k).flatMap f) (funext (cycle n))

theorem liveW (n : ℕ) : R5PointAnchor.Live (code (W n)) := ⟨_,_,_,_,codeW n⟩

theorem inside_power (n k : ℕ) : Extends n (child (W n) (k+1)) := by
  suffices h : (code (Q n)).columns <+: (code (child (W n) (k+1))).columns by
    rw [ext_iff]
    refine ⟨?_,R5PointAnchor.smaller (liveW n).ne _⟩
    apply le_of_not_gt
    intro l
    have ne : code (Q n) ≠ code (child (W n) (k+1)) := by
      intro e
      exact ((R5TriProbe.compare _ _).mp l).ne (R4Validity.enc_injective e.symm)
    exact l.not_ge (R5PointAnchor.code_lt.mpr
      (R4Prefix.Archive.proper (R5PointAnchor.gen _) (.columns h) ne).2.1).le
  rw [powers,codeQ,middle_code,Expr.columns,List.range_eq_range',List.range'_succ,List.flatMap_cons]
  refine ⟨(body n).map (raiseColumn 1 ((0+1)*(n+1))) ++ (List.range' 1 k).flatMap (period n),?_⟩
  rw [List.append_assoc,List.singleton_append,period]
  simp only [Nat.zero_mul,Nat.add_zero,List.cons_append]
  rfl
end
end R5ZBareReverse
