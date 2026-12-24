import R5WMixedRowsJoint

/-! Rename the entire column, including parents in attached heights. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WRebase
open R5WCode R5WInternal TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open scoped R5WCode
noncomputable section

def spec (f b t : Nat) := Nat.pair f (Nat.pair b t)

def freeze (a p : Nat) :=
  let t := a.unpair.2.unpair.2
  if p < t then (cells a.unpair.1).getD p 0 else a.unpair.2.unpair.1 + (p-t)

theorem freeze_spec (f b t p : Nat) : freeze (spec f b t) p =
    if p < t then get StdM f p else b + (p-t) := by
  simp only [freeze,spec,Nat.unpair_pair,get_std]

theorem freeze_pr : Primrec₂ freeze := by
  have a := Primrec.unpair.comp (@Primrec.fst Nat Nat _ _)
  have h := Primrec.unpair.comp (Primrec.snd.comp a)
  have t := Primrec.snd.comp h
  exact .mk (Primrec.ite (Primrec.nat_lt.comp Primrec.snd t)
    ((Primrec.list_getD 0).comp (cells_pr.comp (Primrec.fst.comp a)) Primrec.snd)
    (Primrec.nat_add.comp (Primrec.fst.comp h) (Primrec.nat_sub.comp Primrec.snd t)))

mutual
  noncomputable def normE (a : Nat) : Expr → Expr
    | .nil => .nil
    | .snoc p c => .snoc (normE a p) (normC a c)
  noncomputable def normC (a : Nat) : Column → Column
    | .nil => .nil
    | .snoc c v h => .snoc (normC a c) (freeze a (v-1)+1) (normE a h)
end

def normalized (p : Nat) (i : Nat) : Expr × Column :=
  (normE p (ofNat Expr i), normC p (ofNat Column i))

def step (p : Nat × Nat) (t : List (Expr × Column)) : Expr × Column :=
  if p.2 = 0 then (.nil,.nil) else
  let i := (p.2 - 1).unpair
  let j := i.2.unpair
  let a := t.getD i.1 default
  ((a.1.snoc (t.getD i.2 default).2), a.2.snoc (freeze p.1 (j.1-1)+1) (t.getD j.2 default).1)

theorem pr_normalized : Primrec₂ normalized := by
  apply pr_table _ step
  · have n := Primrec.snd.comp (Primrec.fst (α := Nat × Nat) (β := List (Expr × Column)))
    have i := Primrec.unpair.comp (Primrec.nat_sub.comp n (Primrec.const 1))
    have j := Primrec.unpair.comp (Primrec.snd.comp i)
    have a := (Primrec.list_getD (default : Expr × Column)).comp Primrec.snd (Primrec.fst.comp i)
    have b := (Primrec.list_getD (default : Expr × Column)).comp Primrec.snd (Primrec.snd.comp i)
    have c := (Primrec.list_getD (default : Expr × Column)).comp Primrec.snd (Primrec.snd.comp j)
    exact .mk (Primrec.ite (Primrec.eq.comp n (Primrec.const 0))
      (Primrec.const (Expr.nil,Column.nil))
      ((pr_snoc.comp (Primrec.fst.comp a) (Primrec.snd.comp b)).pair
        (pr_csnoc.comp (Primrec.snd.comp a) ((Primrec.succ.comp (freeze_pr.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.nat_sub.comp (Primrec.fst.comp j) (Primrec.const 1)))).pair (Primrec.fst.comp c)))))
  intro p i t h
  have eu (i : Nat) : ofNat Expr i = (unpack i).1 := by
    rw [← ofNat_encode (unpack i).1]; exact congrArg (ofNat Expr) (pack_unpack i).1.symm
  have cu (i : Nat) : ofNat Column i = (unpack i).2 := by
    rw [← ofNat_encode (unpack i).2]; exact congrArg (ofNat Column) (pack_unpack i).2.symm
  cases i with
  | zero => simp [step,normalized,unpack,normE,normC]
  | succ i =>
    change ∀ x : Nat, x < i+1 → t.getD x default = normalized p x at h
    simp only [step,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,
      h _ (Nat.lt_succ_of_le (Nat.unpair_left_le i)),
      h _ (Nat.lt_succ_of_le (Nat.unpair_right_le i)),
      h _ (Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le i))),normalized,eu,cu]
    conv_rhs => rw [unpack]
    rfl

def norm : Raw.Func := compute (fun z => encode (normalized z.unpair.1 z.unpair.2).2)
  (Primrec.encode.comp (Primrec.snd.comp (pr_normalized.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair))))

theorem norm_std (a : Nat) (c : Column) : norm StdM (StdM.pair a (encode c)) =
    encode (normC a c) := by
  unfold norm
  rw [compute_std]
  simp only [normalized,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair,ofNat_encode]

open BTBMS.Scan R4Validity

theorem columns_norm (a : Nat) (x : Expr) : (normE a x).columns = x.columns.map (normC a) := by
  cases x with
  | nil => rfl
  | snoc p c => rw [normE,Expr.columns,Expr.columns,columns_norm a p,List.map_append];rfl

theorem entries_norm (a : Nat) (c : Column) : (normC a c).entries =
    c.entries.map (fun e => (freeze a (e.1-1)+1,normE a e.2)) := by
  cases c with
  | nil => rfl
  | snoc p v h => rw [normC,Column.entries,Column.entries,entries_norm a p,List.map_append];rfl

theorem norm_enc (a : Nat) (E : BTBMS.Forest) : normE a (enc E) = enc (E.map (freeze a)) := by
  match E with
  | .node cs =>
    apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
    simp only [columns_norm,columns,BTBMS.Tree.cols,BTBMS.Tree.map,treeMapCols_eq_map,List.map_map]
    refine List.map_congr_left fun c hc => ?_
    apply TBMSY.BTBMS.NER.Raw.column_eq
    simp only [Function.comp_apply,entries_norm,entries,treeMapCol_eq_map,List.map_map]
    refine List.map_congr_left fun ⟨p,F⟩ hf => ?_
    simp only [Function.comp_apply,cell,Nat.add_sub_cancel,norm_enc a F]
termination_by sizeOf E
decreasing_by
  have b := List.sizeOf_lt_of_mem hc
  have d := List.sizeOf_lt_of_mem hf
  simp at d ⊢;omega

theorem norm_col (a : Nat) (c : BTBMS.Column) : normC a (col c) = col (BTBMS.Tree.mapCol (freeze a) c) := by
  apply TBMSY.BTBMS.NER.Raw.column_eq
  simp only [entries_norm,entries,treeMapCol_eq_map,List.map_map,Function.comp_def,cell,Nat.add_sub_cancel,norm_enc]
end
end R5WRebase
