import R5ZHZYBareTower
/-! 第一次最高层付款只需保留低层的单个动态字母。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5ZHZYBare
open R5PointAnchor (code gen child)
open R5TriProbe (R)
open R5ZFullPairRank.Copy (t)
open R5WReselectReview (Cut)
open OneY OneY.Numeric OneY.Normalization
open R5ZHZYCut
noncomputable section

theorem bad (n : ℕ) : Bad (t false n) ⟨1,0,n⟩ := by
  have l : n+1 < (t false n).values.length := by rw [R5ZFullPairRank.Copy.size];omega
  have a : BadAt (base (t false n)) 1 0 (n+1) n := by
    refine ⟨R5ZFullPairRank.Copy.capParent l,?_⟩
    exact (R5ZFullPairRank.Copy.midValue l).trans
      (congrArg (·+1) (R5ZFullPairRank.Copy.midValue (x:=n) (by omega : n < (t false n).values.length))).symm
  rw [Bad,length,R5ZFullPairRank.Copy.size,show n+2-1 = n+1 by omega]
  cases h : findBadRoot (t false n).values (t false n).legal (n+1) with
  | none =>
    have k := (findBadRoot_none_iff _ _ _).mp h
    have b : (ofSequence (t false n).values).forest.parent (n+1) = some n :=
      R5ZFullPairRank.Copy.parent (p:=false) (i:=0) (r:=0) (by decide) l (Nat.zero_le _)
    rw [k] at b;contradiction
  | some z => exact congrArg some (rootAddress_unique (findBadRoot_sound _ _ _ h).2 a)

def padRow (n : ℕ) : R5ZHZYCut.Row := [(n,d n)]

def middle (n : ℕ) := tip n [(n,stack n 0 1),(n,.empty)]

theorem pad_read (n : ℕ) : Read (n+1) (padRow n) := by
  refine ⟨?_,.inr ⟨n,d n,[],rfl,rfl,ew.trans (wd _)⟩⟩
  intro a ha
  obtain rfl := List.mem_singleton.mp ha
  exact ⟨Nat.lt_succ_self _,validD (Nat.lt_succ_self _)⟩

theorem middle_code (n : ℕ) : R4Validity.enc (middle n) =
    (code (A n)).snoc ((physical (n+1) (padRow n)).snoc (n+1) .nil) := by
  rw [middle,tip_enc]
  simp only [stack_succ,stack_zero,R4Validity.col,R4Validity.cell,R4Validity.enc_empty,R4Validity.enc_node,
    List.map_cons,List.map_nil];rfl

theorem shape (n : ℕ) : Shape (code (A n)) :=
  rows_iff.mp (R5ZHZYMountain.array_shape (rawA n))

theorem middle_path (n : ℕ) : R4Prefix.Path (R4Validity.enc (middle n)) (code (A (n+1))) := by
  have don := donors (shape n) (len n) (Nat.succ_pos n) (P:=[]) (p:=n) (a:=S)
    (.inr ⟨n,S,[],rfl,rfl,ew.trans ((wd n).trans (dS n))⟩)
  have generated := gen (A (n+1))
  rw [middle_code,code_succ];rw [code_succ] at generated
  exact write (a:=S) (v:=[d n]) don generated (validS _) (by simp [WordPrice.Desc])
    (by simp [validD (Nat.lt_succ_self n),dS])

def Q (n : ℕ) : Cut := (R5PointAnchor.of_path (x:=A (n+1)) (middle_path n)).choose

theorem codeQ (n : ℕ) : code (Q n) = R4Validity.enc (middle n) :=
  (R5PointAnchor.of_path (x:=A (n+1)) (middle_path n)).choose_spec.1

theorem rawQ (n : ℕ) : (Q n).val.val = middle n := R4Validity.enc_injective (codeQ n)

theorem prepend_lt {α : Type} [LinearOrder α] {a b : List α} (p : List α) (h : a < b) : p ++ a < p ++ b := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact List.cons_lt_cons_self.mpr ih

open R5Z.Phys in
theorem middle_lt (n : ℕ) : R (Q n) < R (child (A (n+1)) 2) := by
  rw [R5TriProbe.compare,rawQ,expand_stack,middle,tower,tip,tip,board_lt,board,board,
    List.map_append,List.map_append]
  apply prepend_lt
  apply List.Lex.rel
  apply List.Lex.rel
  apply Prod.Lex.right
  rw [stack_succ,stack_zero,stack_succ]
  apply (board_lt _ _).mpr
  apply List.Lex.rel
  apply List.Lex.cons
  apply List.Lex.rel
  exact Prod.Lex.right _ (BTBMS.Forest.empty_lt (by simp [stack_succ,BTBMS.Tree.empty]))
end
end R5ZHZYBare
