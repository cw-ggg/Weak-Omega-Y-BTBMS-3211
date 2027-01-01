import R5ZYLiftPosition
import R5ZStableSeedsOuter
import R4PrefixInner

/-! 在任意正数份双宿主后，截末槽至单宿主或空高。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
namespace R5ZFullPairRank
open BTBMS (Forest)
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open KCheck.UnderK.Second (bare)
open R5TriProbe (R A follow)
open R5PointAnchor (child code)
open R4Validity (enc enc_node enc_empty col cell)
open R5WReselectReview (Cut)

def pair (u : ℕ) : ℕ × Forest := (u,.node [[(u+1,.empty),(u+1,.empty)]])
def endSlot (u : ℕ) (p : Bool) : ℕ × Forest := (u,if p then .node [[(u+1,.empty)]] else .empty)
def row (u k : ℕ) (p : Bool) := List.replicate (k+1) (pair u) ++ [endSlot u p]
def target (k : ℕ) (p : Bool) : Forest := .node [[],row 0 k p]
def slots (k n : ℕ) : Forest := .node [[],List.replicate (k+1) (pair 0) ++ List.replicate n (0,.empty)]

def front (k : ℕ) := col (List.replicate (k+1) (pair 0))
def top (p : Bool) : Expr := if p then Expr.nil.snoc (bare 2) else .nil

theorem spelled (k : ℕ) (p : Bool) : enc (target k p) = one.snoc ((front k).snoc 1 (top p)) := by
  rw [target,enc_node,List.map_cons,List.map_cons,List.map_nil]
  change one.snoc (col (row 0 k p)) = _
  apply congrArg (Expr.snoc one)
  apply column_eq
  rw [R4Validity.entries,Column.entries,front,R4Validity.entries,row,List.map_append]
  cases p <;> simp only [endSlot,cell,enc_empty,enc_node,col,List.map_cons,List.map_nil,if_true,Bool.false_eq_true,if_false] <;> rfl

theorem full (k : ℕ) : enc (A 1 (k+2)) =
    one.snoc ((front k).snoc 1 (Expr.nil.snoc ((bare 2).snoc 2 .nil))) := by
  change enc (.node [[],List.replicate (k+2) (pair 0)]) = _
  rw [enc_node,List.map_cons,List.map_cons,List.map_nil]
  change one.snoc (col (List.replicate (k+2) (pair 0))) = _
  apply congrArg (Expr.snoc one)
  apply column_eq
  rw [R4Validity.entries,Column.entries,front,R4Validity.entries,List.replicate_succ',List.map_append]
  simp only [List.map_cons,List.map_nil,pair,cell,enc_node,col,enc_empty];rfl

theorem drop (k : ℕ) (p : Bool) : ∃ ns, follow (A 1 (k+2)) ns = some (target k p) := by
  have a := R5TriProbe.children 1 (k+1)
  have g := R4Validity.generated_of_std a.1
  have e : R4Prefix.Path (enc (target k p)) (enc (A 1 (k+2))) := by
    rw [spelled,full]
    rw [full] at g
    cases p
    · exact R4Prefix.to_bare g
    exact R4Prefix.inner_erase g (by simp [bare]) (by simp [R4Prefix.Naked,bare,Column.entries]) le_rfl
  obtain ⟨ns,h⟩ := path_walk e
  exact ⟨ns,(R5TriProbe.decode a.1 h).1⟩

noncomputable section

def dst (k : ℕ) (p : Bool) : Cut :=
  R5ZChain.Path.step (R5TriProbe.child 1 (k+1)) (drop k p).choose

theorem raw (k : ℕ) (p : Bool) : (dst k p).val.val = target k p :=
  Option.some.inj ((R5ZChain.Path.run _ _).symm.trans (drop k p).choose_spec)

theorem standard (k : ℕ) (p : Bool) : BTBMS.IsStd (target k p) := (raw k p) ▸ (dst k p).val.property

theorem near (p : Bool) : follow (A 1 2) (if p then [1,1,0,0,1,0] else [0]) = some (target 0 p) := by
  apply (R5TriProbe.decode (R5TriProbe.children 1 1).1 _).1
  rw [spelled,full]
  simp only [front,Nat.zero_add,List.replicate_one,List.map_cons,List.map_nil,pair,cell,enc_node,col,enc_empty]
  cases p <;> decide +kernel

theorem live (k : ℕ) (p : Bool) : R5PointAnchor.Live (code (dst k p)) := by
  rw [code,raw,spelled];exact ⟨_,_,_,_,rfl⟩

theorem front_ne (k : ℕ) : front k ≠ .nil := by
  intro h
  have g := congrArg Column.entries h
  rw [front,R4Validity.entries,List.replicate_succ,List.map_cons] at g
  contradiction

theorem special (k n : ℕ) : (child (dst k true) n).val.val = slots k n := by
  apply R4Validity.enc_injective
  apply R5PointAnchor.next_code
  rw [code,raw,spelled,slots,enc_node,List.map_cons,List.map_cons,List.map_nil]
  have a : col (List.replicate (k+1) (pair 0) ++ List.replicate n (0,.empty)) =
      TBMS.Floor.refine (front k) 1 (List.replicate n .nil) := by
    apply column_eq
    rw [R4Validity.entries,TBMS.Floor.refine_entries,front,R4Validity.entries,List.map_append,
      List.map_replicate,List.map_replicate,List.map_replicate]
    simp only [cell,enc_empty]
  rw [a]
  change Raw.fs (one.snoc ((front k).snoc 1 (Expr.nil.snoc (bare 2)))) n = _
  rw [Raw.fs,run]
  simp [locate,bare,front_ne,dropLast,one,Expr.columns]
  try rfl

theorem zero (k : ℕ) : child (dst k true) 0 = R5TriProbe.child 1 k := by
  apply Subtype.ext;apply Subtype.ext;rw [special,slots,List.replicate_zero,List.append_nil];rfl

theorem first (k : ℕ) : child (dst k true) 1 = dst k false := by
  apply Subtype.ext;apply Subtype.ext;rw [special,raw];rfl
end
end R5ZFullPairRank
