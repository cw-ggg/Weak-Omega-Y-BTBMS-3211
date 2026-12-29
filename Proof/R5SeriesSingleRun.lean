import R5SeriesSingle
import R5SeriesAll

/-! 末 2 和单头及任意倍项的两向可计算变换。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Series.Single
open TBMS.Native R4Validity
open R5PointAnchor (code bare)
open R5Series.Program (header readHeader ok_slot len_blocks)
open R5WReselectReview (Cut)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5TriProbe (R)
open OmegaY.PTO (rho)

def weak (K : ℕ) : Option ℕ → List ℕ
  | none => [1,K+4,2]
  | some n => (OmegaY.Expansion.expand [1,K+4,2] n).toOption.getD []

def head (K : ℕ) : BTBMS.Forest := .node (header K ++ [[(0,.empty)]])

def ordinary (K : ℕ) : Option ℕ → BTBMS.Forest
  | none => head K
  | some n => (BTBMS.expand (head K) n).getD .empty

def pos (l : ℕ) : Option ℕ := if l = 3 then none else some ((l-2)/2)

def toOrdinary (s : List ℕ) : Option BTBMS.Forest :=
  let K := s[1]?.getD 0 - 4
  let a := pos s.length
  if weak K a = s then some (ordinary K a) else none

def toWeak (x : BTBMS.Forest) : Option (List ℕ) :=
  let cs := (enc x).columns
  let K := readHeader (cs[1]?.getD .nil)
  let a := pos cs.length
  if ordinary K a = x then some (weak K a) else none

noncomputable section

def y (K : ℕ) (a : Option ℕ) : GeneratedExpr := a.elim (W K) (OmegaY.PTO.child (W K))
def b (K : ℕ) (a : Option ℕ) : Cut := a.elim (B (K+1)) (R5PointAnchor.child (B (K+1)))

theorem rank_pair (K : ℕ) (a : Option ℕ) : rho (y K a) = R (b K a) := by
  cases a with
  | none => exact rank K
  | some n => exact children K n

theorem y_eq (K : ℕ) (a : Option ℕ) : (y K a).val.val = weak K a := by
  cases a with
  | none => exact W_val K
  | some n => rw [weak,← W_val,OmegaY.Expansion.Dynamics.next_run];rfl

theorem head_val (K : ℕ) : (B (K+1)).val.val = head K := by
  apply enc_injective;change code (B (K+1)) = _
  rw [B_code,head,enc_snoc];simp only [col,List.map_cons,List.map_nil,cell,enc_empty];rfl

theorem b_eq (K : ℕ) (a : Option ℕ) : (b K a).val.val = ordinary K a := by
  cases a with
  | none => exact head_val K
  | some n => rw [ordinary,← head_val,R5PointAnchor.expand];rfl

theorem step_id (n : ℕ) : pos (2+n*2) = some n := by simp [pos];omega

theorem readY (K : ℕ) (a : Option ℕ) :
    (weak K a)[1]?.getD 0 - 4 = K ∧ pos (weak K a).length = a := by
  cases a with
  | none => simp [weak,pos]
  | some n =>
    rw [← y_eq]
    change (OmegaY.PTO.child (W K) n).val.val[1]?.getD 0 - 4 = K ∧ _
    refine ⟨?_,(congrArg pos (W_width K n)).trans (step_id n)⟩
    cases n with
    | zero =>
      change (OmegaY.Expansion.Dynamics.next (W K).val 0).val[1]?.getD 0 - 4 = K
      rw [OmegaY.Expansion.Dynamics.next_zero,W_val];simp
    | succ n => obtain ⟨t,e⟩ := W_pre K n;rw [e];simp

theorem readB (K : ℕ) (a : Option ℕ) :
    readHeader ((enc (ordinary K a)).columns[1]?.getD .nil) = K ∧
    pos (enc (ordinary K a)).columns.length = a := by
  rw [← b_eq]
  change readHeader ((code (b K a)).columns[1]?.getD .nil) = K ∧ pos (code (b K a)).columns.length = a
  cases a with
  | none =>
    change readHeader ((code (B (K+1))).columns[1]?.getD .nil) = K ∧ pos (code (B (K+1))).columns.length = _
    rw [B_code,Expr.columns,N_code];exact ⟨ok_slot K,rfl⟩
  | some n =>
    let t := R5PointAnchor.child (B (K+1)) n
    change readHeader ((code t).columns[1]?.getD .nil) = K ∧ pos (code t).columns.length = _
    rw [R5PointAnchor.step_cols (B_code _) (N_code _) n,N_code]
    refine ⟨ok_slot K,?_⟩
    rw [List.length_append,len_blocks];exact step_id n

theorem pair (K : ℕ) (a : Option ℕ) : toOrdinary (y K a).val.val = some (b K a).val.val ∧
    toWeak (b K a).val.val = some (y K a).val.val ∧ rho (y K a) = R (b K a) := by
  rw [y_eq,b_eq]
  refine ⟨?_,?_,rank_pair _ _⟩
  · simp [toOrdinary,(readY K a).1,(readY K a).2]
  · simp [toWeak,(readB K a).1,(readB K a).2]

theorem graph (s : List ℕ) (x : BTBMS.Forest) : toOrdinary s = some x ↔
    ∃ K a, s = weak K a ∧ x = ordinary K a := by
  constructor
  · unfold toOrdinary;dsimp;split
    · next e => exact fun h => ⟨_,_,e.symm,(Option.some.inj h).symm⟩
    simp
  rintro ⟨K,a,rfl,rfl⟩
  rw [← y_eq,← b_eq];exact (pair _ _).1

theorem inverse (s : List ℕ) (x : BTBMS.Forest) : toOrdinary s = some x ↔ toWeak x = some s := by
  rw [graph]
  constructor
  · rintro ⟨K,a,rfl,rfl⟩;rw [← y_eq,← b_eq];exact (pair _ _).2.1
  unfold toWeak;dsimp;split
  · next e => exact fun h => ⟨_,_,(Option.some.inj h).symm,e.symm⟩
  simp

end
end R5Series.Single
