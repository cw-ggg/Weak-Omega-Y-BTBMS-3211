import R5SeriesSingleRun
import R5SeriesSixMatch

/-! 在实词上识别末添 6 及其任意孩子。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Series.Six
open OmegaY.Expansion.Dynamics (GeneratedExpr next_run)
open OmegaY.PTO (rho)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5Series.Program (header D readHeader ok_slot len_blocks)
open R5Series.Ord (mix Jk mixcode)
open TBMS.Native R4Validity

def word (K : ℕ) := R5PointWeak.X (K+4) 6
def top (K : ℕ) : BTBMS.Forest := .node ((header K ++ [D]) ++ [[(2,.empty),(0,.empty)]])

def weak (K : ℕ) : Option ℕ → List ℕ
  | none => word K
  | some n => (OmegaY.Expansion.expand (word K) n).toOption.getD []

def ordinary (K : ℕ) : Option ℕ → BTBMS.Forest
  | none => top K
  | some n => (BTBMS.expand (top K) n).getD .empty

def pos (l : ℕ) : Option ℕ := if l = 1 then none else some (l/3)

def toOrdinary (s : List ℕ) : Option BTBMS.Forest :=
  let K := s[1]?.getD 0 - 4
  let a := pos (s.length-5)
  if weak K a = s then some (ordinary K a) else none

def toWeak (x : BTBMS.Forest) : Option (List ℕ) :=
  let cs := (enc x).columns
  let K := readHeader (cs[1]?.getD .nil)
  let a := pos (cs.length-3)
  if ordinary K a = x then some (weak K a) else none

noncomputable section

def y (K : ℕ) (a : Option ℕ) : GeneratedExpr := a.elim (six (K+1)) (OmegaY.PTO.child (six (K+1)))
def b (K : ℕ) (a : Option ℕ) : Cut := a.elim (mix (K+1)) (R5PointAnchor.child (mix (K+1)))

theorem rank_pair (K : ℕ) (a : Option ℕ) : rho (y K a) = R (b K a) := by
  cases a with
  | none => exact six_eq K
  | some n => exact six_children K n

theorem value (K : ℕ) : (six (K+1)).val.val = word K := high_val _

theorem y_eq (K : ℕ) (a : Option ℕ) : (y K a).val.val = weak K a := by
  cases a with
  | none => exact value K
  | some n => rw [weak,← value,next_run];rfl

theorem top_val (K : ℕ) : (mix (K+1)).val.val = top K := by
  apply enc_injective;change R5PointAnchor.code (mix (K+1)) = _
  rw [mixcode,Ord.codeJ,top,enc_snoc,enc_snoc,Program.encD]
  simp only [col,List.map_cons,List.map_nil,cell,enc_empty];rfl

theorem b_eq (K : ℕ) (a : Option ℕ) : (b K a).val.val = ordinary K a := by
  cases a with
  | none => exact top_val K
  | some n => rw [ordinary,← top_val,R5PointAnchor.expand];rfl

theorem step_id (n : ℕ) : pos (n*3) = some n := by simp [pos]

theorem readY (K : ℕ) (a : Option ℕ) :
    (weak K a)[1]?.getD 0 - 4 = K ∧ pos ((weak K a).length-5) = a := by
  cases a with
  | none => simp [weak,word,R5PointWeak.X,R5PointWeak.A,pos]
  | some n =>
    rw [← y_eq]
    let s := six (K+1)
    change (OmegaY.PTO.child s n).val.val[1]?.getD 0 - 4 = K ∧
      pos ((OmegaY.PTO.child s n).val.val.length-5) = some n
    have l : (OmegaY.PTO.child s n).val.val.length = 5+n*3 := by
      have g := congrArg OmegaY.Normalization.Scale.Table.n (native s
        (show (board s).n = 6 from high_size _) (six_peak (K+1)) n)
      rw [board,OmegaY.Normalization.Scale.code_n,term_n,OmegaY.Normalization.Scale.Table.border] at g
      exact g
    rw [l,Nat.add_sub_cancel_left,step_id];refine ⟨?_,rfl⟩
    obtain ⟨t,r⟩ := OmegaY.Expansion.Dynamics.next_prefix s.val (Nat.zero_le n)
    change (OmegaY.Expansion.Dynamics.next s.val n).val[1]?.getD 0 - 4 = K
    rw [← r,OmegaY.Expansion.Dynamics.next_zero,value];rfl

theorem readB (K : ℕ) (a : Option ℕ) :
    readHeader ((enc (ordinary K a)).columns[1]?.getD .nil) = K ∧
    pos ((enc (ordinary K a)).columns.length-3) = a := by
  rw [← b_eq]
  change readHeader ((R5PointAnchor.code (b K a)).columns[1]?.getD .nil) = K ∧
    pos ((R5PointAnchor.code (b K a)).columns.length-3) = a
  cases a with
  | none => simp only [b,Option.elim,mixcode,Expr.columns,Ord.Jcols];exact ⟨ok_slot K,rfl⟩
  | some n =>
    simp only [b,Option.elim,Ord.mixcols,Ord.Jcols]
    refine ⟨ok_slot K,?_⟩
    rw [List.length_append,len_blocks];simp [step_id]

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
end R5Series.Six
