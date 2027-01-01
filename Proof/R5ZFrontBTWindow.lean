import R5ZFrontBTGateNative
import R5ZPhysAdvance

/-! 空根后的首槽已决定普通共尾截界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFrontBTWindow
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT
open R5ZFrontBTGate
open R5ZRaisedBT (limitAt twice)
open R5ZStableBT (decodeHead)
open R5ZZoneBTRun (supportLeaves RealHead)
open R5Z.Cantor (Codec)
open R5Z.Cantor.Queries (Tagged)
variable {H F : Forest} {R : List Column} {U : Column}

abbrev height (x n : ℕ) : Forest := .node (List.replicate n (twice x))

theorem relative (x n : ℕ) : relKey x (height x n) = pureFee n := by
  simp only [relKey,Tree.map,treeMapCols_eq_map,List.map_replicate,twice,treeMapCol_eq_map,List.map_cons,
    lt_self_iff_false,ite_false,Nat.sub_self]
  rfl

theorem width_le (F : Forest) : (relKey 1 F).cols.length ≤ mu F := by
  obtain ⟨cs⟩ := F
  simp only [relKey,Tree.map,treeMapCols_eq_map,Tree.cols,List.length_map]
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    have p := mu_pos_E2 (F:=.node [c]) (by simp [Tree.cols])
    rw [List.length_cons,show c::cs = [c] ++ cs from rfl,mu_app];omega

theorem first_lt (F : Forest) (U : Column) (R : List Column) (n : ℕ) :
    Tree.node ([]::((0,F)::U)::R) < limitAt n ↔ relKey 1 F < pureFee (n+1) := by
  rw [← relative 1,relKey_lt_iff,limitAt,board_lt]
  change tokens ([] : Column) :: tokens ((0,F)::U) :: board R <
    tokens ([] : Column) :: tokens [(0,height 1 (n+1))] :: [] ↔ _
  simp only [List.cons_lt_cons_iff,lt_self_iff_false,true_and,false_or,List.not_lt_nil,and_false,
    or_false,tokens_cons,Prod.Lex.lt_iff,ofLex_toLex,show tokens ([] : Column) = [] from rfl]

/-- 对齐的第一行尚未使用原生性或列合法性。 -/
theorem first_slot (s : Shape H) : ∃ F U R, decodeHead H = Tree.node ([]::((0,F)::U)::R) := by
  obtain ⟨c,R,k⟩ := List.exists_cons_of_ne_nil s.nonempty
  have t := s.tall c (by rw [k];exact .head _)
  obtain ⟨⟨p,F⟩,U,rfl⟩ := List.exists_cons_of_ne_nil (show c ≠ [] by intro e;subst c;contradiction)
  have a := (original s).2.1
  unfold R5ZRaisedBT.AtRoot at a
  have zero : p = 0 := by
    generalize H.cols.tail = X at a
    rw [k] at a
    generalize y : ((p,F)::U)::R = Y at a
    cases a with
    | nil => contradiction
    | gap l =>
      have b := l.lt
      simp only [List.length_cons,List.length_nil] at b
      have j := congrArg Prod.fst (List.cons.inj (List.cons.inj y).1).1
      change p = _ - 1 at j
      omega
    | keep es _ _ l =>
      cases es with
      | nil => cases (List.cons.inj y).1
      | cons x xs =>
        have b := (l x (.head _)).lt
        simp only [List.length_cons,List.length_nil] at b
        have j := congrArg Prod.fst (List.cons.inj (List.cons.inj y).1).1
        change p = x.1 - 1 at j
        omega
  subst p
  exact ⟨F,U,R,congrArg (fun cs => Tree.node ([]::cs)) k⟩

/-- 只读空根之后第一列的首槽。 -/
def test (H : Forest) : Bool := freshTest 1 (row (decodeHead H) (outer 1))

theorem first_test (e : decodeHead H = Tree.node ([]::((0,F)::U)::R)) :
    test H = true ↔ ∃ j, relKey 1 F < pureFee j := by
  change freshTest ((outer 1).num 0) _ = true ↔ _
  rw [fresh_iff,e]
  constructor
  · intro h;exact h (q:=0) rfl rfl rfl
  rintro b _ _ _ p a T k
  change (0,relKey 1 F) :: priceRow 1 U = (p,a)::T at k
  cases k;exact b

theorem window_iff (s : Shape H) : Window H ↔ test H = true := by
  obtain ⟨F,U,R,e⟩ := first_slot s
  rw [first_test e,Window,e,first_lt]
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨j,l⟩
  have k := mu_sub (F:=.node ([]::((0,F)::U)::R)) (bs:=[[]]) (cs:=R) (a:=(0,F)::U)
    rfl (v:=(0,F)) (.head _)
  change mu F < _ at k
  exact (shorten_pure l).trans_le (pure_mono.monotone (by have := width_le F;omega))

theorem permit (s : Provisional H) (t : Tagged Codec.forests (supportLeaves H)) :
    RealHead H ↔ Deferred H ∧ test H = true := by
  rw [permit_iff s t,window_iff s.toShape]
end R5ZFrontBTWindow
