import R5WChangesWord
import R5WHistoryCursorStd
import R5KRankExit

/-! Count the entire first-parent interval on the visible layer. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WChanges
open BTBMS BTBMS.Closure R4Validity R5KRank
open R5WInternal R5WHistory R5WCode OneY.PairPTO.ACA Encodable Denumerable
open Primrec (fst snd const)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop}
  (R : RawModel W) {f g h : Raw.Func}

def area : R5WBlocks.Scan where
  hit A z := ¬ A.right (A.left z) < A.right z ∨ Below A (A.left (A.left z)) (A.right z) (A.right (A.left z))
  test := (Raw.PR.id.left.right.lt Raw.PR.id.right).neg.or
    (below_pr Raw.PR.id.left.left Raw.PR.id.right Raw.PR.id.left.right)

def endpoint (s i : N) := area.count R (R.pair s i) (len R s)

theorem endpoint_pr (s : Raw.PR f) (i : Raw.PR g) :
    Raw.PR (fun A z => endpoint A (f A z) (g A z)) := area.count_pr.comp ((s.pair i).pair (len_pr s))

variable {E F : Forest} {π : Route} {p : Line} {i j : Nat}

theorem member (v : Context E π p F) (l : i < F.cols.length) :
    (⟨π,i⟩ : ColAddr) ∈ E.colAddrs := (Tree.mem_colAddrs_iff E _).mpr
      (Option.isSome_iff_exists.mpr ⟨_,v.current (List.getElem?_eq_getElem l)⟩)

theorem stack_length (p : Line) (F : Forest) : len StdM (lineCode p F) = p.length + F.cols.length := by
  rw [lineCode,stack_len,List.length_append,columns,List.length_map]

theorem endpoint_std (src : BTBMS.Scan.InL E) (v : Context E π p F) (l : i < F.cols.length) :
    endpoint StdM (lineCode p F) (p.length+i) = p.length + stop E ⟨π,i⟩ := by
  let a : ColAddr := ⟨π,i⟩
  let s := lineCode p F
  let t := StdM.pair s (p.length+i)
  have hi : i < stop E a := row_stop src (member v l)
  have max : stop E a ≤ F.cols.length := by
    by_contra! bad
    have m : (⟨π,F.cols.length⟩ : ColAddr) ∈ blockCols E a := (row_iff src).mpr ⟨l.le,bad⟩
    have some := (Tree.mem_colAddrs_iff ..).mp (block_mem.mp m).1
    simp [Tree.colAt,v.atF] at some
  have hit (r : Nat) (lr : r < len StdM s) : area.sees StdM t r ↔ r < p.length + stop E a := by
    simp only [R5WBlocks.Scan.sees,area,t,StdM.left_pair,StdM.right_pair]
    by_cases e : p.length+i < r
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show p.length ≤ r by omega)
      rw [show s = lineCode p F from rfl,stack_length] at lr
      have h := v.horizontal src (j := j) (r := i) (by omega) (by omega)
      rw [or_iff_right (not_not.mpr e),h,row_iff src]
      exact ⟨fun u => Nat.add_lt_add_left u.2 _,fun u => ⟨Nat.le_of_lt (Nat.lt_of_add_lt_add_left e),
        Nat.lt_of_add_lt_add_left u⟩⟩
    exact iff_of_true (.inl e) (by omega)
  have count (r : Nat) (hr : r ≤ len StdM s) :
      area.count StdM t r = min r (p.length + stop E a) := by
    induction r with
    | zero => exact area.init StdM _
    | succ r ih =>
      change area.count StdM t (StdM.S r) = _
      rw [area.step StdM,ih (by omega)]
      simp only [hit r hr]
      split <;> first | omega | (rw [show StdM.S = Nat.succ from rfl]; omega)
  exact (count _ le_rfl).trans (min_eq_right (by rw [show s = lineCode p F from rfl,stack_length];omega))

abbrev Segment := (Nat × Nat) × Nat × Nat

def build (z : Segment) :=
  let cs := (ofNat TBMS.Native.Expr z.1.1).columns
  TBMS.Native.Expr.ofColumns (ofNat TBMS.Native.Column z.2.1 :: (cs.take z.2.2).drop (z.1.2+1))

theorem build_pr : Primrec build := by
  have a := @fst (Nat × Nat) (Nat × Nat) _ _
  have c := pr_columns.comp ((Primrec.ofNat TBMS.Native.Expr).comp (fst.comp a))
  exact pr_ofColumns.comp (Primrec.list_cons.comp ((Primrec.ofNat TBMS.Native.Column).comp (fst.comp snd))
    (Primrec.list_drop.comp (Primrec.succ.comp (snd.comp a)) (Primrec.list_take.comp (snd.comp snd) c)))

def compose : Raw.Func := compute (fun z => encode (build (ofNat Segment z)))
  (Primrec.encode.comp (build_pr.comp (Primrec.ofNat Segment)))

def whole (s t c : N) := compose R (R.pair (R.pair s t) (R.pair c (endpoint R s t)))

theorem whole_pr (s : Raw.PR f) (i : Raw.PR g) (c : Raw.PR h) :
    Raw.PR (fun A z => whole A (f A z) (g A z) (h A z)) :=
  (show Raw.PR compose from compute_pr _ _).comp ((s.pair i).pair (c.pair (endpoint_pr s i)))

theorem whole_std (src : BTBMS.Scan.InL E) (v : Context E π p F) (l : i < F.cols.length) (k : Nat) :
    whole StdM (lineCode p F) (p.length+i) (encode (col (F.cols[i].drop k))) =
      encode (enc (residual E ⟨π,i⟩ k)) := by
  rw [whole,endpoint_std src v l]
  let z : Segment := ((lineCode p F,p.length+i),encode (col (F.cols[i].drop k)),p.length+stop E ⟨π,i⟩)
  change compose StdM (encode z) = _
  rw [compose,compute_std,ofNat_encode,build]
  have root : (R5KRank.rows E ⟨π,i⟩).getD i [] = F.cols[i] := by
    rw [List.getD_eq_getElem?_getD,R5KRank.rows,List.getElem?_take_of_lt (row_stop src (member v l)),
      v.atF,Option.getD_some,List.getElem?_eq_getElem l];rfl
  simp only [z,lineCode,stackCode,ofNat_encode,TBMSY.Band.list_columns,
    List.take_append,List.take_of_length_le (l := p) (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    Nat.add_assoc,← List.drop_drop,List.drop_left,
    residual,rtF_G5,Tree.cols,root,enc_node,List.map_cons,columns,List.map_drop]
  simp only [R5KRank.rows,v.atF,Option.getD_some,List.map_take]
  rfl
end
end R5WChanges
