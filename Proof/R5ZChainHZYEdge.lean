import R5ZChainHZYTest
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY
open OmegaY.Expansion Dynamics OmegaY.Normalization Scale Scale.Table
open OmegaY.PTO (rho child)
open R5Series (G minG)
open scoped Classical
noncomputable section

theorem reverse (y : ZeroY.Expr) (h : OneY.Numeric.Generated y) (a : y.values ≤ [1,3,9]) :
    ∃ v : GeneratedExpr, v.val.val = y.values ∧ Common v := by
  rw [← nine_word] at a
  rcases a.eq_or_lt with e|l
  · exact ⟨nine,e.symm,shared nine_word.le⟩
  have u : OneY.Numeric.GeneratedLt ⟨y,h⟩ ⟨Bridge.read nine.val,nine_one⟩ := by
    change ZeroY.SeqLt y.values nine.val.val
    generalize y.values = p at l ⊢;generalize nine.val.val = q at l ⊢
    induction (List.lt_iff_lex_lt _ _).mp l with
    | nil => exact .nil _ _
    | rel t => exact .head t
    | cons _ ih => exact .tail _ (ih (by assumption))
  have z := OneY.Numeric.path_of_strictDescent ((OneY.Numeric.generated_exprLt_iff OneY.Normalization.wf _ _).mp u)
  have k := (Bridge.small_standard _ nine.property).mpr (by
    change nine.val.val < [1,4];rw [nine_word];decide)
  obtain ⟨v,d,rfl⟩ := R5Z.Base.copy k z
  obtain ⟨i,b⟩ := nine.property
  exact ⟨⟨v,i,b.trans d⟩,rfl,shared (l.le.trans nine_word.le)⟩

theorem same_domain (y : ZeroY.Expr) (a : y.values ≤ [1,3,9]) : OneY.Numeric.Generated y ↔
    ∃ v : GeneratedExpr, v.val.val = y.values := by
  refine ⟨fun h => (reverse y h a).imp fun _ d => d.1,?_⟩
  rintro ⟨v,b⟩
  rw [← show Bridge.read v.val = y from ZeroY.Expr.ext b];exact (shared (v:=v) (b.le.trans a)).generated

namespace Edge
abbrev p (n : ℕ) := (lvl n 1 le_rfl).peak
abbrev y (n : ℕ) := child (right n) 1

theorem front (n : ℕ) : (y n).val.val.take (8+n*3+1) = (left n).val.val := by
  have a := lower_code (s:=(right n).val) (t:=(left n).val) (right_word n) (by omega)
    (by rw [left_word,show 24+19*n-1 = 23+19*n by omega])
  rw [show (sequence 0 n).length = 8+n*3 by rw [← formula];exact width _ _] at a
  obtain ⟨h,i,b,f⟩ := a
  obtain ⟨rfl,rfl⟩ := b.unique (p n)
  have e : Dynamics.take (y n).val (8+n*3+1) = (left n).val := by
    apply code_injective;rw [code_take,← R5Series.board,y,R5Series.native (right n) (size n 1 le_rfl) b]
    exact (R5Global.Power.lower b).trans f
  exact congrArg Subtype.val e

theorem link (n : ℕ) : R5Series.board (y n) G (8+n*3) (8+n*3+1) := by
  have a : Same (R5Series.term (p n) 0) (Blocks.B n 0) (8+n*3) := by
    refine (R5Series.term_pre _ _).trans (Same.trans ?_ (R5Series.term_pre _ _).symm)
    rw [← show (sequence 0 n).length = 8+n*3 by rw [← formula];exact width _ _]
    exact code_front (right_word n) (left_word n)
  have e := Blocks.near n 0 4 le_rfl (by rw [Blocks.shape];omega)
  have c := (R5Series.periodic (p n) 0).carry (by rw [R5Series.term_n,border];omega : 4+1 < _)
    ((a (by omega : 4+1 < 8+n*3)).mpr e)
  rw [push_right (by decide : 4 ≤ 4),push_right (by decide : 4 ≤ 4+1),
    show 4+(8+n*3-4) = 8+n*3 by omega,show 4+1+(8+n*3-4) = 8+n*3+1 by omega] at c
  rw [y,right,physical];exact c

theorem rise (n : ℕ) : ∃ v t, (y n).val.val = (left n).val.val ++ v :: t ∧ 23+19*n < v := by
  let s := (y n).val
  let j := 8+n*3
  have b : j+1 < len s := by
    change 8+n*3+1 < (child (slice n 1 le_rfl) 1).val.val.length;rw [child_length];omega
  have k : s.val[j]? = some (23+19*n) := by
    change (y n).val.val[8+n*3]? = _
    rw [← List.getElem?_take_of_lt (by omega : 8+n*3 < 8+n*3+1),front,left_word,
      ← show (sequence 0 n).length = 8+n*3 by rw [← formula];exact width _ _,List.getElem?_concat_length]
  obtain ⟨W,w⟩ := supply (code s) (len s)
  have e := successive w b (link n)
  have u := actual_fee (s:=s) (by unfold j;omega) (by omega) k w (by omega)
  have q := actual_fee (s:=s) (by omega) b (List.getElem?_eq_getElem b) w b.le
  have m : 0 < W (G,j+1) := by rw [w b];omega
  change fee W (col (code s) (j+1)) = fee W (col (code s) j) + W (G,j+1) at e
  refine ⟨s.val[j+1]'b,s.val.drop (j+1+1),?_,by omega⟩
  change s.val = _
  conv => lhs;rw [← List.take_append_drop (j+1) s.val]
  rw [List.drop_eq_getElem_cons b];exact congrArg (· ++ _) (front n)

theorem gap (n i : ℕ) : rho (smallNode n) < rho (child (right n) (i+1)) := by
  obtain ⟨v,t,e,h⟩ := rise n
  have g : rho (smallNode n) < rho (y n) := by
    rw [compare,candidate_word,e];exact List.Lex.append_left _ (.rel (by omega : 5 < v)) _
  apply g.trans_le
  suffices StrictMono (fun i => rho (child (right n) i)) from this.monotone (Nat.succ_pos i)
  apply strictMono_nat_of_lt_succ;intro i
  simp only [← R5Series.core,right,physical];exact R5Series.term_inc _ (by decide) _
end Edge
end
end R5ZChain.HZY
