import R5SeriesFigureArchClear

/-! 原始字典序夹逼给出两侧独立截点。后继字面比较界本身不必生成。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open Affine (num num_take)
open Grid (dbl)
open R5PointAnchor (bare)

theorem rest (l : s.1 < t.1) (u : t.1 < (peak s).1) (l' : s.2 < t.2) (u' : t.2 < (peak s).2)
    (w : 0 < i) : Rest i 5 s t := by
  have d : t.1 < s.1 ++ [5] := u.trans (before _ (by decide))
  have v : t.1.take s.1.length = s.1 := by
    have m := All.take_le d.le s.1.length
    have k := All.take_le l.le s.1.length
    rw [List.take_left] at m;rw [List.take_length] at k
    exact m.antisymm k
  have w0 : s.1.length < t.1.length := lt_of_not_ge fun z => l.ne (v.symm.trans (List.take_of_length_le z))
  have y : (s.1 ++ [5]).length = s.1.length+1 := by rw [List.length_append];rfl
  have k := All.deficit (t:=s.1 ++ [5]) w0 (by omega) (by rw [List.take_left,v]) d.le
    (by rw [← y,List.take_length];intro m;exact d.not_ge (m ▸ pre_le t.1 _))
  have eqn : num (s.1 ++ [5]) s.1.length = 5 := by rw [num,List.getElem?_concat_length];rfl
  rw [eqn] at k
  have q0 : (cut (peak s) (width s)).2 = s.2 := by
    apply All.cols_inj;rw [cols_cut,peak_cols,Fall.four_cols,List.append_assoc,Figure.width,List.take_left]
  have g : (cut t (width s)).2 = s.2 := ((All.cut_le u'.le _).trans_eq q0).antisymm
    ((All.full s le_rfl).symm.trans_le (All.cut_le l'.le _))
  have z : (cols t).take (width s) = cols s := by
    rw [← cols_cut];exact congrArg (fun x => (R4Validity.enc x).columns) g
  have ww : width s < width t := lt_of_not_ge fun x => l'.ne (g.symm.trans (All.full t x))
  let c := (cols t)[width s]'ww
  have m : (cols t)[width s]? = some c := List.getElem?_eq_getElem ww
  have k0 : All.prior (cols (peak s)) (cols s ++ [bare (i+1)]) := by
    rw [peak_cols,Fall.four_cols,List.append_assoc]
    apply All.prior.prepend
    rw [List.cons_append,List.nil_append,All.prior,List.map_cons,TBMS.Native.lexRun,All.below_bare w]
  let b0 : Data := ([],.node (s.2.cols ++ [[(i,.empty)]]))
  have b1 : cols b0 = cols s ++ [bare (i+1)] := by
    simp only [b0,cols,R4Validity.col,R4Validity.cell,R4Validity.enc_empty,R4Validity.columns,BTBMS.Tree.cols,List.map_append,List.map_cons,List.map_nil];rfl
  rw [← b1,All.prior_iff] at k0
  have l0 := (All.prior_iff _ _).mpr (u'.trans k0)
  rw [b1] at l0
  exact ⟨v,z,w0,k,ww,c,m,last (by rw [Figure.width,List.take_left];exact z) m
    (by rw [Figure.width,List.getElem?_concat_length]) (by rw [Figure.width,List.length_append];rfl) l0⟩

theorem edge_Y (f : Holds K s q) (w : t = roof s q ∨ Rest (width s) 5 (roof s q) t) :
    takeY s.1 t.1 = (roof s q).1 := by
  have h := roof_len f.cap s
  have l := (Zero.lower f.cap).1
  unfold takeY
  rcases w with rfl|m
  · rw [edge_all _ (fun i g z => mt of_decide_eq_true (clearY s f.cap i g z).not_gt),List.take_length]
  have k : s.1.length+1 ≤ (roof s q).1.length := by omega
  rw [edge_at _ k m.word (decide_eq_true m.digit) ?_,m.left]
  intro i g z u
  have y := clearY s f.cap i g z
  rw [← m.left,num_take _ z] at y;exact y.not_gt (of_decide_eq_true u)

theorem edge_B (f : Holds K s q) (w : t = roof s q ∨ Rest (width s) 5 (roof s q) t) :
    takeB s.2 t.2 = (roof s q).2 := by
  have h := roof_width s q
  rw [takeB,← Nest.Floor.wide,← Nest.Floor.wide]
  rcases w with rfl|m
  · rw [edge_all _ ?_];exact All.full _ le_rfl
    intro i g _ u;obtain ⟨_,z,k⟩ := (small_iff _ _ _).mp u;exact clearB f i g _ z k
  have k : width s+1 ≤ width (roof s q) := by omega
  rw [edge_at _ k m.width ((small_iff _ _ _).mpr m.col) ?_]
  · apply All.cols_inj (p:=cut t (width (roof s q)));rw [cols_cut,m.right]
  intro i g z u;obtain ⟨_,e,d⟩ := (small_iff _ _ _).mp u
  rw [← List.getElem?_take_of_lt z,m.right] at e;exact clearB f i g _ e d

end R5Series.Figure.Gate.Arch
