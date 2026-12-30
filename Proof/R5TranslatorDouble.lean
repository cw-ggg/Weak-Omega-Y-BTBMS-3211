import R5SeriesFigureAnyNew
import R5TranslatorNested

/-! 在双裸头后缀上比较已有各族和新程序。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Translator.Common
open R5Series R5Series.Figure R5Series.Figure.Nest
open R5PointAnchor (code bare duo)
open TBMS.Native R4Validity
open Grid (dbl)
variable {K j i n : ℕ} {p q : Data}

theorem front_eq (a : Good K p) (b : Good K q) :
    (cols p).take 3 = (cols q).take 3 := (All.double a).base.trans (All.double b).base.symm

theorem fourth (a : Good K p) (b : Good K q) (v : width p = 4) (w : width q = 4)
    (d : (cols p)[3]? = (cols q)[3]?) : p = q := by
  apply a.of_cols b
  have e := All.same (front_eq a b) d
  rwa [List.take_of_length_le v.le,List.take_of_length_le w.le] at e

theorem tiny (a : Good K p) (h : width p ≤ 4) : All.Old p := by
  have t := a.wide
  have r : Reach K (seed K 0) := .start _
  have old {q : Data} (u : Reach K q) (e : p = q) : All.Old p :=
    ⟨K,q,0,u,e.trans (Floor.many_zero q).symm⟩
  by_cases w : width p = 3
  · apply old r
    apply a.of_cols r.good
    have e := front_eq a r.good
    rwa [List.take_of_length_le w.le,List.take_of_length_le (width_seed K 0).le] at e
  have v : width p = 4 := by omega
  obtain ⟨l,x,y,z,e⟩ := All.column a (i:=3) (by decide) (by omega)
  unfold Public at x y
  have g : (All.first p.2 3 = 0 ∧ Digit.parent p.2 3 = 0) ∨
      (All.first p.2 3 = 2 ∧ Digit.parent p.2 3 = 0) ∨
      (All.first p.2 3 = 2 ∧ Digit.parent p.2 3 = 2) := by omega
  rcases g with ⟨f,k⟩|⟨f,k⟩|⟨f,k⟩ <;> rw [f,k] at e
  · obtain ⟨u,_,g⟩ := All.many_last r.good (j:=2) (width_seed K 0) 0
    refine ⟨K,_,1,r,fourth a (Floor.repeats r 1).2 v u (e.trans (g.trans ?_).symm)⟩
    rw [← List.getElem?_take_of_lt (by decide : 2 < 3)]
    change ((enc (seed K 0).2).columns.take 3)[2]? = _
    rw [(All.double r.good).base,Ord.Jcols];rfl
  · exact old (base_last K 0).2 (fourth a (base_last K 0).2.good v (base_last K 0).1.len
      (e.trans (base_last K 0).1.mark.symm))
  · have c : Reach K (seed K 1) := .start _
    have b := c.adjacent (i:=3) le_rfl (by rw [width_seed];decide)
    rw [show top (seed K 1) 3 = 2 from seed_pivot K 0] at b
    exact old c (fourth a c.good v (width_seed _ _) (e.trans b.symm))

theorem notLow (a : Good K p) (b : TBMS.Native.Column) (cs : List TBMS.Native.Column) (m : ℕ)
    (e : cols p = [.nil,b] ++ (List.replicate m duo ++ bare 1 :: cs)) : False := by
  have v : (cols p)[2+m]? = some (bare 1) := by
    rw [e,← List.append_assoc,List.getElem?_append_right (by simp;omega),List.length_append,
      List.length_replicate,show ([.nil,b] : List TBMS.Native.Column).length = 2 by rfl,Nat.sub_self];rfl
  have u : 2+m < width p := (List.getElem?_eq_some_iff.mp v).1
  have f := v.symm.trans (All.column a (by omega) u).2.2.2.2
  cases f

theorem inRows (a : Good K p) (b : Program.Key) (e : p.2 = Program.ordinary b) : Floor.Full p := by
  have z : 3 ≤ (enc (Program.ordinary b)).columns.length := e ▸ a.wide
  have d : cols p = (code (Program.B b)).columns := by rw [cols,e,← Program.ordinary_val];rfl
  cases b with
  | seed k =>
    rw [← Program.ordinary_val] at z
    change 3 ≤ (code _).columns.length at z
    rw [Program.B,Ord.node_eq] at z;exact (by decide : ¬ 3 ≤ 2) z |>.elim
  | first k m =>
    obtain ⟨t,h,_⟩ := Program.tail_cols k m 0
    rw [Program.B,h] at d;exact (notLow a _ _ _ d).elim
  | inner k m n =>
    obtain ⟨t,h,_⟩ := Program.tail_cols k m (n+1)
    rw [Program.B,h] at d;exact (notLow a _ _ _ d).elim
  | row k m =>
    have h : Block k false (Power.row k m) := .row _
    have f : p = Power.row k m := Prod.ext ((a.rank.identify h.rank).mpr e) e
    exact f.symm ▸ (.inl ⟨k,h⟩ : Floor.Full _)
  | five k =>
    have h : Block k false (Power.cap k) := .cap
    have f : p = Power.cap k := Prod.ext ((a.rank.identify h.rank).mpr e) e
    exact f.symm ▸ (.inl ⟨k,h⟩ : Floor.Full _)

theorem fromDomain (a : Domain p) : Floor.Full p := by
  obtain ⟨k,h⟩ := of_domain a
  exact .inl ⟨k,Block.of_inside h⟩

theorem fromPeaks (a : Good K p) (f : peaks.toOrdinary p.1 = some p.2) : Floor.Full p := by
  by_cases w : width p ≤ 4
  · exact (tiny a w).full
  have v : 4 < (enc p.2).columns.length := Nat.lt_of_not_ge w
  rw [peaks_iff,rows_iff,combined_iff,R5Translator.graph] at f
  rcases f with (((⟨b,_,e⟩|⟨k,b,_,e⟩)|⟨k,b,_,e⟩)|(⟨k,b,_,e⟩|⟨k,b,_,e⟩))|⟨k,b,_,e⟩
  · exact inRows a b e
  · have u : (enc p.2).columns[2]? = some duo := by
      rw [← List.getElem?_take_of_lt (by decide : 2 < 3),(All.double a).base,Ord.Jcols];rfl
    rw [e,← Single.b_eq] at u
    change (code (Single.b k b)).columns[2]? = _ at u
    cases b with
    | none =>
      change (code (Single.B (k+1))).columns[2]? = _ at u
      rw [Single.B_code,Expr.columns,Single.N_code] at u;cases u
    | some n =>
      change (code (R5PointAnchor.child (Single.B (k+1)) n)).columns[2]? = _ at u
      rw [R5PointAnchor.step_cols (Single.B_code _) (Single.N_code _) n,Single.N_code] at u
      cases n <;> cases u
  · exact fromDomain (Outside.six a.rank k b e)
  · exact fromDomain (Outside.seven a.rank k b e)
  · cases b with
    | none =>
      rw [e,R4Validity.columns,List.length_map] at v
      simp [Ladder.ordinary,Ladder.top,BTBMS.Tree.cols,Program.header,R5TriProbe.L] at v
    | some n => exact fromDomain (Outside.transfer a.rank (.inl ⟨k,.start n⟩) e)
  rw [e,R4Validity.columns,List.length_map] at v
  cases b <;> simp [Nine.ordinary,BTBMS.Tree.cols,Program.header,R5TriProbe.L] at v

end R5Translator.Common
