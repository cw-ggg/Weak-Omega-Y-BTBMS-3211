import R5SeriesFigureInfinite
import R5TranslatorDirect

/-! 一般嵌套与原有各族的交集。普通森林的最初几列就能排除低位的各族。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Translator.Outside
open R5Series R5Series.Figure R5Series.Figure.Nest
open R5PointAnchor (code child bare duo blocks)
open TBMS.Native R4Validity
open Grid (dbl)
variable {K j : ℕ} {p q : Data}

def Prefix (cs : List TBMS.Native.Column) :=
  4 < cs.length ∧ cs[2]? = some duo ∧
    (cs[3]? = some (bare 3) ∨ ∃ v, cs[3]? = some (dbl 2 v))

theorem early (b : Last j p) {i : ℕ} (l : i < j) :
    (cols (plug j p q))[i]? = (cols p)[i]? := by
  have w := (LastSize b).2
  have t : (p.2.cols.take j).length = j := by rw [List.length_take,w];omega
  rw [cols,cols,plug,mountB,R4Validity.columns,R4Validity.columns,BTBMS.Tree.cols,
    List.getElem?_map,List.getElem?_map,List.getElem?_append_left (by omega),List.getElem?_take_of_lt l]

theorem shape (b : Last j p) (a : Matched K q) : Prefix (cols (plug j p q)) := by
  have u := b.wide
  obtain ⟨k,h⟩ := b.path
  refine ⟨?_,?_,?_⟩
  · rw [cols,R4Validity.columns,List.length_map,measure b a]
    have := (Nest.columns a).1;omega
  · rw [early b (by omega)]
    obtain ⟨y,x,rfl,g⟩ := h.good
    change (code x).columns[2]? = _
    rw [← List.getElem?_take_of_lt (by decide : 2 < 3),g.beginB,Ord.Jcols];rfl
  rcases u.eq_or_lt with rfl|l
  · exact .inl (first b q).single
  rw [early b l]
  exact .inr ⟨_,h.adjacent le_rfl (by rw [b.len];omega)⟩

theorem low (a : TBMS.Native.Column) (cs : List TBMS.Native.Column) (m : ℕ) :
    ¬ Prefix ([.nil,a] ++ (List.replicate m duo ++ bare 1 :: cs)) := by
  rintro ⟨_,u,v⟩
  cases m with
  | zero => cases u
  | succ m =>
    cases m with
    | zero => rcases v with e|⟨_,e⟩ <;> cases e
    | succ m => rcases v with e|⟨_,e⟩ <;> cases e

theorem program (a : Program.Key) : ¬ Prefix (enc (Program.ordinary a)).columns := by
  rw [← Program.ordinary_val]
  change ¬ Prefix (code (Program.B a)).columns
  cases a with
  | seed K => rw [Program.B,Ord.node_eq];exact fun h => (by decide : ¬4 < 2) h.1
  | five K => rw [Program.B,Ord.codeM,Expr.columns,Ord.Jcols]; exact fun h => (by decide : ¬4 < 4) h.1
  | first K m =>
    obtain ⟨t,h,_⟩ := Program.tail_cols K m 0
    rw [Program.B,h];exact low _ _ _
  | inner K m n =>
    obtain ⟨t,h,_⟩ := Program.tail_cols K m (n+1)
    rw [Program.B,h];exact low _ _ _
  | row K m =>
    rw [Program.B,orow,Ord.M_children,Ord.codeJ,Ord.node_eq]
    rintro ⟨w,_,v⟩
    cases m with
    | zero => exact (by decide : ¬4 < 3) w
    | succ m => rcases v with e|⟨_,e⟩ <;> cases e

theorem single (K : ℕ) (a : Option ℕ) : ¬ Prefix (enc (Single.ordinary K a)).columns := by
  rw [← Single.b_eq]
  change ¬ Prefix (code (Single.b K a)).columns
  rintro ⟨_,u,_⟩
  cases a with
  | none =>
    change (code (Single.B (K+1))).columns[2]? = _ at u
    rw [Single.B_code,Expr.columns,Single.N_code] at u;cases u
  | some n =>
    change (code (child (Single.B (K+1)) n)).columns[2]? = _ at u
    rw [R5PointAnchor.step_cols (Single.B_code _) (Single.N_code _) n,Single.N_code] at u
    cases n <;> cases u

theorem nine (K : ℕ) (a : Nine.Key) : ¬ Prefix (enc (Nine.ordinary K a)).columns := by
  intro h
  have e := h.1
  rw [R4Validity.columns,List.length_map] at e
  cases a <;> simp [Nine.ordinary,BTBMS.Tree.cols,Program.header,R5TriProbe.L] at e

theorem transfer (h : EqualRank p.1 p.2) (t : Domain q) (e : p.2 = q.2) : Domain p := by
  have s := (h.identify t.pair.2.2).mpr e
  exact (Prod.ext s e).symm ▸ t

theorem seven (h : EqualRank p.1 p.2) (K : ℕ) (a : Option ℕ)
    (e : p.2 = Ladder.ordinary 7 K a) : Domain p := by
  rw [← Ladder.b_eq] at e
  cases a with
  | none =>
    apply transfer h (.inl ⟨K,.start 1⟩)
    rw [raw_seed];simp only [raw,first_child];exact e
  | some n =>
    apply transfer h (.inl ⟨K,grandchildren K 0 n⟩)
    rw [raw_seed,raw_next];simp only [raw,Nat.zero_add,first_child];exact e

theorem six (h : EqualRank p.1 p.2) (K : ℕ) (a : Option ℕ)
    (e : p.2 = Six.ordinary K a) : Domain p := by
  rw [← Six.b_eq] at e
  have h0 := grandchildren K 0 1
  cases a with
  | none =>
    apply transfer h (.inl ⟨K,h0⟩)
    rw [raw_seed,raw_next];simp only [raw,Nat.zero_add,first_child];exact e
  | some n =>
    have w : width (next (seed K 1) 1) = 3+1 := (base_last K 0).1.len
    apply transfer h (h0.sub w le_rfl n)
    rw [raw_seed,raw_next,raw_next];simp only [raw,Nat.zero_add,first_child];exact e

theorem covered (h : EqualRank p.1 p.2) (f : Prefix (cols p))
    (g : peaks.toOrdinary p.1 = some p.2) : Domain p := by
  rw [peaks_iff,rows_iff,combined_iff,R5Translator.graph] at g
  unfold cols at f
  rcases g with (((⟨a,_,e⟩|⟨K,a,_,e⟩)|⟨K,a,_,e⟩)|(⟨K,a,_,e⟩|⟨K,a,_,e⟩))|⟨K,a,_,e⟩
  · rw [e] at f;exact (program a f).elim
  · rw [e] at f;exact (single K a f).elim
  · exact six h K a e
  · exact seven h K a e
  · cases a with
    | none =>
      rw [e] at f
      have w := f.1
      rw [R4Validity.columns,List.length_map] at w
      simp [Ladder.ordinary,Ladder.top,BTBMS.Tree.cols,Program.header,R5TriProbe.L] at w
    | some n => exact transfer h (.inl ⟨K,.start n⟩) e
  rw [e] at f;exact (nine K a f).elim

/-- 在嵌套域内，合并的旧程序恰好只识别原双头域。 -/
theorem intersection (s : Inside K p) : direct.toOrdinary p.1 = some p.2 ↔ Domain p := by
  rw [direct_iff]
  refine ⟨fun a => a.elim id ?_,Or.inl⟩
  intro g
  cases s with
  | start e => exact .inl ⟨_,e⟩
  | attach b l t w => exact covered (Inside.rank (.attach b l t w)) (shape b t.matched) g

end R5Translator.Outside
