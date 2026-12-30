import R5SeriesFigureAnySecond

/-! 已知输入属于相应域时，两个方向均只需读取原始数字和父号。 -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace R5Series.Figure.All
open BTBMS (Forest)
open R5Translator (EqualRank doubles)
open R5PointAnchor (code)
open Grid (dbl)
variable {K i N n : ℕ} {p q : Data} {s : List ℕ} {x : Forest}

def emit (s : List ℕ) (i : ℕ) : BTBMS.Column := [(father s i,.empty),(second s i,.empty)]

def encode (s : List ℕ) : Forest := .node
  ((Program.chain (tierY s) 0).cols ++ (List.range (s.length-5)).map (fun n => emit s (3+n)))

theorem emit_eq (a : Good K p) (l : 2 ≤ i) (w : i < width p) :
    (cols p)[i]? = some (R4Validity.col (emit p.1 i)) := by
  rw [emit,father_eq a l w,second_eq a l w,(column a l w).2.2.2.2]
  simp only [R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,R4Validity.enc_empty];rfl

theorem base_eq (K : ℕ) : (Program.chain K 0).cols.map R4Validity.col =
    (code (Ord.Jk (K+1))).columns := by
  rw [← R4Validity.columns]
  change cols (Nest.Power.row K 0) = _
  rw [← Nest.Power.zero_row,raw_seed,Ord.Vstart];rfl

theorem encode_eq (a : Good K p) : encode p.1 = p.2 := by
  have v := a.wide
  have l := a.len
  have e : (code (Ord.Jk (K+1))).columns.length = 3 := by rw [Ord.Jcols];rfl
  have g : (cols p).take 3 = (code (Ord.Jk (K+1))).columns := (double a).base
  have w : (cols p).length = width p := rfl
  apply R4Validity.enc_injective;apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [encode,a.tier.1,R4Validity.columns,BTBMS.Tree.cols,List.map_append,base_eq]
  change _ = cols p
  apply List.ext_getElem?
  intro i
  rcases lt_or_ge i 3 with h|h
  · rw [List.getElem?_append_left (by omega),← g,List.getElem?_take_of_lt h]
  rw [List.getElem?_append_right (by omega),e,List.getElem?_map,List.getElem?_map]
  rcases lt_or_ge i (width p) with b|b
  · rw [List.getElem?_range (by omega),Option.map_some,Option.map_some,Nat.add_sub_of_le h,
      emit_eq a (by omega) b]
  rw [List.getElem?_eq_none (by rw [List.length_range];omega),List.getElem?_eq_none (by omega)];rfl

theorem numeric (a : Word K s) : Double K (encode s) ∧ decode (encode s) = s ∧
    doubles.toOrdinary s = some (encode s) ∧ doubles.toWeak (encode s) = some s ∧ EqualRank s (encode s) := by
  obtain ⟨x,t⟩ := a.generate
  rw [show encode s = x from encode_eq t]
  exact ⟨double t,decode_eq t,pair t⟩

theorem columns (a : Double K x) : Word K (decode x) ∧ encode (decode x) = x ∧
    doubles.toOrdinary (decode x) = some x ∧ doubles.toWeak x = some (decode x) ∧ EqualRank (decode x) x :=
  ⟨(double_result a).1,encode_eq (p:=(decode x,x)) a.generate,(double_result a).2⟩

def checks (s : List ℕ) := accept (encode s) && decide (decode (encode s) = s)

theorem checks_iff (s : List ℕ) : checks s = true ↔ ∃ K, Word K s := by
  rw [checks,Bool.and_eq_true,accept_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨K,h⟩,e⟩;exact ⟨K,e ▸ (columns h).1⟩
  rintro ⟨K,h⟩;exact ⟨⟨_,(numeric h).1⟩,(numeric h).2.1⟩

theorem forward (s : List ℕ) : doubles.toOrdinary s = if checks s then some (encode s) else none := by
  change toOrdinary s = _
  split
  · next h => obtain ⟨_,a⟩ := (checks_iff s).mp h;exact (numeric a).2.2.1
  next h =>
    by_contra t
    have v := (exact_Y s).mp (Option.ne_none_iff_exists'.mp t)
    exact h ((checks_iff s).mpr v)

theorem back (x : Forest) : doubles.toWeak x = if accept x then some (decode x) else none := rfl

end R5Series.Figure.All
