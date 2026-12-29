import R5HighLedgerRaw
import R5HighCheck

/-! 标准账本中的首坐标是绝对列号。入高时保留的旧前缀仍逐列满足原条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighLedger
open OneY.PairPTO.ACA R5WInternal R5WCode Encodable Denumerable
open R5WPrices (val)
open R5HighCheck (keys)
open TBMS.Native
noncomputable section
variable {d k m b i : ℕ} (D : Decoder d)

theorem value_std (c : BTBMS.Column) (h : i < c.length) :
    val StdM (encode (R4Validity.col c)) i = encode (R4Validity.enc c[i].2) := by
  have a : i < (R4Validity.col c).entries.length := by simpa only [R4Validity.entries,List.length_map]
  rw [val,get_col _ i a]
  have e (u : Entry) : StdM.right (encode u) = encode u.2 := StdM.right_pair _ _
  simp only [e,R4Validity.entries,List.getElem_map,R4Validity.cell]

theorem line_std {c : BTBMS.Column} (a : R5HighCheck.Row k m b c) :
    Line StdM D k m b (encode (R4Validity.col c)) := by
  rw [Line,len_col,R4Validity.entries,List.length_map,cap_std,capWord]
  constructor
  · intro i h
    rw [value_std c h,D.compare.std,precedes,ofNat_encode,ofNat_encode,R4Validity.lt_iff]
    have v := a.1 _ (List.getElem_mem h)
    rw [← R5WColors.stack_key b] at v
    rcases v.lt_or_eq with lt|eq
    · exact .inl ((BTBMS.relKey_lt_iff ..).mp lt)
    exact .inr (congrArg (fun x => encode (R4Validity.enc x)) (BTBMS.relKey_injective b eq))
  apply short_of_reject
  intro p inc hit
  apply a.no_extra p inc
  intro j
  obtain ⟨hi,e⟩ := hit j
  rw [value_std c hi] at e
  have he := R4Validity.enc_injective (encode_injective e)
  rw [keys,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some]
  simp only [he,R5WColors.stack_key]

open R5WHistory (View views views_eq)

theorem view_mem (x : Expr) {i : ℕ} {u : View} (mem : u ∈ views x) {c : Column}
    (h : u.2[i]? = some c) : (i,c) ∈ rows x := by
  rw [views_eq,List.mem_cons] at mem
  rw [rows_eq]
  rcases mem with rfl|mem
  · exact List.mem_flatMap.mpr ⟨(c,i),List.mem_zipIdx_iff_getElem?.mpr h,List.mem_cons_self⟩
  obtain ⟨⟨y,j⟩,hy,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  have hj : x.columns[j]? = some y := List.mem_zipIdx_iff_getElem?.mp hy
  have le : j+1 ≤ x.columns.length := (List.getElem?_eq_some_iff.mp hj).1
  have len : (x.columns.take (j+1)).length = j+1 := by rw [List.length_take,min_eq_left le]
  change (x.columns.take (j+1) ++ v.2)[i]? = some c at h
  by_cases l : i < j+1
  · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt l] at h
    exact List.mem_flatMap.mpr ⟨(c,i),List.mem_zipIdx_iff_getElem?.mpr h,List.mem_cons_self⟩
  rw [List.getElem?_append_right (by omega),len] at h
  refine List.mem_flatMap.mpr ⟨(y,j),hy,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨e,he,List.mem_map.mpr ⟨_,view_mem e.2 hv h,?_⟩⟩)⟩
  simp only [Nat.add_sub_of_le (not_lt.mp l)]
termination_by ec x
decreasing_by exact (lt_entry _ _ he).trans (lt_column _ _ (List.mem_of_getElem? hj))

open R5WHistory (index index_cells stackCode stack_len stack_get ticket)

theorem ledger {E : BTBMS.Forest} (g : R5HighCheck.Good k m 0 E) :
    ∀ p ∈ rows (R4Validity.enc E), Line StdM D k m p.1 (encode p.2) := by
  have l := ledger_iff (fun b c => Line StdM D k m b (encode c)) 0 E
  simp only [Nat.zero_add] at l
  exact l.mpr fun a c h => line_std D (g a c h)

theorem audit_std {E : BTBMS.Forest} (src : BTBMS.Scan.InL E) (g : R5HighCheck.Good k m 0 E) :
    Audit StdM D k m (encode (R4Validity.enc E)) := by
  refine ⟨R5WHistory.inspect_std src,?_⟩
  intro j h
  rw [len_std,index_cells,List.length_map] at h
  simp only [get_std,index_cells,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h,
    Option.map_some,Option.getD_some,ticket,← show StdM.pair = Nat.pair from rfl,StdM.right_pair]
  let u := (views (R4Validity.enc E))[j]
  have mem : u ∈ views (R4Validity.enc E) := List.getElem_mem h
  simp only [← List.getD_eq_getElem?_getD,← get_std]
  rw [stack_len]
  intro i hi
  have atCol := List.getElem?_eq_getElem hi
  rw [stack_get atCol]
  exact ledger D g _ (view_mem _ mem atCol)
end
end R5HighLedger
