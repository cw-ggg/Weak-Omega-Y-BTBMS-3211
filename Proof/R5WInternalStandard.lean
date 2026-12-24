import R5WInternalLocal

/-! Completeness of the bounded checks on standard words. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WInternal
open R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA Second R5KProgram
open scoped R5WCode
noncomputable section
variable {m : Nat} (D : Decoder m) (T : BitTest (good m))

theorem add_std (x y : Nat) : add StdM x y = x + y := PA.standard_add x y

theorem cap_std (r n : Nat) : cap StdM r n = encode (capWord n r) := by
  induction n with
  | zero => rw [capWord,R5WColors.stack,List.replicate_zero,R4Validity.enc_node]; rfl
  | succ n ih =>
    rw [cap_succ,ih,capWord,capWord,R5WColors.stack,R5WColors.stack,List.replicate_succ',R4Validity.enc_snoc]
    simp only [R4Validity.col,R5WColors.pair,List.map_cons,R4Validity.cell,R4Validity.enc_empty]
    rfl

theorem len_expr (x : Expr) : len StdM (encode x) = x.columns.length := by
  rw [len_std,cells_expr,List.length_map]

theorem len_col (c : Column) : len StdM (encode c) = c.entries.length := by
  rw [len_std,cells_col,List.length_map]

theorem get_expr (x : Expr) (i : Nat) (hi : i < x.columns.length) :
    get StdM (encode x) i = encode x.columns[i] := by
  rw [get_std,cells_expr,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi]; rfl

theorem get_col (c : Column) (i : Nat) (hi : i < c.entries.length) :
    get StdM (encode c) i = encode c.entries[i] := by
  rw [get_std,cells_col,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi]; rfl

theorem offset (x : Expr) {i : Nat} {c : Column} (hi : x.columns[i]? = some c) :
    i + encode c < encode x := by
  match x with
  | .nil => simp [Expr.columns] at hi
  | .snoc p d =>
    rw [Expr.columns] at hi
    have l : p.columns.length ≤ encode p := by
      simpa only [cells_expr,List.length_map] using (cells_bounds (encode p)).1
    have sum := Nat.add_le_pair (encode p) (encode d)
    change _ < Nat.pair (encode p) (encode d) + 1
    by_cases h : i < p.columns.length
    · rw [List.getElem?_append_left h] at hi
      have prev := offset p hi
      omega
    rw [List.getElem?_append_right (not_lt.mp h)] at hi
    obtain ⟨j,e⟩ := List.getElem?_eq_some_iff.mp hi
    rw [List.length_singleton] at j
    have z : i - p.columns.length = 0 := by omega
    have eq : d = c := by simpa [z] using e
    rw [← eq]; omega

theorem ordered_chain (l : List Entry) (h : ordered l = true) :
    l.IsChain (fun a b => weak a b = true) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [ordered,Bool.and_eq_true] at h
      exact List.isChain_cons_cons.mpr ⟨h.1,ih h.2⟩

theorem weak_lt (a b : Entry) (h : weak a b = true) : ¬EntryLT StdM D (encode a) (encode b) := by
  rw [entry_std,entryCmp,Nat.compare_eq_ite_lt]
  simp only [weak,decide_eq_true_eq] at h
  rcases h with l|⟨e,k⟩
  · simp [l,not_lt.mpr l.le]
  · simp [e,k]

theorem inner_std {r : Nat} {x : Expr}
    (h : (x.columns.all fun c => decide (r < headNum c)) = true) : Inner StdM r (encode x) := by
  rw [Inner,len_expr]
  intro j hj
  rw [get_expr x j hj,len_col]
  have ok := of_decide_eq_true (List.all_eq_true.mp h _ (List.getElem_mem hj))
  generalize x.columns[j] = c at ok ⊢
  cases hc : c.entries with
  | nil => simp [headNum,hc] at ok
  | cons a l =>
    have pos : 0 < c.entries.length := by simp [hc]
    change 0 < (a::l).length ∧ r < StdM.left (get StdM (encode c) 0)
    rw [get_col c 0 pos]
    change _ ∧ r < StdM.left (StdM.pair c.entries[0].1 (encode c.entries[0].2))
    rw [StdM.left_pair]
    refine ⟨Nat.succ_pos _,?_⟩
    simpa [headNum,hc] using ok

theorem at_std {u b : Nat} {x : Expr} : At StdM T u b (encode x) ↔
    b + encode x ≤ u ∧ ∀ p ∈ rows x, rowOK m (b + p.1,p.2) = true := by
  rw [At,add_std,T.std,good,ofNat_encode,List.all_eq_true]
  exact ⟨fun a => a.2.2,fun a => ⟨by omega,by omega,a⟩⟩

theorem row_std {u r : Nat} {c : Column} (bound : r + encode c < u)
    (row : rowOK m (r,c) = true)
    (next : ∀ e ∈ c.entries, ∀ p ∈ rows e.2, rowOK m (r+1+p.1,p.2) = true) :
    Row StdM D T u r (encode c) := by
  rw [rowOK,Bool.and_eq_true,List.all_eq_true] at row
  rw [Row,len_col]
  intro j hj
  rw [get_col c j hj]
  constructor
  · let e := c.entries[j]
    have he : e ∈ c.entries := List.getElem_mem hj
    have h := row.2 e he
    simp only [slotOK,Bool.and_eq_true,decide_eq_true_eq] at h
    change Slot StdM D T u r (StdM.pair e.1 (encode e.2))
    rw [Slot,StdM.left_pair,StdM.right_pair,cap_std,D.compare.std,precedes,ofNat_encode,ofNat_encode]
    refine ⟨h.1.1.1,h.1.1.2,inner_std h.1.2,core_std D _,h.2,?_⟩
    apply (at_std T).mpr
    have lt : encode e.2 < encode c := lt_entry _ _ he
    exact ⟨show r + 1 + encode e.2 ≤ u by omega,next e he⟩
  · intro j'
    change j+1 < c.entries.length at j'
    change ¬EntryLT StdM D _ (get StdM (encode c) (j+1))
    rw [get_col c _ j']
    exact weak_lt D _ _ (List.isChain_iff_getElem.mp (ordered_chain _ row.1) j j')

theorem laws_std (u : Nat) : Laws StdM D T u := by
  intro b _ x _ active
  obtain ⟨v,rfl⟩ : ∃ v : Expr, encode v = x := ⟨_,encode_ofNat x⟩
  obtain ⟨bound,check⟩ := (at_std T).mp active
  rw [len_expr]
  intro i hi
  rw [add_std,get_expr v i hi]
  have e := List.getElem?_eq_getElem hi
  have l := offset v e
  obtain ⟨line,sub⟩ := (ledger_node (fun r c => rowOK m (r,c) = true) b v).mp check _ _ e
  exact row_std D T (by omega) line sub

theorem audit_std (x : Nat) : Audit StdM D T x ↔ allowed m x := by
  obtain ⟨v,rfl⟩ : ∃ v : Expr, encode v = x := ⟨_,encode_ofNat x⟩
  rw [Audit,at_std,and_iff_right (core_std D _),and_iff_left (laws_std D T _),allowed,ofNat_encode]
  change (0 + encode v ≤ encode v ∧ ∀ p ∈ rows v, rowOK m (0+p.1,p.2) = true) ↔ _
  simp only [Nat.zero_add,Prod.mk.eta,le_refl,true_and,List.all_eq_true]
end
end R5WInternal
