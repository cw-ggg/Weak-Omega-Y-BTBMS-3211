import R5ZHZYScrProgram

/-! 以标准列的一段解释模型内的左右端点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZHZYScr
open OneY.PairPTO.ACA Second R5WInternal R5WHistory R5ZHZYCover R5WCode
open BTBMS R4Validity Encodable Denumerable
open R5ZHZYPhys (Fits letters rel_S S)
open R5WPrices (val)
open scoped R5WCode
noncomputable section
variable {t c a n m b : ℕ} {x : Cell} {xs : Col}

theorem cap_code (t : ℕ) : cap StdM t 1 = encode (enc (S t)) := cap_std t 1

theorem low_cons (lt : a < n) : Low StdM t c a n ↔
    (val StdM c a ≠ cap StdM t 1 ∧ standard (indexOf decoder.compare.program)
      (val StdM c a) (cap StdM t 1)) ∧ Low StdM t c (a+1) n := by
  refine ⟨fun h => ⟨h _ lt le_rfl,fun i u v => h i u (by omega)⟩,?_⟩
  rintro ⟨v,h⟩ i u w
  rcases w.eq_or_lt with rfl|l
  · exact v
  exact h _ u l

theorem low_key (e : val StdM c a = encode (enc x.2)) :
    (val StdM c a ≠ cap StdM t 1 ∧ standard (indexOf decoder.compare.program)
      (val StdM c a) (cap StdM t 1)) ↔ relKey t x.2 < R5ZHZYPhys.cap := by
  rw [e,cap_code,decoder.compare.std,precedes,ofNat_encode,ofNat_encode,
    R4Validity.lt_iff,← rel_S t,relKey_lt_iff]
  exact and_iff_right_of_imp fun l h => l.ne (enc_injective (encode_injective h))

theorem top_key (e : val StdM c a = encode (enc x.2)) :
    val StdM c a = cap StdM t 1 ↔ relKey t x.2 = R5ZHZYPhys.cap := by
  rw [e,cap_code,encode_injective.eq_iff,enc_injective.eq_iff,← rel_S t,(relKey_injective t).eq_iff]

theorem bare_key (e : val StdM c a = encode (enc x.2)) :
    val StdM c a = StdM.zero ↔ relKey t x.2 = .empty := by
  rw [e,relKey_eq_empty,show StdM.zero = encode (enc Tree.empty) by rw [enc_empty];rfl,
    encode_injective.eq_iff,enc_injective.eq_iff]

theorem runs_cons (lt : a < n) (e : val StdM c a = encode (enc x.2)) :
    Runs StdM t c n b (m+1) a ↔
    (relKey t x.2 < R5ZHZYPhys.cap ∧ Runs StdM t c n b (m+1) (a+1)) ∨
    (relKey t x.2 = R5ZHZYPhys.cap ∧ Runs StdM t c n b m (a+1)) := by
  rw [Runs,low_cons lt,low_key e]
  constructor
  · rintro (⟨l,w⟩|⟨i,u,h,v,p,r⟩)
    · exact .inl ⟨l,by rw [Runs];exact .inl w⟩
    rcases h.eq_or_lt with rfl|z
    · exact .inr ⟨(top_key e).mp p,r⟩
    rw [low_cons z,low_key e] at v
    exact .inl ⟨v.1,by rw [Runs];exact .inr ⟨i,u,z,v.2,p,r⟩⟩
  rintro (⟨l,r⟩|⟨p,r⟩)
  · rw [Runs] at r
    rcases r with w|⟨i,u,h,v,p,r⟩
    · exact .inl ⟨l,w⟩
    exact .inr ⟨i,u,by omega,(low_cons h).mpr ⟨(low_key e).mpr l,v⟩,p,r⟩
  exact .inr ⟨a,lt,le_rfl,fun _ h z => (h.not_ge z).elim,(top_key e).mpr p,r⟩

theorem empty_runs (t c a b m : ℕ) : Runs StdM t c a b m a := by
  have q : Low StdM t c a a := fun _ h z => (h.not_ge z).elim
  cases m with
  | zero => rw [Runs];exact ⟨q,by cases b <;> simp [Bare]⟩
  | succ m => rw [Runs];exact .inl q

theorem segment (lenEq : n = a + xs.length)
    (read : ∀ i (h : i < xs.length), val StdM c (a+i) = encode (enc xs[i].2)) :
    Runs StdM t c n b m a ↔ Fits m b (letters t xs) := by
  induction xs generalizing a b m with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at lenEq
    subst n
    exact iff_of_true (empty_runs ..) (by simp [letters,Fits])
  | cons x xs ih =>
    rw [List.length_cons] at lenEq
    have l : a < n := by omega
    have e : val StdM c a = encode (enc x.2) := read 0 (Nat.succ_pos _)
    have tail (m b : ℕ) : Runs StdM t c n b m (a+1) ↔ Fits m b (letters t xs) := by
      apply ih (by omega)
      intro i h
      rw [Nat.add_assoc,Nat.add_comm 1 i]
      exact read (i+1) (Nat.succ_lt_succ h)
    change _ ↔ Fits m b (relKey t x.2 :: letters t xs)
    cases m with
    | zero =>
      rw [Fits.bare,Runs,low_cons l,low_key e]
      cases b with
      | zero => simp only [Bare,l.ne,false_and,and_false,lt_self_iff_false]
      | succ b =>
        rw [Bare,or_iff_right l.ne,and_iff_right l,bare_key (t := t) e,
          and_iff_right (Nat.succ_pos b),Nat.succ_sub_one,← tail,Runs]
        change _ ∧ (_ ∧ Bare StdM c n b (a+1)) ↔ _
        have u := R5ZHZYPhys.bare_lt
        grind
    | succ m =>
      rw [runs_cons l e,tail,tail]
      rcases lt_trichotomy (relKey t x.2) R5ZHZYPhys.cap with z|z|z
      · simp only [Fits.low z,z,z.ne,true_and,false_and,or_false]
      · rw [z,Fits.full];simp
      simp only [not_lt.mpr z.le,z.ne',false_and,or_self,false_iff]
      exact fun h => z.not_ge h.head

theorem initial_code (t : ℕ) (F : Forest) : Initial StdM t (encode (enc F)) ↔
    (F ≠ .empty → ∃ rest, F.cols.head? = some ((t, .empty) :: rest)) := by
  have z : encode (enc F) = StdM.zero ↔ F = .empty := by
    rw [show StdM.zero = encode (enc Tree.empty) by rw [enc_empty];rfl,
      encode_injective.eq_iff,enc_injective.eq_iff]
  rw [Initial,z]
  by_cases ne : F = .empty
  · simp [ne]
  rw [or_iff_right ne,imp_iff_right ne,len_expr]
  cases F with | node cs =>
   cases cs with
   | nil => exact (ne rfl).elim
   | cons c cs =>
     have l : 0 < (enc (.node (c::cs))).columns.length := by simp [columns,Tree.cols]
     rw [show StdM.zero = 0 from rfl,and_iff_right l,get_expr _ _ l]
     simp only [columns,Tree.cols,List.map_cons,List.getElem_cons_zero,len_col,entries,List.length_map,
       List.head?_cons,Option.some.injEq]
     cases c with
     | nil => simp
     | cons x xs =>
       have v : 0 < (col (x::xs)).entries.length := by simp [entries]
       rw [List.length_cons,and_iff_right (Nat.succ_pos _),get_col _ _ v]
       simp only [entries,List.map_cons,List.getElem_cons_zero,List.cons.injEq]
       have eq : StdM.pair (StdM.S t) 0 = encode (cell (t,.empty)) := by
         rw [cell,enc_empty];rfl
       rw [eq,encode_injective.eq_iff]
       simp [cell,Prod.ext_iff,enc_injective.eq_iff]

theorem height_code (xs : Col) (i : ℕ) (h : i < xs.length) :
    val StdM (encode (col xs)) i = encode (enc xs[i].2) := by
  rw [val,first_height _ _ (by rw [entries,List.length_map];exact h)]
  simp only [entries,List.getElem_map,cell]

theorem row_code : RowOK StdM m b t (encode (col xs)) ↔
    (∀ x ∈ xs, x.2 ≠ .empty → ∃ rest, x.2.cols.head? = some ((t, .empty) :: rest)) ∧
    Fits m b (letters t xs) := by
  rw [RowOK,len_col,entries,List.length_map]
  apply and_congr
  · rw [List.forall_mem_iff_getElem]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro l
    rw [height_code _ _ l,initial_code]
  constructor
  · intro h
    exact (segment (by simp : xs.length = 0 + xs.length) (fun i l => by
      rw [Nat.zero_add,height_code _ i l])).mp (h xs.length le_rfl)
  intro h n l
  have w : Fits m b (letters t (xs.take n) ++ letters t (xs.drop n)) := by
    simpa only [letters,← List.map_append,List.take_append_drop] using h
  refine (segment (a := 0) (xs := xs.take n) (by simp [Nat.min_eq_left l]) ?_).mpr w.init
  intro i hi
  rw [List.length_take] at hi
  rw [Nat.zero_add,height_code _ _ (lt_of_lt_of_le hi (min_le_right _ _)),List.getElem_take]
end
end R5ZHZYScr
