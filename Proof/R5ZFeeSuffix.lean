import R5ZFeePrefix
/-! 首次失败时，落点上严格早父的已归约前费恰是原根前费的一个后缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] {P X Y : List (Token α)} {a : Token α} {q m x d j : ℕ}

def earlier (q : ℕ) (X : List (Token α)) := X.filter (fun a => decide ((ofLex a).1 < q))

theorem earlier_credit (p : Desc P) (e : ∀ s ∈ X, (ofLex s).1 < q) :
    earlier q (credit P X) = credit (earlier q P) X := by
  induction P with
  | nil =>
    rw [nil_credit];exact List.filter_eq_self.mpr (fun a b => decide_eq_true (e _ b))
  | cons b P ih =>
    cases X with
    | nil => rw [credit_nil,credit_nil]
    | cons a X =>
      unfold earlier at *
      rw [credit,List.filter_cons]
      by_cases v : (ofLex b).1 < q
      · rw [if_pos (decide_eq_true v),credit]
        split
        · exact List.filter_eq_self.mpr (fun a b => decide_eq_true (e _ b))
        rw [List.filter_cons,if_pos (decide_eq_true v),ih p.tail]
      have u : a < b := Prod.Lex.lt_iff.mpr (.inl ((e _ List.mem_cons_self).trans_le (le_of_not_gt v)))
      simp only [if_neg u.not_gt,List.filter_cons,decide_eq_true_eq,if_neg v,ih p.tail]

theorem earlier_reduce (p : Desc (P.map fun a => (ofLex a).1)) (q : ℕ) :
    earlier q (reduce P) = reduce (earlier q P) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [List.map_cons] at p
    rw [reduce]
    by_cases e : (ofLex a).1 < q
    · have u : ∀ s ∈ reduce P, (ofLex s).1 < q := fun s k =>
        (p.le (List.mem_map_of_mem (reduced_mem k))).trans_lt e
      rw [earlier_credit (by simp [OY.Desc]) u]
      have y : earlier q P = P := List.filter_eq_self.mpr (fun _ k =>
        decide_eq_true ((p.le (List.mem_map_of_mem k)).trans_lt e))
      have f : earlier q (a::P) = a::earlier q P := by simp [earlier,e]
      rw [f,y,show earlier q [a] = [a] by simp [earlier,e]];rfl
    have f : earlier q (a::P) = earlier q P := by simp [earlier,e]
    rw [f,← ih p.tail]
    cases reduce P with
    | nil => simp [credit,earlier,e]
    | cons b P => rw [credit];split;rfl;simp [earlier,e]

variable [OrderBot α] {A : Table} {H h b : Addr}

theorem front_order (M : Sheet α) (A : Table) (x : ℕ) (H : Addr) :
    Desc ((frontSlots M A x H).map (fun a => (ofLex a).1)) := by
  rw [OY.Desc,frontSlots,List.pairwise_map,List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun a b t => payer_antitone (A.fits x)
    (at_front.mp a).1 (at_front.mp b).1 (le_of_lt t)) ((rows_asc A x).filter _)

def uncovered (A : Table) (q z : ℕ) (h : Addr) : Prop :=
  ∀ ⦃i g⦄, q ≤ i → A g i z → g < h

theorem paid_back (a : A.Return q x) (t : m < q) :
    Pays (col A x) h m ↔ Pays (col A q) h m ∧ uncovered A q x h := by
  constructor
  · intro y
    exact ⟨⟨(a t).mpr y.1,fun ⦃_⦄ v => y.2 ((a (Table.lt v)).mp v)⟩,
      fun ⦃_ _⦄ u b => ((pays_iff (A.fits x)).mp y).2 (t.trans_le u) b⟩
  rintro ⟨k,y⟩
  refine ⟨(a t).mp k.1,?_⟩
  intro i u
  rcases lt_or_ge i q with l|l
  · exact k.2 ((a l).mpr u)
  exact (lt_irrefl _ (y l u)).elim

open Classical in
theorem rows_back (a : A.Return q x) (H : Addr) :
    (front A x H).filter (fun r => decide (r.2 < q)) =
      (front A q H).filter (fun r => decide (uncovered A q x r.1)) := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h g => (lt_asymm h g).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  apply List.Pairwise.eq_of_mem_iff (((rows_asc _ _).filter _).filter _)
    (((rows_asc _ _).filter _).filter _)
  intro r
  simp only [List.mem_filter,mem_rows,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨y,t⟩,z⟩
    obtain ⟨u,k⟩ := (paid_back a z).mp y;exact ⟨⟨u,t⟩,k⟩
  rintro ⟨⟨y,t⟩,k⟩
  have z := Table.lt y.1
  exact ⟨⟨(paid_back a z).mpr ⟨y,k⟩,t⟩,z⟩

open Classical in
theorem rows_suffix (A : Table) (q x : ℕ) (L : List Row) (s : L.Pairwise Asc) :
    L.filter (fun r => decide (uncovered A q x r.1)) <:+ L := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons a L ih =>
    rw [List.filter_cons]
    split
    next u =>
      have all : L.filter (fun r => decide (uncovered A q x r.1)) = L := by
        apply List.filter_eq_self.mpr
        intro r y
        exact decide_eq_true (fun ⦃_ _⦄ z v => ((of_decide_eq_true u) z v).trans
          ((List.pairwise_cons.mp s).1 _ y))
      rw [all]
    exact (ih (List.pairwise_cons.mp s).2).trans (List.suffix_cons _ _)

omit [OrderBot α] in
theorem reduce_suffix (s : X <:+ Y) : reduce X <:+ reduce Y := by
  obtain ⟨U,rfl⟩ := s
  rw [reduce_split]
  cases reduce X with
  | nil => exact List.nil_suffix
  | cons a X =>
    obtain ⟨V,_,t⟩ := kept (reduce U) a
    rw [t];exact List.suffix_append _ _

def ledger (M : Sheet α) (A : Table) (x : ℕ) (H : Addr) := reduce (frontSlots M A x H)

theorem ledger_suffix (M : Sheet α) (a : A.Return q x) (b : Inside A q x) (H : Addr) :
    earlier q (ledger M A x H) <:+ ledger M A q H := by
  classical
  rw [ledger,earlier_reduce (front_order _ _ _ _),ledger]
  apply reduce_suffix
  rw [earlier,frontSlots,List.filter_map]
  change ((front A x H).filter fun a => decide (a.2 < q)).map _ <:+ _
  have k : ((front A x H).filter fun a => decide (a.2 < q)) <:+ front A q H := by
    rw [rows_back a];exact rows_suffix _ _ _ _ ((rows_asc _ _).filter _)
  let L := (front A x H).filter (fun a => decide (a.2 < q))
  have e : L.map (fun a => mark a.2 (chargedRow M A x a.1)) =
      L.map (fun a => mark a.2 (chargedRow M A q a.1)) := by
    apply List.map_congr_left
    intro j t
    obtain ⟨v,l⟩ := List.mem_filter.mp t
    have y := (at_front.mp v).1.1
    have u := (Table.le y).trans_lt (of_decide_eq_true l)
    unfold chargedRow Sheet.nominal
    rw [M.old_eq u b]
  rw [e];exact k.map _
end
end R5Z.Fee
