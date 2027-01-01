import R5ZFeeScan
/-! 普通末高以前的带父实账。去父取累计等于直接按地址读前额。 -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] {P : List (Token α)} {a : Token α}

theorem reduced_mem {α : Type} [LinearOrder α] {s : α} {V : List α} (w : s ∈ reduce V) : s ∈ V := by
  induction V with
  | nil => contradiction
  | cons a V ih =>
    rw [reduce] at w
    exact (credit_mem w).elim (fun t => List.mem_cons.mpr (.inl (List.mem_singleton.mp t)))
      (fun t => List.mem_cons_of_mem _ (ih t))

theorem forget_credit (h : ∀ s ∈ P, (ofLex s).1 ≤ (ofLex a).1) :
    reduce ((credit [a] P).map cost) = reduce ((a :: P).map cost) := by
  cases P with
  | nil => rfl
  | cons b P =>
    by_cases y : a < b
    · rw [credit,if_pos y,List.map_cons,List.map_cons]
      have e : cost a < cost b := ((Prod.Lex.lt_iff.mp y).resolve_left
        ((h _ List.mem_cons_self).not_gt)).2
      exact (absorbed (X:=[cost a]) (Y:=cost b :: P.map cost) (by
        intro c f;obtain rfl := List.mem_singleton.mp f;exact ⟨_,List.mem_cons_self,e⟩)).symm
    rw [credit,if_neg y];rfl

theorem forget_tags (h : Desc (P.map fun s => (ofLex s).1)) : amount (reduce P) = reduce (P.map cost) := by
  rw [amount,walk_credit (by simp [Desc]),nil_credit]
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [List.map_cons] at h
    have y : ∀ s ∈ reduce P, (ofLex s).1 ≤ (ofLex a).1 := fun s t =>
      h.le (List.mem_map_of_mem (reduced_mem t))
    rw [reduce,forget_credit y,List.map_cons,List.map_cons,reduce,reduce,ih h.tail]

variable [OrderBot α] {A : Table} {m x i q : ℕ} {H h : Addr} {R : Receipts α} {M : Sheet α}

def frontSlots (M : Sheet α) (A : Table) (x : ℕ) (H : Addr) : List (Slot α) :=
  (front A x H).map fun a => mark a.2 (chargedRow M A x a.1)

theorem front_amount (M : Sheet α) (A : Table) (x : ℕ) (H : Addr) :
    amount (reduce (frontSlots M A x H)) = reduce (before M A x H) := by
  rw [forget_tags]
  · simp only [frontSlots,before,List.map_map];rfl
  change ((frontSlots M A x H).map (fun s => (ofLex s).1)).Pairwise (· ≥ ·)
  rw [frontSlots,List.pairwise_map,List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun a b t => payer_antitone (A.fits x)
    (at_front.mp a).1 (at_front.mp b).1 (le_of_lt t)) ((rows_asc A x).filter _)

theorem front_parent (M : Sheet α) (p : LastPaid A x m H) :
    ∀ s ∈ reduce (frontSlots M A x H), m ≤ (ofLex s).1 := by
  intro s y
  obtain ⟨a,u,rfl⟩ := List.mem_map.mp (reduced_mem y)
  exact payer_antitone (A.fits x) (at_front.mp u).1 p.paid (at_front.mp u).2.le

theorem ledger_front (M : Sheet α) (p : LastPaid A x m H) (t : 0 < H.deg) :
    column A x (posted M A x) = reduce (frontSlots M A x H) := by
  rw [column,native]
  unfold frontSlots front
  congr 1
  suffices ∀ L : List Row, (∀ a ∈ L, a ∈ rows A x) →
      L.flatMap (tagged (posted M A x)) = (L.filter fun a => decide (a.1 < H)).map
        (fun a => mark a.2 (chargedRow M A x a.1)) from this _ (fun _ h => h)
  intro L
  induction L with
  | nil => intro;rfl
  | cons a L ih =>
    intro y
    have u := mem_rows.mp (y _ List.mem_cons_self)
    rw [List.flatMap_cons,List.filter_cons,ih (fun a z => y _ (List.mem_cons_of_mem _ z))]
    rcases (p.high u.1).eq_or_lt with e|e
    · have k : LastPaid A x a.2 a.1 := ⟨u,fun ⦃_ _⦄ f => (p.high f).trans_eq e.symm⟩
      have h : a.1.deg ≠ 0 := e.symm ▸ t.ne'
      simp only [tagged,posted,if_pos k,if_neg h,List.map_nil,List.nil_append,
        decide_eq_true_eq,if_neg e.not_lt]
    have k : ¬ LastPaid A x a.2 a.1 := fun b => e.not_ge (b.high p.paid.1)
    simp only [tagged,posted,if_neg k,decide_eq_true_eq,if_pos e,List.map_cons,List.map_nil,
      List.singleton_append];rfl

theorem total_eq (R : Receipts α) (p : LastPaid A x m H) (t : 0 < H.deg) :
    total R A x = credit (reduce (frontSlots R.toSheet A x H)) (R.owed x m H) := by
  rw [total,paid_eq R p,ledger_front _ p t,ending,if_neg t.ne']
end
end R5Z.Fee
