import R5ZFeeSuffix
/-! 原根的真实游标只需检查与共同早账交界的两次相邻累计。 -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] {P X Y : List (Token α)} {W : List α} {a : α} {m q i : ℕ}

def later (q : ℕ) (P : List (Token α)) := P.filter (fun s => decide (q ≤ (ofLex s).1))

theorem later_credit (d : Desc P) (l : ∀ s ∈ X, (ofLex s).1 < q) :
    later q (credit P X) = later q P := by
  induction P with
  | nil =>
    rw [nil_credit,later]
    exact List.filter_eq_nil_iff.mpr (fun s b => by simp [(l s b).not_ge])
  | cons v P ih =>
    cases X with
    | nil => rw [credit_nil]
    | cons a X =>
      rw [credit]
      split
      next y =>
        have x := l _ List.mem_cons_self
        have f : (ofLex v).1 < q := ((Prod.Lex.lt_iff.mp y).elim le_of_lt (fun g => g.1.le)).trans_lt x
        have e : ∀ s ∈ v::P, (ofLex s).1 < q := by
          intro s t
          have k : s ≤ v := (List.mem_cons.mp t).elim Eq.le (fun z => d.le z)
          exact ((Prod.Lex.le_iff.mp k).elim le_of_lt (fun g => g.1.le)).trans_lt f
        rw [later,later,List.filter_eq_nil_iff.mpr (fun s b => by simp [(l s b).not_ge]),
          List.filter_eq_nil_iff.mpr (fun s b => by simp [(e s b).not_ge])]
      unfold later at *
      rw [List.filter_cons,List.filter_cons,ih d.tail]

def preceding (P X : List (Token α)) := P.take (P.length-X.length)

def Fence (P X : List (Token α)) (W : List α) :=
  amount (preceding P X) ≤ W ∧ ∀ a T, X = a::T → W < credit (amount (preceding P X)) [cost a]

omit [LinearOrder α] in
theorem preceding_eq (k : X <:+ P) : preceding P X ++ X = P := by
  obtain ⟨Y,rfl⟩ := k
  simp [preceding]

theorem Fence.scan_eq (b : Fence P X W) (s : X <:+ P) : scan W [] P = X := by
  rw [← preceding_eq s,scan_prefix (P:=preceding P X) (R:=[]) b.1]
  cases X with
  | nil => rfl
  | cons a X =>
    change scan W (amount (preceding P (a::X))) (a::X) = _
    rw [scan,if_neg (b.2 _ _ rfl).not_ge]

theorem Fence.short (b : Fence P X W) (s : X <:+ P) (n : X ≠ []) : W < amount P := by
  obtain ⟨a,T,rfl⟩ := List.exists_cons_of_ne_nil n
  have e := congrArg amount (preceding_eq s)
  rw [amount_append] at e
  exact (b.2 _ _ rfl).trans_le ((walk_ge _ _).trans_eq e)

theorem desc_from_head (d : Desc P) (k : Starts m P) (t : m < q) : ∀ s ∈ P, (ofLex s).1 < q := by
  obtain ⟨a,T,rfl⟩ := k
  intro s e
  have l : s ≤ tag m a := (List.mem_cons.mp e).elim Eq.le (fun z => d.le z)
  exact ((Prod.Lex.le_iff.mp l).elim le_of_lt (fun p => p.1.le)).trans_lt t

variable [OrderBot α] {A : Table} {x j r : ℕ} {H h : Addr} {R : Receipts α} {M : Sheet α} {C : Cash α}

theorem owed_desc (k : Retained (book A M C) A) (p : LastPaid A x m H) (a : 0 < H.deg) :
    Desc ((book A M C).owed x m H) := by
  refine (k p a).due ?_
  rw [compute,step]
  dsimp only
  split
  · simp only [close]
    split
    · exact later_desc (fun ⦃_ _⦄ u b => u.trans_le b) k
    split
    · exact .nil
    split <;> exact reduce_desc _
  exact .nil

def face (R : Receipts α) (A : Table) (q x : ℕ) := amount (later q (total R A x))

def tailAt (R : Receipts α) (A : Table) (q x : ℕ) := earlier q (total R A x)

theorem physical_split (p : LastPaid A x m H) (t : 0 < H.deg) (l : m < q)
    (d : Desc (R.owed x m H)) (k : (R.atRow x H).valid (R.name x) H.deg) :
    face R A q x = amount (later q (ledger R.toSheet A x H)) ∧
    tailAt R A q x = credit (earlier q (ledger R.toSheet A x H)) (R.owed x m H) := by
  have y := desc_from_head d (Advance.due_ne _ (R.pos x) k _) l
  rw [face,tailAt,total_eq R p t,later_credit (reduce_desc _) y,earlier_credit (reduce_desc _) y]
  exact ⟨rfl,rfl⟩

/-- 活跃查询表以实际已读实串作底，只限制真正被问到的旧回复。 -/
def Routed (R : Receipts α) (A : Table) (q x : ℕ) :=
  tailAt R A q x = [] ∨ ∃ active b i,
    let G := query (total R A) active (face R A q x)
    Coupled A b G ∧ Starts i (tailAt R A q x) ∧ G.bound q i (tailAt R A q x)

theorem Routed.bound (k : Routed R A q x) :
    tailAt R A q x ≤ scan (face R A q x) [] (total R A q) := by
  rcases k with e|⟨_,_,_,c,t,h⟩
  · rw [e];exact nilLe _
  exact replies_upper c h t
end
end R5Z.Fee
