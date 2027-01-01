import R5ZFeeAtLast
/-! 原根自己的查询不需要任何额度上界。只在严格晚于根的中间位置查边。 -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace R5Z.Fee
open OY OY.Physical OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] {A : Table} {b g H : Addr} {D : List (Token α)}
    {x q v m i u : ℕ} {G : Replies α}

theorem bounded_reply (p : ∀ ⦃v i⦄, G.step v i → i < v) (t : G.bound q i D) (z : Starts i D) :
    D ≤ G.rest q := by
  obtain ⟨u,h,s,e⟩ := t
  rcases Relation.ReflTransGen.cases_head h with rfl|⟨v,k,w⟩
  · exact e
  have l : u ≤ v := by
    clear s e h
    induction w with
    | refl => exact le_rfl
    | tail _ e ih => exact (p e).le.trans ih
  exact (starts_lt ((p s).trans_le l) z k.2).le

variable {raw : ℕ → List (Token α)} {W : List α} {act : ℕ → Prop}
  {fee : ℕ → Addr → α}

def SkipInside (A : Table) (q x : ℕ) (b : Addr) (raw : ℕ → List (Token α)) (act : ℕ → Prop) (W : List α) :=
  ∀ ⦃v m i Z a c T⦄, Between A q x b v → act v → raw v = Z ++ tag m a :: tag i c :: T → i < m →
    amount (Z ++ [tag m a]) = W → (query raw act W).bound m i (tag i c :: T)

theorem skip_inside (k : Bypass raw act W) : SkipInside A q x b raw act W :=
  fun ⦃_ _ _ _ _ _ _⦄ _ e => k e

theorem on_window (w : Physical.Window A b raw (fun v => act v ∧ Between A q x b v) W fee)
    (k : SkipInside A q x b raw act W) : Interior A q x b (query raw act W) := by
  intro v i g s
  have s' : (query raw (fun v => act v ∧ Between A q x b v) W).step v i := ⟨⟨s.1,g⟩,s.2⟩
  obtain ⟨m,_,n,_,_,u⟩ := w.inspect s'
  refine ⟨m,n,?_⟩
  rcases u with e|⟨l,Z,a,z,d⟩
  · exact .inl e
  obtain ⟨c,D,f⟩ := s.2
  change scan W [] (raw v) = tag i c :: D at f
  rw [f] at z
  refine .inr ⟨l,?_⟩
  change (query raw act W).bound m i (scan W [] (raw v))
  rw [f]
  exact k g s.1 z l d

variable {β : Type} [LinearOrder β] [OrderBot β] {M : Sheet β} {C : Cash β}

local notation "booked" => book A M C

theorem total_before (d : Retained booked A) (s : M.Siblings A) (y : Admissible A M C) (v : ℕ) :
    ∀ a ∈ total booked A v, (ofLex a).1 < v := by
  have z := parents_spec A v
  have desc : Desc (total booked A v) := paid_desc z (fun ⦃_ _⦄ _ _ => trivial)
    (fun ⦃_ _⦄ p => owed_desc d p)
  rw [total] at desc ⊢
  have ok : (booked).ValidAt A v (fun _ => True) := fun ⦃_ _⦄ p _ a =>
    (step_read y (compute A M C _ _)).valid p a s
  cases f : parents A v with
  | nil => simp [Receipts.paid]
  | cons i X =>
    rw [f] at desc z
    have l := trace_limit z (fun ⦃_ _⦄ _ a => Table.lt a)
    exact desc_from_head desc (Receipts.starts (R:=booked) s ok (.inl rfl) z l
      (fun ⦃_ _⦄ _ _ => trivial)) (l _ List.mem_cons_self)

theorem query_left (d : Retained booked A) (s : M.Siblings A) (y : Admissible A M C)
    {a : ℕ → Prop} {W : List (Projection.Letter β)}
    (f : (query (total booked A) a W).step v i) : i < v := by
  obtain ⟨c,D,e⟩ := f.2
  have z : tag i c ∈ (query (total booked A) a W).rest v := by rw [e];exact List.mem_cons_self
  exact total_before d s y _ _ (scan_mem z)
end
end R5Z.Fee
