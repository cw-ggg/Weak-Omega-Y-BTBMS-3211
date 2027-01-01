import R5ZFeeSourcePrice
/-! (10.7) 逐槽累计游标与同父末款右加的交换。到了第一结余件时只删这一件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Fee
open OY OY.Physical OmegaY.Normalization.Scale Failure
noncomputable section
variable {α : Type} [LinearOrder α] {P X T D : List (Token α)} {R W : List α} {a : α}
    {u : Token α} {m i q : ℕ} {A : Table} {H : Addr} {G : Replies α}

theorem scan_mem (e : u ∈ scan W R P) : u ∈ P := by
  induction P generalizing R with
  | nil => contradiction
  | cons b P ih =>
    rw [scan] at e
    split at e
    · exact List.mem_cons_of_mem _ (ih e)
    exact e

theorem scan_short (d : Desc P) (l : ∀ s ∈ P, m ≤ (ofLex s).1) (v : Desc R)
    (k : W < credit (walk R (P.map cost)) [a]) (T : List (Token α)) :
    scan W R (credit P (tag m a :: T)) = credit (scan W R P) (tag m a :: T) := by
  induction P generalizing R with
  | nil =>
    change W < credit R [cost (tag m a)] at k
    rw [nil_credit,scan,scan,if_neg k.not_ge];rfl
  | cons b P ih =>
    by_cases t : b < tag m a
    · have z : ∀ s ∈ b::P, s < tag m a := fun s e =>
        ((List.mem_cons.mp e).elim Eq.le (fun y => d.le y)).trans_lt t
      have y : ∀ s ∈ b::P, cost s < a := fun s e =>
        (Prod.Lex.lt_iff.mp (z s e)).resolve_left (l _ e).not_gt |>.2
      rw [absorb v y] at k
      rw [credit,if_pos t,scan,show cost (tag m a) = a from rfl,if_neg k.not_ge]
      cases h : scan W R (b::P) with
      | nil => rfl
      | cons s X =>
        have r : s ∈ scan W R (b::P) := by rw [h];exact List.mem_cons_self
        rw [credit,if_pos (z _ (scan_mem r))]
    rw [credit,if_neg t,scan,scan]
    split
    · exact ih d.tail (fun s y => l _ (List.mem_cons_of_mem b y)) (credit_desc v (by simp [Desc])) k
    rw [credit,if_neg t]

theorem scan_paid (d : Desc P) (l : ∀ s ∈ P, m ≤ (ofLex s).1) (T : List (Token α)) (a : α) :
    scan (credit (amount P) [a]) [] (credit P (tag m a :: T)) = T := by
  obtain ⟨Z,K,e,c,y⟩ := retained d l T a
  have h : Desc (amount Z) := by rw [amount,walk_credit (by simp [Desc]),nil_credit];exact reduce_desc _
  rw [c,e,amount_append,absorb h y,scan_prefix (P:=Z) (R:=[]) (credit_pos (amount Z) a).le]
  change scan (credit (amount Z) [a]) (amount Z) (tag m a :: T) = _
  rw [scan,show cost (tag m a) = a from rfl,if_pos le_rfl]
  cases T with
  | nil => rfl
  | cons s T => rw [scan,if_neg (credit_pos _ _).not_ge]

theorem scan_done (u : amount P ≤ W) : scan W [] P = [] := by
  have e := scan_prefix (P:=P) (R:=[]) u []
  rw [List.append_nil] at e;exact e

theorem replies_upper (c : Coupled A H G) (k : G.bound q i D) (h : Starts i D) : D ≤ G.rest q := by
  obtain ⟨u,r,y,z⟩ := k
  rcases Relation.ReflTransGen.cases_head r with eq|⟨v,w,e⟩
  · subst u;exact z
  have d := c.path e
  obtain ⟨b,t,j,_⟩ := c.refine y
  have a := (next_lt j).trans_le ((path_le t).trans (path_le d))
  exact (starts_lt a h w.2).le

/-- 单列原先有 m 上的第一旧件，路径界给出新额上界。在全额实付游标里二者只能同时未扣到第一新件。 -/
theorem residual_scan (d : Desc P) (l : ∀ s ∈ P, m ≤ (ofLex s).1)
    (t : Desc (tag m a::X)) (k : tag m a::X ≤ T)
    (b : credit (scan W [] P) T ≤ scan W [] (credit P (tag m a::X)))
    (h : W ≤ credit (amount P) [a]) : W < credit (amount P) [a] ∧ tag m a::X = T ∧
      scan W [] (credit P (tag m a::X)) = credit (scan W [] P) T := by
  rcases h.eq_or_lt with rfl|y
  · rw [scan_paid d l,scan_done (credit_pos (amount P) a).le,nil_credit] at b
    exact ((Bill.tail_strict t).not_ge (k.trans b)).elim
  rw [scan_short d l (show Desc ([] : List α) from .nil) y] at b ⊢
  have eq := le_antisymm k ((credit_strict _).le_iff_le.mp b)
  exact ⟨y,eq,congrArg _ eq⟩
end
end R5Z.Fee
