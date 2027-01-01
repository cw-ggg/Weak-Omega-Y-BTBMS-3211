import R5ZFeeExit
/-! 首次换父恰耗完一笔时，利用该列自身的同额转出恢复越过的真父。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] {G : Replies α} {A : Table} {b : Addr}
  {v m w q u i : ℕ} {D : List (Token α)}

omit [LinearOrder α] in
theorem target_unique (x : G.step v m) (y : G.step v w) : m = w := by
  obtain ⟨_,_,l⟩ := x.2
  obtain ⟨_,_,r⟩ := y.2
  exact congrArg (fun a => (ofLex a).1) (List.cons.inj (l.symm.trans r)).1

theorem step_left (h : Coupled A b G) (x : G.step v m) : m < v := by
  obtain ⟨_,y,z,_⟩ := h.refine x
  exact (next_lt z).trans_le (path_le y)

omit [LinearOrder α] in
theorem comparable (t : G.reach v m) (s : G.reach v q) : G.reach m q ∨ G.reach q m := by
  induction t with
  | refl => exact .inl s
  | tail h e ih =>
    rcases ih with y|y
    · rcases Relation.ReflTransGen.cases_head y with rfl|⟨_,a,r⟩
      · exact .inr (Relation.ReflTransGen.single e)
      exact .inl ((target_unique a e) ▸ r)
    exact .inr (y.tail e)

theorem between_path (c : Coupled A b G) (r : G.reach v m) (s : G.reach v q) (l : q ≤ m) :
    G.reach m q := by
  rcases comparable r s with h|h
  · exact h
  have e := le_antisymm (path_le (c.path h)) l
  subst q;exact .refl

theorem inherited (c : Coupled A b G) (v0 : G.reach v q) (l : i < q) (k : G.bound v i D) :
    G.bound q i D := by
  obtain ⟨u,t,x,e⟩ := k
  refine ⟨u,?_,x,e⟩
  rcases comparable v0 t with r|r
  · exact r
  rcases Relation.ReflTransGen.cases_head r with eq|⟨j,w,s⟩
  · subst u;exact .refl
  obtain rfl := target_unique x w
  exact (l.not_ge (path_le (c.path s))).elim

/-- 从给足末名的真正晚父 v 出发。或仍经 q，或只在第一步越过一个真正的旧回复父 m。 -/
def Via (G : Replies α) (v q : ℕ) :=
  G.reach v q ∨ ∃ w m, G.step v w ∧ G.bound m w (G.rest v) ∧ G.reach m q

theorem Via.restore (c : Coupled A b G) (p : Via G v q) (l : i < q) (h : Starts i D)
    (k : G.bound v i D) : G.bound q i D := by
  rcases p with y|⟨w,m,x,d,e⟩
  · exact inherited c y l k
  rcases lt_or_ge w q with t|t
  · obtain ⟨j,a,y,z⟩ := inherited c e t d
    have u := replies_upper c k h
    have iw := le_of_not_gt fun g => (starts_lt g x.2 h).not_ge u
    rcases iw.eq_or_lt with rfl|v
    · exact ⟨j,a,y,u.trans z⟩
    obtain ⟨f,r,s,d'⟩ := k
    rcases Relation.ReflTransGen.cases_head r with eq|⟨i',r',m'⟩
    · subst f;exact (v.ne (target_unique s x)).elim
    obtain rfl := target_unique r' x
    exact ⟨f,(a.tail y).trans m',s,d'⟩
  obtain ⟨j,r,s,_⟩ := d
  have through := between_path c (r.tail s) e t
  exact inherited c (Relation.ReflTransGen.head x through) l k

variable {raw : ℕ → List (Token α)} {active : ℕ → Prop} {W : List α}

theorem paid_at (Z : List (Token α)) (a : α) (e : amount (Z ++ [tag m a]) = W)
    (y : raw v = Z ++ tag m a::D) : (query raw active W).rest v = D := by
  change scan W [] (raw v) = D
  have r : raw v = (Z ++ [tag m a]) ++ D := by simp [y]
  rw [r,scan_prefix (P:=Z ++ [tag m a]) (R:=[]) e.le]
  change scan W (amount (Z ++ [tag m a])) D = D
  rw [e]
  cases D with
  | nil => rfl
  | cons t D => rw [scan,if_neg (credit_pos _ _).not_ge]

theorem bypassed (c : Bypass raw active W) (act : active v) (l : w < m)
    (Z : List (Token α)) (a t : α) (e : amount (Z ++ [tag m a]) = W)
    (y : raw v = Z ++ tag m a :: tag w t :: D) (s : (query raw active W).reach m q) :
    Via (query raw active W) v q := by
  have k := paid_at (active:=active) _ _ e y
  exact .inr ⟨w,m,⟨act,_,_,k⟩,k.symm ▸ c act y l e,s⟩

variable {β : Type} [LinearOrder β] [OrderBot β] {R : Receipts β} {x : ℕ}

def Crossing (R : Receipts β) (A : Table) (q x : ℕ) :=
  tailAt R A q x = [] ∨ ∃ active b i v V t,
    let G := query (total R A) active (face R A q x)
    later q (total R A x) = V ++ [tag v t] ∧ Coupled A b G ∧ Starts i (tailAt R A q x) ∧ G.bound v i (tailAt R A q x) ∧ Via G v q

theorem Crossing.routed (c : Crossing R A q x) : Routed R A q x := by
  rcases c with y|⟨a,b,i,z,_,_,_,k,h,y,v⟩
  · exact .inl y
  have l : i < q := by
    obtain ⟨t,D,e⟩ := h
    have w : tag i t ∈ tailAt R A q x := by rw [e];exact List.mem_cons_self
    exact of_decide_eq_true (List.mem_filter.mp w).2
  exact .inr ⟨a,b,i,k,h,v.restore k l h y⟩
end
end R5Z.Fee
