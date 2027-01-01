import R5ZChainStopOutside

/-! 森林内只在根、末端、宿主处可能读到来自标记以前的非底地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5ZChainNested (Sources)
variable {T V : Table} {r a p s i j : ℕ} {l : List ℕ} {g : Addr}

theorem legacy_stack (v : RowStack T (p+2) V l) (d : Valid V l) (w : p+2 ≤ a)
    (h : r < p) (e : T.Peak (p+2) (bare r 1) p) (b : V g i a) (m : i ≤ r) (k : g ≠ G) :
    ∃ t, r < t ∧ V (bare r 1) t a := by
  induction v with
  | empty y => have := Table.bound b;omega
  | @add V u s v y _ ih =>
    cases d;rename_i _ _ low d
    rcases lt_trichotomy a u with f|rfl|f
    · obtain ⟨t,y,b⟩ := ih d (take_bit.mpr ⟨f,b⟩)
      exact ⟨t,y,(take_bit.mp b).2⟩
    · refine ⟨_,h,?_⟩;change col V a _ _;rw [y];exact e.bit
    exact (k (low.low (by omega) f b).1).elim

theorem legacy (f : Grove r T) (u : r < a) (b : T g i a) (m : i ≤ r) (k : g ≠ G) :
    Visible T r a := by
  induction f with
  | nil w => have := Table.bound b;omega
  | @mark T p w q _ ih =>
    rcases (by have := Table.bound b;omega : a ≤ p).eq_or_lt with rfl|e
    · exact .inl q
    exact lift_visible e (ih (take_bit.mpr ⟨e,b⟩))
  | @full T p o _ ih =>
    rcases lt_trichotomy a p with v|rfl|v
    · exact lift_visible v (ih (take_bit.mpr ⟨v,b⟩))
    · exact .inl o.root
    rcases (Nat.succ_le_of_lt v).eq_or_lt with e|e
    · rw [← e];exact .inr ⟨_,o.begin,o.tip.bit⟩
    obtain ⟨_,v,d⟩ := o.stack
    exact .inr (legacy_stack v d e o.begin (o.first (Nat.succ_le_of_lt e |>.trans_lt (Table.bound b))) b m k)

theorem old_high (o : Sources T) (q : T.Peak p (bare r 0) r) (f : Grove r (T.take p))
    (l : 4 ≤ s) (m : s < r) (u : r ≤ a) (v : a < p) (b : T (bare s 1) s a) : False := by
  have y : T (bare s 1) s r := by
    rcases u.eq_or_lt with rfl|u
    · exact b
    have e : T (bare r 1) r a := by
      rcases lift_visible v (legacy f u (take_bit.mpr ⟨v,b⟩) m.le (by simp [G,bare])) with t|⟨_,_,t⟩
      · exact t.bit
      exact Table.root t
    exact (Table.branch e m (Addr.tip_left .sky m 1 1).le).mp b
  exact (Addr.tip_left .sky m 1 0).not_ge (o.cap l y q.bit)

theorem old_address (o : Sources T) (q : T.Peak p (bare r 0) r) (f : Grove r (T.take p))
    (l : 4 ≤ r) (b : T g i p) (u : g < bare r 0) : g.q < r := by
  rcases o.layer.kinds (l.trans q.left.le) b with rfl|⟨s,_,rfl⟩|⟨s,_,rfl⟩|⟨s,t,y,m,rfl⟩
  · exact (show 0 < r by omega)
  · exact lt_of_not_ge fun v => (v.eq_or_lt.elim (fun e => (by rw [e] at u;exact lt_irrefl _ u))
      (fun k => u.asymm (Addr.tip_left .sky k 0 0)))
  · exact lt_of_not_ge fun v => v.eq_or_lt.elim (fun e => by rw [e] at u;exact u.not_ge (bare_mono _ (by decide : 0 < 1)).le)
      (fun k => u.asymm (Addr.tip_left .sky k 0 1))
  have z : s < r := by
    by_contra! h
    have e : bare r 0 < bare s 1 := h.eq_or_lt.elim (fun e => by rw [e];exact bare_mono _ (by decide : 0 < 1))
      (fun k => Addr.tip_left .sky k 0 1)
    exact u.asymm (Addr.lt_tip (by exact ⟨trivial,Nat.zero_le _,trivial⟩) (h.trans_lt m) e 0)
  exact lt_of_not_ge fun h => old_high o q f y z h (Table.lt (Table.root b)) (R5ZChainNested.row_up b)
end R5ZChainStop
