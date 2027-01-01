import R5ZChainBillSources

/-! 露出的低行只能切在先前的标记或其森林的一枚实际臂根。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Segment R5ZChainContinue
variable {T V : Table} {r a i p t j : ℕ} {s : List ℕ} {g : Addr}

abbrev Visible (T : Table) (r a : ℕ) := T.Peak a (bare r 1) r ∨ ∃ p, r < p ∧ T (bare r 1) p a

theorem lift_visible (l : a < i) (b : Visible (T.take i) r a) : Visible T r a := by
  rcases b with u|⟨_,e,k⟩
  · exact .inl (u.transport (take_same _ _ l))
  exact .inr ⟨_,e,(take_bit.mp k).2⟩

theorem visible_stack (v : RowStack T (p+2) V s) (d : Valid V s) (l : p+2 ≤ a)
    (hr : 0 < r) (h : r < p) (e : T.Peak (p+2) (bare r 1) p) (b : V (bare r 0) r a) :
    ∃ t, r < t ∧ V (bare r 1) t a := by
  induction v with
  | empty w => have := Table.bound b;omega
  | @add V u s v y _ ih =>
    cases d;rename_i _ _ low d
    rcases lt_trichotomy a u with f|rfl|f
    · obtain ⟨t,y,k⟩ := ih d (take_bit.mpr ⟨f,b⟩)
      exact ⟨t,y,(take_bit.mp k).2⟩
    · refine ⟨_,h,?_⟩;change col V a _ _;rw [y];exact e.bit
    have g : G < bare r 0 := Addr.tip_left .sky hr 0 0
    exact (g.ne (low.low (by omega) f b).1.symm).elim

theorem Grove.visible (f : Grove r T) (l : 0 < r) (u : r < a) (b : T (bare r 0) r a) :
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
    obtain ⟨_,k,d⟩ := o.stack
    exact .inr (visible_stack k d e l o.begin (o.first (Nat.succ_le_of_lt e |>.trans_lt (Table.bound b))) b)

variable {c : TBMS.Native.Column} {α : Ordinal.{0}} {z : R5WReselectReview.Cut} {q : T.Peak p g a}

theorem Surface.low (b : Surface i j T p c α z r q) : bare r 0 ≤ g ∧ g < bare r 1 := by
  rcases b.kind with rfl|⟨t,l,_,rfl⟩
  · exact ⟨le_rfl,bare_mono r (by decide)⟩
  exact ⟨(Addr.lt_tip (by exact ⟨trivial,Nat.zero_le _,trivial⟩ : (bare r 0).Valid) l
    (bare_mono r (by decide : 0 < 1)) 0).le,Addr.tip_lt ..⟩

theorem Surface.control (b : Surface i j T p c α z r q) (u : r < a) : T.Peak a (bare r 1) r := by
  have l := b.left
  have v : T (bare r 0) r p := by
    rcases b.kind with rfl|⟨t,f,_,rfl⟩
    · exact Table.root q.bit
    have h := R5ZChainNested.row_up q.bit
    exact Table.trans (Table.lower h (Loc.head _ 0 _) (bare_mono r (by decide : 0 < 1)).le)
      (Table.root q.bit) b.low.1
  have e := (Table.branch q.bit u b.low.1).mp v
  have m := lift_visible q.left (b.body.visible (by omega) u (take_bit.mpr ⟨q.left,e⟩))
  rcases m with o|⟨t,d,e⟩
  · exact o
  have h := (sources b.path).sink l d e q.bit
  exact ((Addr.tip_left .sky (by omega : 0 < r) 0 0).not_ge (b.low.1.trans_eq h)).elim
end R5ZChainBill
