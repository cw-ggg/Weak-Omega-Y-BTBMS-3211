import R5ZFeeRealLow
/-! 私段的第一真实后位由严格记录拆出。低接继续与否按两份实际首父额决定。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open Classical OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {r i x m q : ℕ} {A : Table} {h g b H : Addr}
    {R : Receipts α} {M : Sheet α} {C : Cash α}

def post (A : Table) (r : ℕ) (H : Addr) := offset r (unroll (sep H r) (sections A r H))

def offered (R : Receipts α) (A : Table) (r : ℕ) (H b : Addr) :=
  let j := post A r H
  if A.BelowCol (r+1) j then personal R A r j b else ([],[])

theorem post_link (o : A.Ordered) (p : LastPaid A r m H) (t : 0 < H.deg)
    (a : Quiet A q r ground (initial H r)) :
    link A r H = some x ↔ x = post A r H ∧ A.BelowCol (r+1) x ∧ A (H.tip r 0) r x := by
  obtain ⟨_,seg⟩ := sections_spec p t a
  constructor
  · intro f;obtain ⟨e,u⟩ := seg.locate p t o a f;exact ⟨e,u.direct.1,u.atRoot.bit⟩
  rintro ⟨rfl,⟨h,y⟩,v⟩
  have c := seg.out (Table.bound y)
  have e := le_antisymm ((sep_front c y).2 rfl) (ground_le (Table.valid y))
  subst h
  have w := sep_low p t c y
  have low := (ground_gap p.paid.1 t).trans (Addr.tip_lt H r 0)
  refine link_iff.mpr ⟨⟨ground,⟨⟨⟨_,y⟩,fun ⦃_⦄ h => w.left h.choose_spec⟩,⟨y,w.first⟩,low,
    ⟨v,w.second⟩⟩⟩,?_⟩
  intro i h u
  exact le_of_not_gt fun l => (u.under a o).2.not_ge (seg.stay u.direct.1.left l)

local notation "booked" => book A M C

theorem idle_post (o : A.Ordered) (p : LastPaid A r m H) (t : 0 < H.deg)
    (a : Quiet A q r ground (initial H r)) (l : LastPaid A (r+1) r g) (w : 0 < g.deg)
    (n : ¬ M.plus (r+1)) (z : ¬ (A.BelowCol (r+1) (post A r H) ∧ A (H.tip r 0) r (post A r H))) :
    ((booked).atRow r H).later = [] := by
  rw [book_back l w n,back]
  cases b : link A r H with
  | none => rfl
  | some x =>
    obtain ⟨rfl',u⟩ := (post_link o p t a).mp b
    exact (z (rfl' ▸ u)).elim

/-- 公用计价始于 b 之上。未收下一棵，或收在组底以前，都没有转交。 -/
theorem actual_post (o : A.Ordered) (p : LastPaid A r m H) (t : 0 < H.deg)
    (a : Quiet A q r ground (initial H r)) (s : Band A H r g) (l : LastPaid A (r+1) r g)
    (w : 0 < g.deg) (n : ¬ M.plus (r+1)) (ret : Retained booked A)
    (v : M.Siblings A) (cap : Admissible A M C) (z : ground ≤ b) (high : b < H.tip r 0) :
    let P := lowPrior M A r H (aboveGate b)
    let Q := offered booked A r H b
    Q.1 ≤ P ∧ ((booked).atRow r H).later = returnLow P Q.1 Q.2 := by
  let x := post A r H
  have k : (booked).ValidAt A x (b < ·) := fun ⦃_ _⦄ p _ t => (step_read cap (compute _ _ _ _ _)).valid p t v
  dsimp only [offered]
  by_cases inside : A.BelowCol (r+1) x
  · rw [if_pos inside]
    by_cases hit : A (H.tip r 0) r x
    · have y := (post_link o p t a).mpr (show x = post A r H ∧ _ from ⟨rfl,inside,hit⟩)
      obtain ⟨_,seg⟩ := sections_spec p t a
      have u := (seg.locate p t o a y).2
      rw [u.personal p t v k z high]
      have a0 : aboveGate b ground = false := decide_eq_false z.not_gt
      have q := low_receive u p t s l w v a0 (decide_eq_true high) y n ret
      rw [u.over_fee p t] at q;exact q
    obtain ⟨i,bi⟩ := inside
    obtain ⟨_,seg⟩ := sections_spec p t a
    have c := seg.out (Table.bound bi)
    have e := le_antisymm ((sep_front c bi).2 rfl) (ground_le (Table.valid bi))
    subst i
    have u := sep_low p t c bi
    obtain ⟨d,f⟩ := s.low_bit p l w
    have lt := u.less bi hit d l.paid.1 f v k z high
    change (personal booked A r (post A r H) b).1 < lowPrior M A r H (aboveGate b) at lt
    exact ⟨lt.le,by rw [idle_post o p t a l w n (fun h => hit h.2),returnLow,if_neg lt.ne]⟩
  rw [if_neg inside,idle_post o p t a l w n (fun h => inside h.1)]
  exact ⟨nilLe _,by simp [returnLow]⟩
end
end R5Z.Fee
