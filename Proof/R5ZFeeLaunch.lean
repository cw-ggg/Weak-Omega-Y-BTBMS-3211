import R5ZFeeBand
/-! 从同父实际累计计算直接转交、饱和与未饱和三种起价，不把恰到组顶当作超过。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Fee
open OY OY.Projection
open OmegaY.Normalization.Scale Table
open Failure
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {g H : Addr}
  {m q r d n i : ℕ} {K J : α} {R : Receipts α} {b : Advance α}

theorem pure_le (h : n ≤ d) : pureFee (α:=α) n ≤ pureFee d := by
  rcases h.eq_or_lt with rfl|v
  · exact le_rfl
  exact Prod.Lex.le_iff.mpr (.inl v)

theorem private_lt (t : 0 < n) (J : α) : lowFee (n-1) J < pureFee n :=
  Prod.Lex.lt_iff.mpr (.inl (by change n-1 < n;omega))

theorem low_cut (p : K ≤ J) (t : 0 < n) (m : ℕ) (D : List (Slot α)) :
    cutTail K (mark m (lowFee (n-1) J)::D) = [mark m (pureFee n)] := by
  have e : hit K (lowFee (n-1) J) := p
  simp only [cutTail,bill,mark,ofLex_toLex,e,if_true,up]
  rw [show (ofLex (lowFee (n-1) J)).1 + 1 = n by change n-1+1=n;omega]

/-- 饱和且有效次可能下降。前额后只要求落在相应真实闭区间。 -/
theorem Advance.saturated (k : ⊥ < K) (t : 0 < n) (u : n ≤ d) (v : b.valid K d)
    (lo : credit b.prior [lowFee (n-1) K] ≤ b.incoming)
    (hi : b.incoming ≤ credit b.prior [pureFee n])
    (last : b.incoming = credit b.prior [pureFee n] → b.later = []) (m : ℕ) :
    b.due K m d = [mark m (pureFee n)] := by
  rcases hi.eq_or_lt with e|e
  · rw [b.single e (pure_le u) k,last e,pure_cut k];rfl
  have l := (credit_pos _ _).trans_le lo
  have w : [pureFee (α:=α) n] ≤ [pureFee d] := consLe.mpr
    ((pure_le u).eq_or_lt.elim (fun z => .inr ⟨z,le_rfl⟩) Or.inl)
  have a := e.trans_le ((credit_strict _).monotone w)
  have z := v.2.1 l a.le
  rw [due,project,if_neg l.not_ge,if_neg a.not_gt]
  have f := credit_debit l.le v.1
  cases y : debit b.prior b.incoming with
  | nil => rw [y] at z;exact False.elim z
  | cons c C =>
    rw [y] at f z
    rw [middle_cons k z]
    have st := (credit_strict _).le_iff_le.mp (lo.trans_eq f.symm)
    have ed := (credit_strict _).lt_iff_lt.mp (f.trans_lt e)
    have l1 : mark m (lowFee (n-1) K) ≤ mark m c := (mark_strict _).monotone
      ((consLe.mp st).elim le_of_lt (fun z => z.1.le))
    have l2 : c < pureFee n := (List.cons_lt_cons_iff.mp ed).resolve_right
      (fun z => List.not_lt_nil _ z.2)
    have low : [mark m (lowFee (n-1) K)] ≤ mark m c::b.later := consLe.mpr
      (l1.eq_or_lt.elim (fun t => .inr ⟨t,nilLe _⟩) Or.inl)
    have top : mark m c::b.later ≤ [mark m (pureFee n)] := le_of_lt (List.Lex.rel (mark_strict m l2))
    have h := cutTail_mono K low
    have h' := cutTail_mono K top
    rw [low_cut le_rfl t] at h
    rw [pure_cut k,cutTail] at h'
    exact le_antisymm h' h

theorem Band.low_address (p : LastPaid A r m H) (s : Band A H r g) :
    low g r = H.tip r 0 := by
  cases s with
  | mid v l u =>
    rw [(group_tip p v.bit l u).1]; simp [low]
  | top => simp [low,(Table.loc p.paid.1).root.trans_lt (Table.lt p.paid.1)]

theorem Band.source (p : LastPaid A r m H) (s : Band A H r g)
    (e : LastPaid A (r+1) r g) (t : 0 < g.deg) :
    main A (r+1) (H.tip r 0) = some g ∧ Direct A r (r+1) ∧ ¬ Continued A (r+1) g := by
  refine ⟨main_some.mpr ⟨⟨e.paid,t,s.low_address p⟩,fun _ z => e.high z.1.1⟩,
    ⟨⟨g,e.paid.1⟩,fun ⦃_⦄ h => Nat.lt_succ_iff.mp h.left⟩,?_⟩
  rintro ⟨_,_,l,a⟩
  exact l.not_ge (e.high a)

theorem Band.issued (R : Receipts α) (p : LastPaid A r m H) (s : Band A H r g)
    (e : LastPaid A (r+1) r g) (t : 0 < g.deg) (u : ¬ R.plus (r+1)) :
    R.issue A (r+1) (H.tip r 0) = lowFee (g.deg-1) (R.packet (r+1)) := by
  obtain ⟨w,_,f⟩ := s.source p e t
  rw [Sheet.issue,w]
  simp [f,u]

namespace Receipts
open Classical

/-- 只列单个入口的读数，不比较两个候选。低档、饱和、私段和真正转交均按整列实额。 -/
structure Register (R : Receipts α) (A : Table) (r : ℕ) (H : Addr) : Prop where
  valid : (R.atRow r H).valid (R.name r) H.deg
  low : (∀ ⦃g⦄, A g r (r+1) → g < H.tip r 0) → (R.atRow r H).incoming ≤ (R.atRow r H).prior
  high : ∀ ⦃g⦄, H < g → A g r (r+1) →
    credit (R.atRow r H).prior [pureFee H.deg] ≤ (R.atRow r H).incoming
  zero : ∀ ⦃g⦄, Band A H r g → LastPaid A (r+1) r g → g.deg = 0 →
    (R.atRow r H).incoming = credit (R.atRow r H).prior [pureFee 0] ∧ (R.atRow r H).later = []
  part : ∀ ⦃g⦄, Band A H r g → LastPaid A (r+1) r g → 0 < g.deg → ¬ R.plus (r+1) →
    (R.atRow r H).incoming = credit (R.atRow r H).prior [R.issue A (r+1) (H.tip r 0)]
  sat : ∀ ⦃g⦄, Band A H r g → LastPaid A (r+1) r g → 0 < g.deg → R.plus (r+1) →
    let c := R.atRow r H
    let t := credit c.prior [pureFee g.deg]
    credit c.prior [lowFee (g.deg-1) (R.name r)] ≤ c.incoming ∧
      c.incoming ≤ t ∧ (c.incoming = t → c.later = [])
  turn : ∀ ⦃g X⦄, Band A H r g → g < H → OY.Trace (col A (r+1)) (r+1) (H ≤ ·) X → X ≠ [] →
    (R.atRow r H).incoming = credit (R.atRow r H).prior [pureFee g.deg] ∧
      (R.atRow r H).later = R.paid A (r+1) (H ≤ ·) X

def read (R : Receipts α) (r m : ℕ) (H : Addr) (K : α) := cutTail K (R.owed r m H)

namespace Register
variable {X : List ℕ}

theorem turned (s : R.Register A r H) (p : LastPaid A r m H) (b : Band A H r g)
    (u : g < H) (v : OY.Trace (col A (r+1)) (r+1) (H ≤ ·) X) (e : X ≠ [])
    (k : ⊥ < K) (l : K ≤ R.name r) :
    R.read r m H K = mark m (pureFee g.deg) :: cutTail K (R.paid A (r+1) (H ≤ ·) X) := by
  obtain ⟨a,c⟩ := s.turn b u v e
  rw [read,owed,Advance.single _ a (pure_le (b.le p)) (R.pos r),c,cutTail_compose k l,pure_cut k]

theorem ended (s : R.Register A r H) (p : LastPaid A r m H) (b : Band A H r g)
    (e : LastPaid A (r+1) r g) (k : ⊥ < K) (l : K ≤ R.name r) :
    R.read r m H K = if g.deg = 0 ∨ R.plus (r+1) then [mark m (pureFee g.deg)] else
      cutTail K (mark m (lowFee (g.deg-1) (R.packet (r+1))) :: (R.atRow r H).later) := by
  by_cases t : g.deg = 0
  · obtain ⟨a,c⟩ := s.zero b e t
    rw [if_pos (.inl t),read,owed,Advance.single _ a (pure_le (Nat.zero_le _)) (R.pos r),
      cutTail_compose k l,c,pure_cut k,t];rfl
  have v := Nat.pos_of_ne_zero t
  by_cases z : R.plus (r+1)
  · obtain ⟨f,y,d⟩ := s.sat b e v z
    rw [if_pos (.inr z),read,owed,Advance.saturated (R.pos r) v (b.le p) s.valid f y d,pure_cut k]
    rfl
  have w := s.part b e v z
  rw [b.issued R p e v z] at w
  rw [if_neg (not_or.mpr ⟨t,z⟩),read,owed,Advance.single _ w
    ((private_lt v _).le.trans (pure_le (b.le p))) (R.pos r),cutTail_compose k l]

theorem low_read (s : R.Register A r H) (lo : ∀ ⦃g⦄, A g r (r+1) → g < H.tip r 0)
    (m : ℕ) (k : ⊥ < K) : R.read r m H K = [mark m (pureFee 0)] := by
  rw [read,owed,Advance.due_low _ (s.low lo),pure_cut k];rfl

theorem full_read (s : R.Register A r H) (t : H < g) (y : A g r (r+1))
    (m : ℕ) (k : ⊥ < K) : R.read r m H K = [mark m (pureFee H.deg)] := by
  rw [read,owed,Advance.due_full _ (R.pos r) s.valid (s.high t y),pure_cut k];rfl

theorem bound (s : R.Register A r H) (m : ℕ) (k : ⊥ < K) :
    [mark m (pureFee 0)] ≤ R.read r m H K ∧ R.read r m H K ≤ [mark m (pureFee H.deg)] := by
  have z : R.owed r m H ≤ [mark m (pureFee H.deg)] := project_ceiling (R.pos r) s.valid
  have y := cutTail_mono K z
  rw [pure_cut k,cutTail] at y
  exact ⟨le_trans (project_floor (R.pos r) s.valid) (cutTail_ge K _),y⟩

end Register
end Receipts
end
end R5Z.Fee
