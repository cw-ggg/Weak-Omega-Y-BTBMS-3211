import R5ZFeeMint
/-! §7.3 由后向前算每笔普通结余。私价取整表，未满后的低接沿真实底树搜索。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table
open Failure Classical
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {A : Table} {H h g : Addr}
  {r m q j d x : ℕ} {R T : Receipts α} {M : Sheet α}

/-- 饱和组在本名开价后保留的真正同父清单和转往早父后的带父原串。 -/
structure Closing (α : Type) where
  same : List (Letter α)
  older : List (Slot α)

abbrev Cash (α : Type) := ℕ → Addr → Closing α

def Admissible (A : Table) (M : Sheet α) (C : Cash α) :=
  ∀ ⦃r g⦄, LastPaid A (r+1) r g → 0 < g.deg → M.plus (r+1) →
    Cap g.deg (C r g).same (C r g).older

def link (A : Table) (r : ℕ) (H : Addr) := if v : ∃ x t, LowLink A r x H t then
  some (Nat.find v) else none

theorem link_iff : link A r H = some x ↔ (∃ t, LowLink A r x H t) ∧
    ∀ ⦃y t⦄, LowLink A r y H t → x ≤ y := by
  rw [link];split
  next v =>
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ (show (∃ t, LowLink A r (Nat.find v) H t) ∧
        ∀ ⦃y t⦄, LowLink A r y H t → Nat.find v ≤ y from
      ⟨Nat.find_spec v,fun ⦃_ _⦄ w => Nat.find_min' v ⟨_,w⟩⟩),
      fun w => le_antisymm (Nat.find_min' v w.1) (w.2 (Nat.find_spec v).choose_spec)⟩
  next n => exact ⟨fun e => by contradiction,fun w => (n ⟨_,w.1⟩).elim⟩

def back (R : Receipts α) (A : Table) (r : ℕ) (H : Addr) :=
  match link A r H with
  | none => []
  | some x => laterCharge R A x (H ≤ ·)

def close (C : Cash α) (R : Receipts α) (A : Table) (r : ℕ) (H g : Addr) : Closing α :=
  if Continued A (r+1) g then
    ⟨(block A r (r+1)).map (chargedRow R.toSheet A (r+1)),laterCharge R A (r+1) (g < ·)⟩
  else if g.deg = 0 then
    ⟨before R.toSheet A (r+1) g ++ [R.settleLow A (r+1) g],[]⟩
  else
    let P := freePrefix R.toSheet A r g
    let a := R.issue A (r+1) (low g r)
    if R.plus (r+1) then ⟨P ++ a :: (C r g).same,reduce (C r g).older⟩
    else ⟨P ++ [a],reduce (back R A r H)⟩

variable {C : Cash α}
theorem close_tender (k : Admissible A R.toSheet C) (s : SlotMax A (r+1) r g) (H : Addr) :
    Tender R A r g (close C R A r H g).same (close C R A r H g).older := by
  unfold close
  split
  next u => exact .onward u
  next u =>
    have f : LastPaid A (r+1) r g := ⟨direct_paid s.bit,
      fun ⦃_ _⦄ y => le_of_not_gt fun t => u ⟨_,_,t,y⟩⟩
    split
    next z => exact .zero f z
    next z =>
      have p := Nat.pos_of_ne_zero z
      dsimp only
      split
      next t => exact .full f p t (k f p t)
      next t => exact .bare f p t

def step (C : Cash α) (R : Receipts α) (A : Table) (r : ℕ) (H : Addr) : Advance α :=
  let P := reduce (before R.toSheet A r H)
  if h : A.BelowCol r (r+1) then
    let b := close C R A r H (slotMax h).choose
    ⟨P,reduce b.same,b.older⟩
  else ⟨P,[],[]⟩

theorem step_read (k : Admissible A R.toSheet C) (h : R.atRow r H = step C R A r H) :
    Reading R A r H := by
  constructor <;> rw [h,step] <;> dsimp only <;> split
  · rfl
  · rfl
  next t => exact .inr ⟨_,_,(slotMax t).choose_spec,close_tender k (slotMax t).choose_spec H,rfl⟩
  next t => exact .inl ⟨fun ⦃g⦄ b => (t ⟨g,b⟩).elim,rfl⟩

theorem later_at {X Y : ℕ → Addr → Advance α} (M : Sheet α) (e : X x = Y x) (ok : Addr → Prop) :
    laterCharge ⟨M,X⟩ A x ok = laterCharge ⟨M,Y⟩ A x ok := by
  unfold laterCharge
  generalize (trace_exists (A.fits x) ok x).choose = L
  induction L generalizing ok with
  | nil => rfl
  | cons i L ih =>
    rw [Receipts.paid,Receipts.paid];simp only [Receipts.final,Receipts.owed,e,ih]

theorem step_at {X Y : ℕ → Addr → Advance α} (M : Sheet α)
    (e : ∀ x, r < x → r < A.n → X x = Y x) (H : Addr) :
    step C ⟨M,X⟩ A r H = step C ⟨M,Y⟩ A r H := by
  by_cases h : A.BelowCol r (r+1)
  · have k := h.left.trans (Table.bound h.choose_spec)
    have b : back ⟨M,X⟩ A r H = back ⟨M,Y⟩ A r H := by
      rw [back,back]
      cases y : link A r H with
      | none => rfl
      | some i =>
        obtain ⟨t,a⟩ := (link_iff.mp y).1
        exact later_at M (e i (Table.lt a.atRoot.bit) k) _
    have u := later_at (A:=A) M (e _ (Nat.lt_succ_self r) k)
    simp only [step,dif_pos h,close,b,u]
  simp only [step,dif_neg h]

/-- 递归只读物理位置更晚的列，盖住整层及越过私段的低接。 -/
def sweep (A : Table) (M : Sheet α) (C : Cash α) : ℕ → ℕ → Addr → Advance α :=
  Nat.rec (motive:=fun _ => ℕ → Addr → Advance α) (fun _ _ => ⟨[],[],[]⟩)
    (fun _ next => step C ⟨M,next⟩ A)

theorem stable (A : Table) (M : Sheet α) (C : Cash α) (n k r : ℕ) (u : A.n ≤ r+n) (v : A.n ≤ r+k) :
    sweep A M C (n+1) r = sweep A M C (k+1) r := by
  induction n generalizing k r with
  | zero => funext H;apply step_at;intros;omega
  | succ n ih =>
    cases k with
    | zero => funext H;apply step_at;intros;omega
    | succ k =>
      funext H;apply step_at
      intro x l _
      exact ih k x (by omega) (by omega)

def book (A : Table) (M : Sheet α) (C : Cash α) : Receipts α := ⟨M,sweep A M C (A.n+1)⟩

theorem compute (A : Table) (M : Sheet α) (C : Cash α) (r : ℕ) (H : Addr) :
    (book A M C).atRow r H = step C (book A M C) A r H :=
  congrFun (stable A M C A.n (A.n+1) r (by omega) (by omega)) H

theorem computed (o : A.Ordered) (a : M.Accepted A) (s : Twins M A) (k : Admissible A M C)
    (t : ∀ i, ⊥ < M.packet i) (q d j : ℕ) : Accounts (book A M C) A q d j :=
  mint o a s (fun ⦃_ _ _⦄ _ _ _ _ _ => step_read k (compute _ _ _ _ _)) t

theorem book_back (e : LastPaid A (r+1) r g) (t : 0 < g.deg) (z : ¬ M.plus (r+1)) (H : Addr) :
    ((book A M C).atRow r H).later = reduce (back (book A M C) A r H) := by
  have b : A.BelowCol r (r+1) := ⟨_,e.paid.1⟩
  have s := (slotMax b).choose_spec
  have eq := le_antisymm (e.high s.bit) (s.high e.paid.1)
  rw [compute,step]
  simp only [dif_pos b,eq,close,if_neg (end_not e),if_neg t.ne',book,z,if_false]
end
end R5Z.Fee
