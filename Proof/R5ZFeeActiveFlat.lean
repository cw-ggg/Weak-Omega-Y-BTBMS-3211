import R5ZFeeActiveTrial
/-! 首败以前的原生地址、实价和付款父字。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}
open OY.Projection OY.Physical
variable {α : Type} [LinearOrder α] [OrderBot α] {R : Receipts α} {b : Addr}

def Flat (A : Table) (x : ℕ) := ∀ ⦃y i h⦄, y ≤ x → A h i y → h.deg = 0

theorem Flat.shape (s : Flat A x) (k : y ≤ x) (t : A h i y) : h = Addr.sky.tip h.q 0 := by
  have z := s k t
  cases h with
  | sky => exact (Table.pos t rfl).elim
  | tip H v n =>
    change n = 0 at z;subst n
    by_cases a : H = .sky
    · subst H;rfl
    have w := ((Table.loc (Table.root t)).prefix.resolve_left a)
    have l := (Table.lt (Table.root t)).le.trans k
    exact ((Addr.permits_iff a).mp (Table.valid t).2.2).not_ge (s l w).le |>.elim

theorem Flat.index (s : Flat A x) (k : y ≤ x) (t : A h i y) (u : A g m x) (l : h ≤ g) : h.q ≤ g.q := by
  by_contra! b
  exact l.not_gt (by simpa only [← s.shape k t,← s.shape le_rfl u] using Addr.tip_left .sky b 0 0)

theorem Flat.issue (s : Flat A x) (M : Sheet α) (k : y ≤ x) (h : Addr) : M.issue A y h = pureFee 0 := by
  rw [Sheet.issue]
  cases e : main A y h with
  | none => rfl
  | some a =>
    obtain ⟨p,w,_⟩ := (main_some.mp e).1
    exact (w.ne (s k p.1).symm).elim

theorem Flat.old (s : Flat A x) (M : Sheet α) (k : y ≤ x) (h : Addr) : M.old A y h = pureFee 0 := by
  rw [Sheet.old]
  cases e : cover A h.q y with
  | none => rfl
  | some f => exact s.issue M (((cover_some.mp e).2.elim Eq.le (fun w => w.left.le)).trans k) _

def Plain (R : Receipts α) (A : Table) (y : ℕ) :=
  (∀ ⦃i h⦄, A h i y → R.nominal A y i h = pureFee 0) ∧
  ∀ ⦃m H⦄, LastPaid A y m H → R.final A y m H = [mark m (pureFee 0)]

theorem Flat.plain (s : Flat A x) (R : Receipts α) (k : y < x) : Plain R A y := by
  refine ⟨fun ⦃i h⦄ t => by rw [Sheet.nominal,if_pos (s k.le t),s.old _ k.le],?_⟩
  intro m H p
  rw [Receipts.final,if_pos (s k.le p.paid.1),Sheet.settleLow]
  cases e : cover A H.q y with
  | none => rfl
  | some f =>
    have l := ((cover_some.mp e).2.elim Eq.le (fun w => w.left.le)).trans k.le
    simp only [s.issue _ l,s.issue _ k];split <;> simp

theorem Flat.end_plain (s : Flat A x) (R : Receipts α) (p : LastPaid A x m H) (w : m < q)
    (b : Inside A q x) (n : Inside A q (x+1)) : Plain R A x := by
  refine ⟨fun ⦃i h⦄ t => by rw [Sheet.nominal,if_pos (s le_rfl t),s.old _ le_rfl],?_⟩
  intro i g u
  have e := le_antisymm (p.high u.paid.1) (u.high p.paid.1)
  subst g
  rw [Receipts.final,if_pos (s le_rfl p.paid.1),Sheet.settle_live _ ((Table.le p.paid.1).trans_lt w) b n,
    s.old _ (b.elim Eq.le (fun w => w.left.le))]

variable {ok : Addr → Prop} {U V : List ℕ}

theorem Plain.read (s : Plain R A y) (t : Trace (col A y) y ok U)
    (k : ∀ ⦃h g⦄, ok h → h ≤ g → ok g) :
    R.paid A y ok U = U.map (fun i => mark i (pureFee 0)) := by
  induction U generalizing ok with
  | nil => rfl
  | cons i U ih =>
    cases U with
    | nil =>
      obtain ⟨h,z,_,p⟩ := trace_last t k
      rw [Receipts.paid_last _ z,s.2 p];rfl
    | cons m U =>
      cases t with
      | cons a u =>
        rw [Receipts.paid_step _ (head_pick (A.fits y) a) (List.cons_ne_nil _ _),s.1 a.bit,
          ih u (fun ⦃_ _⦄ t z => ⟨k t.1 z,t.2.trans_le z⟩)]
        cases u with
        | cons c _ =>
          have w := a.last c.lt c.allow.1 c.bit
          have l : mark m (pureFee (α:=α) 0) ≤ mark i (pureFee 0) :=
            Prod.Lex.le_iff.mpr (w.lt_or_eq.imp_right (fun e => ⟨e,le_rfl⟩))
          rw [List.map_cons,List.map_cons,credit,if_neg l.not_gt];rfl

theorem Plain.more (s : Plain R A y) (t : Trace (col A y) y (b < ·) U) :
    laterCharge R A y (b < ·) = U.map (fun i => mark i (pureFee 0)) :=
  (later_charge R t).trans (s.read t (fun ⦃_ _⦄ h l => h.trans_le l))

theorem Plain.whole (s : Plain R A y) : total R A y = (FeeStar.rows A y).map (fun a => mark a.2 (pureFee 0)) := by
  rw [total,s.read (parents_spec A y) (fun ⦃_ _⦄ _ _ => trivial),← rows_parents,List.map_map];rfl
end
end R5Z.Fee.Pieces.Forest.Active
