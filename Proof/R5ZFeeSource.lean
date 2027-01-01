import R5ZBillChange
import R5ZPhysOYCursor
/-! §§7.1–7.3. 用真实付款父查询发出者及其最高次。原价在整表上读。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Z.Fee
open OmegaY.Normalization.Scale
open OY OY.Projection
noncomputable section
open Classical
variable {A : Table} {x f i q u v : ℕ} {h l : Addr}

def Scope (A : Table) (i f x : ℕ) := Direct A i f ∧ Inside A f x

theorem scope_iff : (∃ f, Scope A i f x) ↔ A.BelowCol i x := by
  constructor
  · rintro ⟨f,d,rfl|a⟩
    · exact d.1
    exact d.1.trans a
  rintro ⟨_,b⟩
  obtain ⟨f,⟨d,s,_⟩,_⟩ := issuer b
  exact ⟨f,d,s⟩

def cover (A : Table) (i x : ℕ) : Option ℕ :=
  if w : ∃ f, Scope A i f x then some w.choose else none

theorem cover_some : cover A i x = some f ↔ Scope A i f x := by
  unfold cover
  split
  next w =>
    have a := w.choose_spec
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ a,fun b => a.1.unique b.1 a.2 b.2⟩
  next w => exact ⟨fun e => by contradiction,fun a => (w ⟨_,a⟩).elim⟩

theorem cover_none : cover A i x = none ↔ ¬ A.BelowCol i x := by
  simp [cover,← scope_iff]

theorem Inside.trans (a : Inside A i u) (b : Inside A u x) : Inside A i x := by
  rcases a with rfl|a
  · exact b
  rcases b with rfl|b
  · exact .inr a
  exact .inr (a.trans b)

theorem cover_same (t : i < q) (b : Inside A q x) : cover A i x = cover A i q := by
  cases e : cover A i q with
  | none =>
    rw [cover_none] at e ⊢
    rcases b with rfl|b
    · exact e
    exact fun y => e (y.chain b t)
  | some f =>
    obtain ⟨d,s⟩ := cover_some.mp e
    exact cover_some.mpr ⟨d,Inside.trans s b⟩

def low (h : Addr) (m : ℕ) : Addr :=
  if h.q < m then h.tip m 0 else match h with
    | .sky => .sky
    | .tip H _ _ => H.tip m 0

def Issued (A : Table) (f : ℕ) (l h : Addr) :=
  Pays (col A f) h l.q ∧ 0 < h.deg ∧ low h l.q = l

theorem issued_max (w : ∃ h, Issued A f l h) :
    ∃ h, Issued A f l h ∧ ∀ g, Issued A f l g → g ≤ h :=
  max_on (s := {g | Issued A f l g})
    ((A.fits f).finite.subset fun _ y => ⟨_,y.1.1⟩) w

def main (A : Table) (f : ℕ) (l : Addr) : Option Addr :=
  if w : ∃ h, Issued A f l h then some (issued_max w).choose else none

theorem main_some : main A f l = some h ↔ Issued A f l h ∧ ∀ g, Issued A f l g → g ≤ h := by
  unfold main
  split
  next w =>
    have t := (issued_max w).choose_spec
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ t,fun v => le_antisymm (v.2 _ t.1) (t.2 _ v.1)⟩
  next w => exact ⟨fun e => by contradiction,fun v => (w ⟨_,v.1⟩).elim⟩

def Continued (A : Table) (f : ℕ) (h : Addr) := ∃ i g, h < g ∧ A g i f

structure Sheet (α : Type) [LinearOrder α] [OrderBot α] where
  name : ℕ → α
  pos : ∀ i, ⊥ < name i
  mono : StrictMono name
  plus : ℕ → Prop
  packet : ℕ → α

variable {α : Type} [LinearOrder α] [OrderBot α] {M : Sheet α}

namespace Sheet
variable (M : Sheet α)

def issue (A : Table) (f : ℕ) (l : Addr) : Letter α :=
  match main A f l with
  | none => pureFee 0
  | some h => lowFee (h.deg-1) (if Continued A f h ∨ M.plus f then M.name l.q else M.packet f)

def Accepted (A : Table) := ∀ ⦃f : ℕ⦄ ⦃l h : Addr⦄, Direct A l.q f → main A f l = some h →
  ¬ Continued A f h → ¬ M.plus f → M.packet f ≤ M.name l.q

def old (A : Table) (x : ℕ) (l : Addr) : Letter α :=
  match cover A l.q x with
  | none => pureFee 0
  | some f => M.issue A f l

def nominal (A : Table) (x : ℕ) (_ : ℕ) (h : Addr) : Letter α :=
  if h.deg = 0 then M.old A x h else pureFee h.deg

def settleLow (A : Table) (x : ℕ) (l : Addr) : Letter α :=
  match cover A l.q x with
  | none => pureFee 0
  | some f => if f = x ∨ Inside A f (x+1) then M.issue A f l
    else if Direct A l.q (x+1) then M.issue A (x+1) l else pureFee 0

def Siblings (A : Table) := ∀ ⦃l : Addr⦄ ⦃f g⦄, Direct A l.q f → Direct A l.q g → f < g →
  M.issue A g l ≤ M.issue A f l

end Sheet

namespace Sheet

theorem old_eq (M : Sheet α) (t : h.q < q) (b : Inside A q x) :
    M.old A x h = M.old A q h := by rw [old,old,cover_same t b]

theorem nominal_eq (M : Sheet α) (z : Loc A i h) (t : i < q) (b : Inside A q x) :
    M.nominal A x i h = M.nominal A q i h := by
  simp only [nominal,old_eq M (z.root.trans_lt t) b]

theorem old_limit (c : M.Accepted A) (x : ℕ) (h : Addr) :
    (ofLex (M.old A x h)).2 ≤ M.name h.q := by
  rw [old]
  cases e : cover A h.q x with
  | none => exact bot_le
  | some f =>
    simp only [issue]
    cases w : main A f h with
    | none => exact bot_le
    | some g =>
      change (if Continued A f g ∨ M.plus f then M.name h.q else M.packet f) ≤ _
      split
      · exact le_rfl
      next n => exact c (cover_some.mp e).1 w (fun a => n (.inl a)) (fun a => n (.inr a))

theorem nominal_early (c : M.Accepted A) (z : Loc A i h) (t : i < q) (x : ℕ) :
    ¬ hit (M.name q) (M.nominal A x i h) := by
  rw [nominal];split
  · exact ((old_limit c x h).trans_lt (M.mono (z.root.trans_lt t))).not_ge
  exact (M.pos q).not_ge

theorem settle_le (c : M.Siblings A) (x : ℕ) (h : Addr) : M.settleLow A x h ≤ M.old A x h := by
  rw [settleLow,old]
  cases e : cover A h.q x with
  | none => exact le_rfl
  | some f =>
    simp only
    split
    · exact le_rfl
    obtain ⟨d,u⟩ := cover_some.mp e
    split
    next a => exact c d a (u.elim (fun y => by omega) (fun z => z.left.trans (Nat.lt_succ_self _)))
    exact pure_min _

theorem settle_live (M : Sheet α) (t : h.q < q) (b : Inside A q x) (k : Inside A q (x+1)) :
    M.settleLow A x h = M.old A q h := by
  rw [settleLow,old,cover_same t b]
  cases e : cover A h.q q with
  | none => rfl
  | some f =>
    have y := Inside.trans (cover_some.mp e).2 k
    simp only [if_pos (Or.inr y : f = x ∨ Inside A f (x+1))]

end Sheet
end
end R5Z.Fee
