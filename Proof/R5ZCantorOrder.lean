import R5ZCantorCross
/-! Strict part of Expr::compare. Singleton leaves are compared as powers
against other terms. A non-leaf cannot be a singleton copy of that same leaf. -/
set_option autoImplicit false
namespace R5Z.Cantor
open Form
open Ordinal hiding zero
open scoped Ordinal
variable {α : Type} {r : α → Ordinal.{0}} {e t a b : Form α}

theorem depth_pos (e : Form α) : 0 < depth e := by
  cases e <;> exact Nat.succ_pos _

theorem dominated (h : Normal r (more e t)) (l : val r e < val r a) :
    val r (more e t) < ω ^ val r a := by
  apply h.under
  cases h with
  | add _ _ b _ =>
    intro u p
    exact (List.mem_cons.mp p).elim (fun z => z.symm ▸ l) (fun m => (b _ m).trans_lt l)

theorem compare_head (p : Normal r (more e t)) (q : Normal r (more a b)) :
    val r (more e t) < val r (more a b) ↔
    val r e < val r a ∨ (¬ val r a < val r e ∧ val r t < val r b) := by
  rcases lt_trichotomy (val r e) (val r a) with lt|eq|gt
  · exact iff_of_true ((dominated p lt).trans_le le_self_add) (.inl lt)
  · simp only [val_more,eq,lt_self_iff_false,not_false_eq_true,true_and,false_or,add_lt_add_iff_left]
  · exact iff_of_false ((dominated q gt).trans_le le_self_add).not_gt
      (fun h => h.elim gt.not_gt (fun j => j.1 gt))

theorem compare_leaf {x : α} (p : Normal r (more e t)) (q : ω ^ r x = r x) :
    val r (more e t) < r x ↔ val r e < r x := by
  exact ⟨p.smaller.1.trans,fun h => (dominated (a:=atom x) p h).trans_eq q⟩

theorem compare_single {x : α} (p : Normal r (more e t)) (q : ω ^ r x = r x) :
    r x < val r (more e t) ↔ ¬ val r e < r x := by
  rw [← compare_leaf p q, not_lt]
  refine ⟨le_of_lt,fun h => lt_of_le_of_ne h (fun eq => ?_)⟩
  exact (p.rise (by simp)).ne' (by rw [← eq,q])

def compareStep (lt : α → α → Bool) (recall : Form α → Form α → Bool) : Form α → Form α → Bool
  | zero, zero => false
  | zero, _ => true
  | _, zero => false
  | atom x, atom y => lt x y
  | more e _, atom y => recall e (atom y)
  | atom x, more e _ => !(recall e (atom x))
  | more e t, more a b => recall e a || (!recall a e && recall t b)

def compareAt (lt : α → α → Bool) : ℕ → Form α → Form α → Bool :=
  Nat.rec (motive:=fun _ => Form α → Form α → Bool) (fun _ _ => false) (fun _ => compareStep lt)

def before (lt : α → α → Bool) (x y : Sized α) :=
  compareAt lt (max x.budget y.budget) x.term y.term

def Accurate (r : α → Ordinal.{0}) (lt : α → α → Bool) := ∀ x y,
  ω ^ r x = r x → ω ^ r y = r y → (lt x y = true ↔ r x < r y)

variable {lt : α → α → Bool}

theorem compare_exact (l : Accurate r lt) (n : ℕ) (p : Normal r a) (q : Normal r b)
    (x : depth a ≤ n) (y : depth b ≤ n) :
    compareAt lt n a b = true ↔ val r a < val r b := by
  induction n generalizing a b with
  | zero => exact ((depth_pos a).not_ge x).elim
  | succ n ih =>
    change compareStep lt (compareAt lt n) a b = true ↔ _
    cases p with
    | empty =>
      cases b with
      | zero => simp [compareStep]
      | atom | more => exact iff_of_true rfl (q.positive (by simp))
    | @leaf z f =>
      cases q with
      | empty => simp [compareStep]
      | leaf g => exact l _ _ f g
      | @add e t h k j u =>
        change max (depth e) (depth t) + 1 ≤ n+1 at y
        have z0 := depth_pos e
        have z1 : depth (atom z) ≤ n := (show 1 ≤ n by omega)
        rw [compareStep,Bool.not_eq_true',← Bool.not_eq_true,ih h (.leaf f) (by omega) z1]
        exact (compare_single (.add h k j u) f).symm
    | @add e t h k j u =>
      change max (depth e) (depth t) + 1 ≤ n+1 at x
      cases q with
      | empty => simp [compareStep]
      | @leaf z f =>
        have z0 := depth_pos e
        have z1 : depth (atom z) ≤ n := (show 1 ≤ n by omega)
        exact (ih h (.leaf f) (by omega) z1).trans (compare_leaf (.add h k j u) f).symm
      | @add a b m s g f =>
        change max (depth a) (depth b) + 1 ≤ n+1 at y
        rw [compareStep,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
          ih h m (by omega) (by omega),ih m h (by omega) (by omega),ih k s (by omega) (by omega)]
        exact (compare_head (.add h k j u) (.add m s g f)).symm

theorem before_iff (l : Accurate r lt) {x y : Sized α} (p : Normal r x.term) (q : Normal r y.term) :
    before lt x y = true ↔ val r x.term < val r y.term :=
  compare_exact l _ p q (x.bound.trans (le_max_left _ _)) (y.bound.trans (le_max_right _ _))

open BTBMS (Forest)

def Ylt (x y : List ℕ) : Bool := decide (x < y)
def Blt (x y : Forest) : Bool := decide (x < y)

theorem ylt : Accurate Y.score Ylt := by
  intro x y a b
  obtain ⟨p,rfl,_⟩ := Y.fixed a
  obtain ⟨q,rfl,_⟩ := Y.fixed b
  rw [Ylt,decide_eq_true_eq,Y.read,Y.read]
  exact (R5Global.less p q).symm

theorem blt : Accurate B.score Blt := by
  intro x y a b
  obtain ⟨p,rfl,_⟩ := B.fixed a
  obtain ⟨q,rfl,_⟩ := B.fixed b
  rw [Blt,decide_eq_true_eq,B.read,B.read]
  exact (R5TriProbe.compare p q).symm

theorem read_before (x y : R5WReselectReview.Cut) :
    before Blt (BT.cnf x.val.val) (BT.cnf y.val.val) = true ↔ x.val.val < y.val.val := by
  rw [before_iff blt (BT.read x).1 (BT.read y).1,(BT.read x).2,(BT.read y).2,R5TriProbe.compare]

end R5Z.Cantor
