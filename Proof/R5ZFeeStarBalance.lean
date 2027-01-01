import R5ZFeeStarTariff
/-! 在旧地址的像上读完为止，归约的前账、付款父段和无父累计一起移号。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection OmegaY.Normalization.Scale
open OneY.Normalization (push)
variable {A B : Table} {x q d : ℕ} {h : Addr}
variable {α β γ δ : Type} [LinearOrder α] [LinearOrder β] [OrderBot β]
  [LinearOrder γ] [LinearOrder δ] {S : Ledger α} {T : Ledger β} {N : ℕ → β}
  {read : β → List ℕ} {f : α → β}

/-- 允许同一旧行内部有不同的冗余付款。 -/
def Aligned (A : Table) (x q d : ℕ) (S : Ledger α) (T : Ledger β) (f : α → β) : Prop :=
  ∀ b ∈ rows A x, reduce (T (move q d b)) = (reduce (S b)).map (letter f)

/-- 可观测的切口要包含已读新行的低位像。同父整段及像地址闭前缀均可。 -/
def Closed (q d : ℕ) (p : Row → Bool) : Prop :=
  ∀ ⦃a b : Row⦄, Round (push q d) a.1 b.1 → a.2 = push q d b.2 → p a = true →
    p (move q d b) = true

def through (t : Addr) (a : Row) := decide (a.1 ≤ t)

theorem through_closed {t : Addr} (v : t.Valid) : Closed q d (through (t.map (push q d))) := by
  intro a b r _ e
  exact decide_eq_true ((shiftMono q d).monotone ((r.iff_le (pushMono q d) v).mp (of_decide_eq_true e)))

theorem parent_closed (p : ℕ → Bool) : Closed q d (fun a => p a.2) := by
  intro a b _ e v
  change p a.2 = true at v
  rw [e] at v; exact v

def account (T : Ledger β) (tag : ℕ → Letter β → δ) (L : List Row) :=
  reduce (L.flatMap fun a => (T a).map (tag a.2))

namespace Rates
variable (r : Rates A B q d x h T N read) (w : Window A B q d h) (c : CopyAt A B q d x)
    (l : x ≤ q+d)
include r w c l

/-- 归约后可按源表行序计价。未假定任何像行的新旧费用相符。 -/
theorem erase {p : Row → Bool} (z : Closed q d p)
    {tag : ℕ → Letter β → δ} (s : ∀ i, StrictMono (tag i)) :
    account T tag ((rows B (x+d)).filter p) =
    account T tag (((rows A x).map (move q d)).filter p) := by
  have e := filter_reduce ((rows_asc B (x+d)).filter p)
    (fun a => (T a).map (tag a.2)) (old A x q d) (by
      intro a m b u t
      obtain ⟨a',y⟩ := List.mem_filter.mp m
      obtain ⟨j,P,G,v⟩ := group_at w.slide w.anchored (Nat.lt_succ_of_le l) c a' b
      obtain ⟨k,g,rfl⟩ := List.mem_map.mp t
      obtain ⟨t,f,a''⟩ := r.smaller v w l b k g
      have m' : a.1 ≤ G := v.kind.elim (fun e => e.le) (fun e => e.1.le)
      refine ⟨move q d j,List.mem_filter.mpr ⟨moved_mem c v.src,z v.rounded v.payer y⟩,
        m'.trans_lt v.bound,tag (push q d j.2) t,List.mem_map_of_mem f,?_⟩
      rw [v.payer]; exact s _ a'')
  unfold account
  rw [e,← images c,List.filter_filter,List.filter_filter]
  simp only [Bool.and_comm]

omit [OrderBot β] r w c l in
theorem copy_blocks {f : α → β} (u : Aligned A x q d S T f)
    {i : ℕ → Letter α → γ} {j : ℕ → Letter β → δ} {g : γ → δ}
    (si : ∀ n, StrictMono (i n)) (sj : ∀ n, StrictMono (j n)) (sg : StrictMono g)
    (pair : ∀ n a, j (push q d n) (letter f a) = g (i n a))
    (L : List Row) (b : ∀ a ∈ L, a ∈ rows A x) :
    account T j (L.map (move q d)) = (account S i L).map g := by
  unfold account
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,reduce_split,reduce_split,
      ih (fun _ e => b _ (List.mem_cons_of_mem _ e)),← map_credit sg,
      map_reduce (sj _),map_reduce (si _),u a (b _ List.mem_cons_self),List.map_map,List.map_map]
    congr 1
    exact List.map_congr_left fun _ _ => pair _ _

theorem marked (u : Aligned A x q d S T f) (sf : StrictMono f)
    {p : Row → Bool} (z : Closed q d p) :
    account T mark ((rows B (x+d)).filter p) =
    (account S mark ((rows A x).filter (p ∘ move q d))).map (shift q d f) := by
  rw [r.erase w c l z mark_strict,List.filter_map]
  exact copy_blocks u mark_strict mark_strict (shift_strict q d sf) (fun _ _ => rfl) _
    (fun _ e => (List.mem_filter.mp e).1)

theorem amount (u : Aligned A x q d S T f) (sf : StrictMono f)
    {p : Row → Bool} (z : Closed q d p) :
    account T (fun _ => id) ((rows B (x+d)).filter p) =
    (account S (fun _ => id) ((rows A x).filter (p ∘ move q d))).map (letter f) := by
  rw [r.erase w c l z (fun _ => strictMono_id),List.filter_map]
  exact copy_blocks u (fun _ => strictMono_id) (fun _ => strictMono_id) (letter_strict sf)
    (fun _ _ => rfl) _ (fun _ e => (List.mem_filter.mp e).1)

theorem balance (u : Aligned A x q d S T f) (sf : StrictMono f) {t : Addr} (v : t.Valid) :
    let L := (rows A x).filter (through t)
    let R := (rows B (x+d)).filter (through (t.map (push q d)))
    account T mark R = (account S mark L).map (shift q d f) ∧
      account T (fun _ => id) R = (account S (fun _ => id) L).map (letter f) := by
  have eq : through (t.map (push q d)) ∘ move q d = through t := by
    funext a; simp [through,move,(shiftMono q d).le_iff_le]
  exact ⟨(r.marked w c l u sf (through_closed v)).trans (by rw [eq]),
    (r.amount w c l u sf (through_closed v)).trans (by rw [eq])⟩

end Rates

def column (A : Table) (x : ℕ) (S : Ledger α) : List (Slot α) :=
  reduce (Bill.raw (rate S (rows A x)) 0 (parents A x))

theorem Rates.column_eq (r : Rates A B q d x h T N read) (w : Window A B q d h)
    (c : CopyAt A B q d x) (l : x ≤ q+d) (u : Aligned A x q d S T f) (sf : StrictMono f) :
    column B (x+d) T = (column A x S).map (shift q d f) := by
  rw [column,column,native,native]
  have e := r.marked w c l u sf (p := fun _ => true) (by intro _ _ _ _ _;rfl)
  simp only [Function.comp_def,List.filter_true] at e
  exact e
end R5Z.Failure.FeeStar
