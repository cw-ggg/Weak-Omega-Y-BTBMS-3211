import R5ZStableEntryYEvents
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableEntryY
open R5Z R5Z.OY R5Z.Fee R5Z.Failure R5Z.Outer
open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics
variable {s : Expr} {i j x : ℕ} {g h : Addr}

/-- 越过词尾的列按空列处理，供向后检查。 -/
def cell (w : Letter.Word) (x i : ℕ) : Option Addr :=
  if x < w.length then CrownThin.cell (CrownThin.input w) x i else none

theorem slot (s : Expr) (x i : ℕ) : Letter.Slot (code s) i x (cell s.val x i) := by
  rw [cell];split
  next l => exact CrownThin.cell_slot l i
  next l => exact fun _ t => l ((Table.bound t).trans_eq (code_n _))

theorem cell_iff : cell s.val x i = some h ↔ SlotMax (code s) x i h := by
  constructor
  · intro e
    have a := slot s x i;rw [e] at a
    exact ⟨a.1,fun ⦃g⦄ t => a.2 g t⟩
  intro a;exact Letter.slot_unique (slot s x i) ⟨a.bit,fun _ t => a.high t⟩

theorem touch_iff : (cell s.val x i).isSome = true ↔ (code s).BelowCol i x := by
  cases e : cell s.val x i with
  | some h => exact iff_of_true rfl (touch (cell_iff.mp e).bit)
  | none =>
    have b := slot s x i;rw [e] at b
    exact iff_of_false (by decide) (fun ⟨h,t⟩ => b h t)

def lowerThan (w : Letter.Word) (x i : ℕ) (h : Addr) :=
  (List.range x).all fun j => decide (i < j → ∀ g ∈ cell w x j, g < h)

def pick (w : Letter.Word) (x i : ℕ) : Option Item := do
  let h ← cell w x i
  if lowerThan w x i h then some (Outer.entry i h) else none

def symbol (w : Letter.Word) (x : ℕ) : Symbol :=
  (List.range x).reverse.filterMap (pick w x)

theorem pick_iff {w : Letter.Word} {t : Item} : pick w x i = some t ↔
    ∃ h, cell w x i = some h ∧ lowerThan w x i h ∧ Outer.entry i h = t := by
  rw [pick,Option.bind_eq_bind,Option.bind_eq_some_iff]
  refine exists_congr fun h => and_congr_right' ?_
  split <;> simp_all

theorem later_iff : lowerThan s.val x i h = true ↔
    ∀ ⦃j g⦄, i < j → (code s) g j x → g < h := by
  simp only [lowerThan,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro k j g l v
    obtain ⟨u,e⟩ := Option.isSome_iff_exists.mp (touch_iff.mpr (touch v))
    exact ((cell_iff.mp e).high v).trans_lt (k j (Table.lt v) l u e)
  intro k j _ l g e;exact k l (cell_iff.mp e).bit

theorem symbol_eq (s : Expr) (x : ℕ) : symbol s.val x = records (code s) x := by
  apply List.Pairwise.eq_of_mem_iff _ (sorted _ _)
  · intro t
    rw [symbol,List.mem_filterMap,has]
    constructor
    · rintro ⟨i,_,q⟩
      obtain ⟨h,v,k,rfl⟩ := pick_iff.mp q
      have a := cell_iff.mp v
      exact ⟨a.bit,fun ⦃_⦄ y => a.high y,later_iff.mp k⟩
    intro p
    exact ⟨_,List.mem_reverse.mpr (List.mem_range.mpr (Table.lt p.bit)),
      pick_iff.mpr ⟨_,cell_iff.mpr ⟨p.bit,fun ⦃_⦄ y => p.top y⟩,later_iff.mpr p.later,rfl⟩⟩
  rw [symbol,List.pairwise_filterMap,List.pairwise_reverse]
  apply List.pairwise_lt_range.imp
  intro i j l a m b n
  obtain ⟨_,_,_,rfl⟩ := pick_iff.mp m
  obtain ⟨_,_,_,rfl⟩ := pick_iff.mp n
  exact Prod.Lex.lt_iff.mpr (.inl l)

/-- 从真实整数取严格记录，以 ystop 跳过整棵副列。 -/
def copies (w : Letter.Word) (b : Symbol) (fuel start : ℕ) : List (ℕ × ℕ) × ℕ :=
  Nat.rec (motive := fun _ => ℕ → List (ℕ × ℕ) × ℕ) (fun i => ([],i))
    (fun _ next i => if symbol w i = b then
      let j := ystop w i
      let p := next j
      ((i,j)::p.1,p.2) else ([],i)) fuel start

theorem copies_eq {b : Symbol} {L : List (ℕ × ℕ)} {n : ℕ}
    (r : Replicas (code s) b i L j) (a : len s ≤ i + n) : copies s.val b n i = (L,j) := by
  induction r generalizing n with
  | nil z =>
    cases n with
    | zero => rfl
    | succ => simp only [copies,symbol_eq,if_neg z]
  | @cons x y z L g _ ih =>
    have l := g.nonempty
    have k := g.bound;rw [code_n] at k
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have v := ystop_range (l.trans_le k)
    rw [g.starts] at v
    have e := v.unique g
    change (if symbol s.val x = b then
      let p := copies s.val b n (ystop s.val x)
      ((x,ystop s.val x)::p.1,p.2) else ([],x)) = _
    rw [symbol_eq,if_pos g.starts,e,ih (by omega : len s ≤ y+n)]

end R5ZStableEntryY
