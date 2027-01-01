import R5ZFeeStarOpen
/-! 由已付前账和紧后实子的归约首段生成普通末高的三份预支输入。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
open Classical
variable {A B : Table} {x q d i n j t k : ℕ} {g h H P G : Addr} {a b : Row}
  {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
  {R : Receipts α} {T : Receipts β} {f : α → β} {read : β → List ℕ}
local notation "μ" => push q d

def firstBlock (x : ℕ) (L : List (Slot α)) : List (Letter α) × List (Slot α) :=
  let own := fun a : Slot α => decide ((ofLex a).1 = x)
  ((L.takeWhile own).map fun a => (ofLex a).2,L.dropWhile own)

omit [OrderBot α] [OrderBot β] [LinearOrder α] [LinearOrder β] in
theorem firstBlock_map (f : α → β) (x : ℕ) (L : List (Slot α)) :
    firstBlock (μ x) (L.map (shift q d f)) =
      ((firstBlock x L).1.map (letter f),(firstBlock x L).2.map (shift q d f)) := by
  have e : (fun a : Slot β => decide ((ofLex a).1 = μ x)) ∘ shift q d f =
      fun a => decide ((ofLex a).1 = x) := by
    funext a
    simp [shift,mark,(pushMono q d).injective.eq_iff]
  rw [firstBlock,firstBlock]
  simp only [List.takeWhile_map,List.dropWhile_map,e,List.map_map];rfl

def prior (R : Receipts α) (A : Table) (x : ℕ) :=
  account (posted R.toSheet A x) (fun _ => id) (rows A x)

def advance (R : Receipts α) (A : Table) (x : ℕ) (gate : Addr) : Advance α :=
  let C := if A gate x (x+1) then total R A (x+1) else []
  let r := firstBlock x C
  ⟨prior R A x,r.1,r.2⟩

/-- §7.3 普通末高分支的单侧输入规范。门地址可按根指定。 -/
def Ordinary (R : Receipts α) (A : Table) (q : ℕ) (gate : ℕ → Addr) :=
  ∀ ⦃x i H⦄, A.BelowCol q x → LastPaid A x i H → 0 < H.deg →
    R.atRow x H = advance R A x (gate x)

structure Pricing (A B : Table) (q d : ℕ) (g : Addr) (R : Receipts α) (T : Receipts β)
    (f : α → β) (read : β → List ℕ) : Prop where
  copy : Window A B q d g
  width : A.n = q+d+1
  width' : B.n = q+d+d+1
  localFee : Sources R.toSheet T.toSheet f A q d
  accept : T.Accepted B
  order : Monotone read
  current : ∀ ⦃x a b P G t⦄, CopyAt A B q d x → x ≤ q+d → GroupAt A B x q d a b P G →
    g = P.tip q t → Current read B q d t T.name (posted T.toSheet B (x+d)) P G a.2 (move q d b)

namespace Pricing
variable (p : Pricing A B q d g R T f read)
include p

theorem aligned (c : CopyAt A B q d x) (l : x ≤ q+d) :
    Aligned A x q d (posted R.toSheet A x) (posted T.toSheet B (x+d)) f := by
  intro b u
  have a := (mem_rows.mp u).1
  have v := Table.pos a
  have k := Table.valid a
  unfold move
  by_cases e : LastPaid A x b.2 b.1
  · rw [posted,if_pos ((peak_iff c).mpr e),posted,if_pos e]
    by_cases z : b.1.deg = 0
    · simp [z,p.localFee.settle p.copy p.width p.width' c l v k z,reduce]
    simp [z,reduce]
  rw [posted,if_neg (mt (peak_iff c).mp e),posted,if_neg e]
  by_cases z : b.1.deg = 0
  · simp [Sheet.nominal,z,p.localFee.old_price p.copy c l v k z,reduce]
  simp [Sheet.nominal,z,p.localFee.rename.pure,reduce]

theorem prior_eq (c : CopyAt A B q d x) (l : x ≤ q+d) :
    prior T B (x+d) = (prior R A x).map (letter f) := by
  have r := sheet_rates p.copy c l p.accept p.order (fun ⦃_ _ _ _ _⦄ => p.current c l)
  have e := r.amount p.copy c l (p.aligned c l) p.localFee.rename.strict (p:=fun _ => true)
    (by intro _ _ _ _ _;rfl)
  simpa only [Function.comp_def,List.filter_true,prior] using e

theorem next_bit (u : q < x) (l : x ≤ q+d) (h : Addr) :
    B (h.map (μ)) (x+d) (x+d+1) ↔ A h x (x+1) := by
  rcases l.eq_or_lt with rfl|t
  · exact iff_of_false (fun a => no_next p.width' _ ⟨_,a⟩) (fun a => no_next p.width _ ⟨_,a⟩)
  rw [show x+d+1=x+1+d by omega,← push_right u.le,← push_right (by omega : q ≤ x+1)]
  exact ⟨p.copy.slide.reflect (by omega),p.copy.slide.carry (by omega)⟩

theorem next_eq (c : CopyAt A B q d x) (l : x ≤ q+d) (h : Addr)
    (ih : A h x (x+1) → total T B (x+1+d) = (total R A (x+1)).map (shift q d f)) :
    advance T B (x+d) (h.map (μ)) = data q d f (advance R A x h) := by
  have k := p.next_bit c.root.left l h
  have eq : (if B (h.map (μ)) (x+d) (x+d+1) then total T B (x+d+1) else []) =
      (if A h x (x+1) then total R A (x+1) else []).map (shift q d f) := by
    by_cases a : A h x (x+1)
    · rw [if_pos (k.mpr a),if_pos a,show x+d+1=x+1+d by omega,ih a]
    rw [if_neg (mt k.mp a),if_neg a];rfl
  have e := firstBlock_map (q:=q) (d:=d) f x
  rw [push_right c.root.left.le] at e
  simp only [advance,eq,e,data,p.prior_eq c l]
end Pricing
end R5Z.Failure.FeeStar
