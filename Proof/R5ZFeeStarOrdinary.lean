import R5ZFeeStarAdvance
/-! 普通末高由后向前结算。给出确定的预支表，不假定三份输入已经对齐。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
open Classical
variable {A B : Table} {x q d i n j : ℕ} {g h H : Addr}
  {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
  {R : Receipts α} {T : Receipts β} {f : α → β} {read : β → List ℕ}
local notation "μ" => push q d

theorem Pricing.inputs (p : Pricing A B q d g R T f read) {gate gate' : ℕ → Addr}
    (left : Ordinary R A q gate) (right : Ordinary T B (q+d) gate')
    (moveGate : ∀ x, q < x → x ≤ q+d → gate' (x+d) = (gate x).map (μ))
    (m : x ∈ sites A q A.n) : Inputs A B q d x g R T f read := by
  have e := p.width
  have u : B.n = A.n+d := by rw [p.width',e];omega
  have s := p.copy.slide
  rw [← e] at s
  have copies := (body_copy s rfl u).2
  suffices ∀ n, q+d ≤ x+n → Inputs A B q d x g R T f read from this (q+d) (by omega)
  intro n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    intro bound
    have c := copies _ m
    have lo := c.root.left
    have lt := (mem_sites.mp m).1
    have l : x ≤ q+d := by omega
    refine ⟨fun ⦃_ _ _ _ _⦄ => p.current c l,?_,?_,?_⟩
    · intro b y z _
      have v := (mem_rows.mp y).1
      exact p.localFee.old_price p.copy c l (Table.pos v) (Table.valid v) z
    · intro i H y z
      exact p.localFee.settle p.copy e p.width' c l (Table.pos y.paid.1) (Table.valid y.paid.1) z
    intro i H y z
    have a' := p.localFee.names x
    rw [push_right lo.le] at a'
    refine ⟨a',?_⟩
    have y' := (peak_iff c).mpr y
    rw [left c.root y z,right c.moved y' (by rw [Addr.deg_map];exact z),moveGate _ lo l]
    apply p.next_eq c l
    intro a
    have v := Table.bound a
    have m' : x+1 ∈ sites A q A.n := mem_sites.mpr ⟨v,c.root.trans ⟨_,a⟩⟩
    exact (ih (n-1) (by omega) m' (by omega)).receipt p.localFee.rename p.copy
      (copies _ m') (by omega) p.accept p.order

theorem Pricing.charges (p : Pricing A B q d g R T f read) {gate gate' : ℕ → Addr}
    (left : Ordinary R A q gate) (right : Ordinary T B (q+d) gate')
    (moveGate : ∀ x, q < x → x ≤ q+d → gate' (x+d) = (gate x).map (μ)) :
    charged T B (q+d) = (charged R A q).map (List.map (shift q d f)) :=
  charged_eq p.copy p.width p.width' p.localFee.rename p.accept p.order
    (fun _ => p.inputs left right moveGate)

theorem total_at (M : Sheet α) (A : Table) (x : ℕ) (a b : ℕ → Addr → Advance α)
    (k : a x = b x) : total ⟨M,a⟩ A x = total ⟨M,b⟩ A x := by
  unfold total
  suffices ∀ L ok, Receipts.paid ⟨M,a⟩ A x ok L = Receipts.paid ⟨M,b⟩ A x ok L from this _ _
  intro L
  induction L with
  | nil => intro; rfl
  | cons i L ih => intro ok;rw [Receipts.paid,Receipts.paid];simp only [Receipts.final,Receipts.owed,k,ih]

def byDepth (M : Sheet α) (A : Table) (gate : ℕ → Addr) : ℕ → ℕ → Advance α :=
  Nat.rec (motive:=fun _ => ℕ → Advance α) (fun _ => ⟨[],[],[]⟩)
    (fun _ next x => advance ⟨M,fun j _ => next j⟩ A x (gate x))

def fill (M : Sheet α) (A : Table) (gate : ℕ → Addr) (x : ℕ) : Advance α :=
  byDepth M A gate (A.n - x) x

def prepare (M : Sheet α) (A : Table) (gate : ℕ → Addr) : Receipts α :=
  ⟨M,fun x _ => fill M A gate x⟩

theorem prepared (M : Sheet α) (A : Table) (gate : ℕ → Addr) (q : ℕ) :
    Ordinary (prepare M A gate) A q gate := by
  intro x i H _ p _
  have l := Table.bound p.paid.1
  let a := byDepth M A gate (A.n - (x+1))
  have e := total_at M A (x+1) (fun j _ => a j) (fun j _ => fill M A gate j) rfl
  change byDepth M A gate (A.n-x) x = _
  rw [show A.n-x=A.n-(x+1)+1 by omega]
  change advance ⟨M,fun j _ => a j⟩ A x (gate x) = _
  simp only [advance,prepare,e,prior]
end R5Z.Failure.FeeStar
