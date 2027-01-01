import R5ZFeeTipOwed
/-! 调低有效次或跨私段接到低孩子时，两者的次行链逐字相同。全部公开实费用同一份外名表。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {x q d i j r f m : ℕ} {A : Table}
    {H h g l b : Addr} {M : Sheet α} {C : Cash α} {use : α → ℕ → Prop}
local notation "R" => book A M C

theorem Pieces.Issuer.second (k : Pieces.Issuer A x m h) (s : Anchors A) (o : A.Ordered)
    (z : A publicRow 2 x) : Pays (col A x) secondRow m :=
  ⟨(s.supplied o z k.last.paid.1 (s.positive o k.last.paid.1 k.positive).1).1,
    fun ⦃_⦄ y => k.direct.2 ⟨_,y⟩⟩

theorem Pieces.Issuer.same_path (k : Pieces.Issuer A x m h) (s : Anchors A) (o : A.Ordered)
    (z : A publicRow 2 x) (t : Direct A x j) (w : SlotMax A j x ground)
    (v : A g m j) (p : secondRow < g) : A publicRow 2 j ∧ pathOf A j = pathOf A x := by
  have a := s.peer o z k.last.paid.1 v (s.positive o k.last.paid.1 k.positive).1 p
  have q : Pays (col A j) secondRow m :=
    ⟨(s.supplied o a v p).1,fun ⦃_⦄ y => k.shared t w y first_lt⟩
  exact ⟨a,(s.chain o a q).2.trans (s.chain o z (k.second s o z)).2.symm⟩

namespace LocalNames
variable (a0 : LocalNames A M use) (s : Anchors A) (o : A.Ordered)
include a0 s o

theorem posted_row (z : A publicRow 2 x) {a : Row} (v : a ∈ rows A x) (p : secondRow < a.1)
     : ∀ t ∈ posted M A x a, LetterNames A M use x t := by
  have u := (s.supplied o z (Table.root (mem_rows.mp v).1) p).2
  rw [posted]
  split
  · split
    · intro _ e;obtain rfl := List.mem_singleton.mp e;exact a0.settled u
    simp
  intro _ e;obtain rfl := List.mem_singleton.mp e;exact a0.nominal u

theorem private_bill (z : A publicRow 2 x) (t : secondRow ≤ b) :
    AllNames A M use x (privateBill R A x b l) := by
  intro v y
  obtain ⟨a,w,k⟩ := List.mem_flatMap.mp (reduced_mem y)
  obtain ⟨h,p⟩ := List.mem_filter.mp w
  obtain ⟨u,e,rfl⟩ := List.mem_map.mp k
  exact a0.posted_row s o z h (t.trans_lt (of_decide_eq_true p).1) u e

theorem public_names (c : M.Siblings A) (cap : Admissible A M C)
    (z : A publicRow 2 x) (t : secondRow ≤ b) (stop : ℕ → ℕ) :
    AllNames A M use x (published R A stop b x) := by
  have base := a0.later (ok:=(b < ·)) s o c cap z (fun ⦃_ _⦄ a e => a.trans_le e)
    (fun ⦃_⦄ a => t.trans_lt a)
  rw [published]
  cases e : principal A x with
  | none => exact base
  | some p =>
    obtain ⟨m,H⟩ := p
    have k := principal_iff.mp e
    dsimp only
    split
    · split
      next l =>
        obtain ⟨g,v,_,w,_⟩ := l.2
        have a := (s.positive o v.bit w).1
        obtain ⟨pub,names⟩ := k.same_path s o z
          ⟨⟨_,l.1.bit⟩,fun ⦃_⦄ y => Nat.lt_succ_iff.mp y.left⟩ l.1 v.bit a
        have y := a0.later (ok:=(b < ·)) s o c cap pub (fun ⦃_ _⦄ a e => a.trans_le e)
          (fun ⦃_⦄ a => t.trans_lt a)
        exact y.change (fun ⦃_⦄ u => names ▸ u)
      exact base
    rw [privatePay]
    apply AllNames.add (a0.private_bill s o z t)
    split
    next l =>
      have a := s.group o k.last.paid.1 k.positive
      obtain ⟨pub,names⟩ := k.same_path s o z l.1 l.2.1 l.2.2.bit a
      have y := a0.later (ok:=(low H m < ·)) s o c cap pub (fun ⦃_ _⦄ a e => a.trans_le e)
        (fun ⦃_⦄ e => a.trans e)
      exact y.change (fun ⦃_⦄ u => names ▸ u)
    intro _ y;contradiction
end LocalNames
end
end R5Z.Fee
