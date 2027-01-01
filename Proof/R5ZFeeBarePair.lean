import R5ZFeeBare
/-! 先收两笔的实串与裸费以前的累计。两次付款父允许相同，后续大额允许吸收裸费。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee
open OY OY.Physical OY.Projection OmegaY.Normalization.Scale Failure Failure.FeeStar
noncomputable section
variable {α : Type} [LinearOrder α] {D T : List (Token α)} {a c : α} {r i q : ℕ} {W : List α}

def withBare (a c : α) (W : List α) := credit [a] (credit [c] W)

structure BarePair (a c : α) (r i : ℕ) (T D : List (Token α)) : Prop where
  eq : T = credit [tag r a] (credit [tag i c] D)
  time : i ≤ r
  after : ∀ t ∈ D, (ofLex t).1 ≤ i

namespace BarePair
variable (k : BarePair a c r i T D)
include k

theorem upper : ∀ t ∈ credit [tag i c] D, (ofLex t).1 ≤ r := by
  intro t w
  rcases credit_mem w with p|p
  · obtain rfl := List.mem_singleton.mp p;exact k.time
  exact (k.after t p).trans k.time

theorem whole : amount T = withBare a c (amount D) := by
  rw [k.eq,amount_one k.upper,amount_one k.after];rfl

theorem query (W : List α) : scan (withBare a c W) [] T = scan W [] D := by
  rw [k.eq,withBare,scan_one k.upper,scan_one k.after]

theorem early (l : q ≤ i) : earlier q T = earlier q D := by
  rw [k.eq,earlier_one (l.trans k.time),earlier_one l]

theorem late (l : q ≤ i) (d : OY.Desc D) : amount (later q T) = withBare a c (amount (later q D)) := by
  have dc := credit_desc (show OY.Desc [tag i c] by simp [OY.Desc]) d
  rw [k.eq,later_one (l.trans k.time) dc,amount_one (later_bound k.upper),later_one l d,
    amount_one (later_bound k.after)];rfl
end BarePair

theorem bare_strict (a c : α) : StrictMono (withBare a c) :=
  (credit_strict [a]).comp (credit_strict [c])

variable [OrderBot α] {A : Table} {x m : ℕ} {H : Addr} {M : Sheet α} {C : Cash α}
local notation "booked" => book A M C

def aboveBare (R : Receipts α) (A : Table) (x : ℕ) := laterCharge R A x (secondRow < ·)

theorem above_sorted (t : Retained booked A) : OY.Desc (aboveBare booked A x) :=
  later_desc (fun ⦃_ _⦄ h e => h.trans_le e) t

theorem bare_bill (R : Receipts α) (p : LastPaid A x m H) (u : secondRow < H)
    (e : rows A x = (ground,r) :: (secondRow,i) :: (rows A x).filter (overRow secondRow)) :
    total R A x = credit [tag r (R.old A x ground)] (credit [tag i (R.old A x secondRow)] (aboveBare R A x)) := by
  have a : ¬ LastPaid A x r ground := fun j => (first_lt.trans u).not_ge (j.high p.paid.1)
  have b : ¬ LastPaid A x i secondRow := fun j => u.not_ge (j.high p.paid.1)
  have one : tagged (posted R.toSheet A x) (ground,r) = [tag r (R.old A x ground)] := by
    simp only [tagged,posted,if_neg a];rfl
  have two : tagged (posted R.toSheet A x) (secondRow,i) = [tag i (R.old A x secondRow)] := by
    simp only [tagged,posted,if_neg b];rfl
  rw [total,paid_eq R p,column,native,e,List.flatMap_cons,List.flatMap_cons,one,two,
    List.singleton_append,List.singleton_append,reduce,reduce,credit_assoc (by simp [OY.Desc]),
    credit_assoc (by simp [OY.Desc]),aboveBare,more_paid R p u];rfl

theorem Anchors.bare (s : Anchors A) (o : A.Ordered) (z : A publicRow 2 x) (k : M.Siblings A)
    (c : Admissible A M C) : ∃ r i, Pays (col A x) ground r ∧ Pays (col A x) secondRow i ∧
      BarePair (M.old A x ground) (M.old A x secondRow) r i (total booked A x) (aboveBare booked A x) := by
  obtain ⟨m,H,p,_⟩ := lastPaid z
  obtain ⟨r,i,e⟩ := s.two o z
  have v : Pays (col A x) ground r := mem_rows.mp (by rw [e];exact List.mem_cons_self)
  have y : Pays (col A x) secondRow i := mem_rows.mp (by rw [e];exact List.mem_cons_of_mem _ List.mem_cons_self)
  have bound := later_named (ok:=(secondRow < ·)) (q:=i+1) s o k c z (fun ⦃_ _⦄ l u => l.trans_le u)
    (fun ⦃_⦄ h => h) (fun ⦃_ _⦄ h b => Nat.lt_succ_iff.mpr (y.2 (s.supplied o z b h).1))
  exact ⟨r,i,v,y,bare_bill booked p (public_lt.trans_le (p.high z)) e,
    payer_antitone (A.fits x) v y first_lt.le,fun t w => Nat.lt_succ_iff.mp (bound t w).1⟩
end
end R5Z.Fee
