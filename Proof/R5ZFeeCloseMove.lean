import R5ZFeeLowCopy
/-! 星号片上按实际结算单移号。饱和主点只核归约后的后续两串。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {H h g b : Addr} {x q d j v m r n : ℕ}
    {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
    {R : Receipts α} {T : Receipts β} {f : α → β} {read : β → List ℕ}
    {C : Cash α} {D : Cash β}
local notation "μ" => push q d

/-- 饱和时才读同父续单及换父以后的带父实串。只问归约值，原单可以不同。 -/
def CashMoves (A : Table) (q d : ℕ) (plus : ℕ → Prop) (f : α → β) (C : Cash α) (D : Cash β) :=
  ∀ ⦃r g⦄, q < r → LastPaid A (r+1) r g → 0 < g.deg → plus (r+1) →
    reduce (D (r+d) (g.map (push q d))).same = (reduce (C r g).same).map (letter f) ∧
    reduce (D (r+d) (g.map (push q d))).older = (reduce (C r g).older).map (shift q d f)

theorem base_moved (p : Pricing A B q d h R T f read) (k : q < r) (l : r+1 ≤ q+d)
    (s : SlotMax A (r+1) r g) (t : 0 < g.deg) (z : ¬ Continued A (r+1) g) :
    reduce (freePrefix T.toSheet B (r+d) (g.map (μ))) =
      (reduce (freePrefix R.toSheet A r g)).map (letter f) ∧
    T.issue B (r+d+1) (low (g.map (μ)) (r+d)) = letter f (R.issue A (r+1) (low g r)) ∧
    (T.plus (r+d+1) ↔ R.plus (r+1)) := by
  have u := k.trans (Nat.lt_succ_self r)
  have c := p.copy.point p.width p.width' u l
  obtain ⟨b,a,e,w⟩ := low_paid s.bit t
  have v : Direct A (low g r).q (r+1) := e.symm ▸ (show Direct A r (r+1) from
    ⟨⟨_,s.bit⟩,fun ⦃_⦄ y => Nat.lt_succ_iff.mp y.left⟩)
  have loweq := low_move (q:=q) (d:=d) (Table.pos s.bit) r
  rw [push_right k.le] at loweq
  have y := (p.localFee.owner v (current_main s t) z (.inr u)).1
  rw [origin,if_pos u] at y
  rw [freePrefix,freePrefix,Nat.add_right_comm r d 1,loweq]
  exact ⟨early_move p c l s.bit a.le (Table.valid b) (by rw [e];exact k.ne'),
    p.localFee.late p.copy.slide (Nat.lt_succ_of_le l) v u (Table.pos b) w,y⟩

theorem close_moved (p : Pricing A B q d h R T f read) (k : q < r) (l : r+1 ≤ q+d)
    (s : SlotMax A (r+1) r g) (H : Addr) (cash : CashMoves A q d R.plus f C D)
    (ih : ∀ x, r < x → x ≤ q+d → Inputs A B q d x h R T f read) :
    let L := close C R A r H g
    let V := close D T B (r+d) (H.map (μ)) (g.map (μ))
    reduce V.same = (reduce L.same).map (letter f) ∧ V.older = L.older.map (shift q d f) := by
  have u := k.trans (Nat.lt_succ_self r)
  have c := p.copy.point p.width p.width' u l
  have b := p.copy.slide
  have l' := Nat.lt_succ_of_le l
  have eq := continues b l' u g
  rw [Nat.add_right_comm r 1 d] at eq
  have s' := slot_copy b l' k.le s
  rw [Nat.add_right_comm r 1 d] at s'
  dsimp only [close]
  by_cases z : Continued A (r+1) g
  · have e := same_parent p c l k.le
    have y := more_shift p (ih _ (Nat.lt_succ_self r) l) c l z
    rw [Nat.add_right_comm r 1 d] at e y
    rw [ongoing T.toSheet s' (eq.mpr z),ongoing R.toSheet s z] at e
    rw [if_pos z,if_pos (eq.mpr z)];exact ⟨e,y⟩
  rw [if_neg z,if_neg (mt eq.mp z),Addr.deg_map]
  have a : LastPaid A (r+1) r g := ⟨direct_paid s.bit,
    fun ⦃_ _⦄ v => le_of_not_gt (fun t => z ⟨_,_,t,v⟩)⟩
  rcases Nat.eq_zero_or_pos g.deg with t|t
  · have w := p.prior_eq c l
    rw [prior_at T ((peak_iff c).mpr a),prior_at R a,Addr.deg_map,if_pos t,if_pos t,
      Nat.add_right_comm r 1 d] at w
    rw [if_pos t,if_pos t]
    exact ⟨by rw [reduce_split,reduce_split];simpa only [reduce,credit_nil] using w,rfl⟩
  rw [if_neg t.ne',if_neg t.ne']
  obtain ⟨free,issue,sat⟩ := base_moved p k l s t z
  have sm := p.localFee.rename.strict
  have sl := letter_strict sm
  by_cases plus : R.plus (r+1)
  · obtain ⟨same,older⟩ := cash k a t plus
    rw [if_pos plus,if_pos (sat.mpr plus)]
    refine ⟨?_,older⟩
    dsimp only
    rw [reduce_split,reduce_split,free,reduce,reduce,issue,same,← map_credit sl,← map_credit sl];rfl
  rw [if_neg plus,if_neg (mt sat.mp plus)]
  dsimp only
  rw [reduce_split,reduce_split,free,issue,← map_credit sl,back_move p k ih,map_reduce (shift_strict _ _ sm)]
  simp only [reduce,credit_nil,List.map_cons,List.map_nil,and_self,eq_self]
end
end R5Z.Fee
