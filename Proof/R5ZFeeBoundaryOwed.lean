import R5ZFeeBoundaryPaid
/-! 跨私段的低接仍进公用列。按物理列逆归纳到所有实付及公布前账。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n y r : ℕ} {h g H : Addr} {σ : Atlas}

open OY.Projection
variable {K J : ℕ → Packet Word Word Word} {ok : Addr → Prop} {X : List ℕ}
local notation "S" => priceSheet A K
local notation "T" => priceSheet A J
local notation "L" => priceBook A K
local notation "V" => priceBook A J

variable (s : Anchors A) (o : A.Ordered) (e : Safe A q K J)
include s o e


theorem equal_close (l0 : q < r) (z : A publicRow 2 r) (p : LastPaid A r m H) (t : 0 < H.deg)
    (ih : ∀ ⦃y⦄, r < y → A publicRow 2 y → SameDue A K J y)
    (a : SlotMax A (r+1) r g) (u : Continued A (r+1) g → A publicRow 2 (r+1)) :
    close (emptyCash _) L A r H g = close (emptyCash _) V A r H g := by
  rw [close,close]
  split
  next v =>
    have now := u v
    rw [equal_later s o e (Nat.lt_succ_of_lt l0) now (ih (Nat.lt_succ_self _) now) (ok:=(g < ·)) (fun ⦃_ _⦄ t h => t.trans_le h)]
    have w : (Fee.block A r (r+1)).map (chargedRow S A (r+1)) =
        (Fee.block A r (r+1)).map (chargedRow T A (r+1)) := by
      refine List.map_congr_left fun h k => ?_
      simp only [chargedRow,Sheet.nominal,(rows_eq s o e (Nat.lt_succ_of_lt l0) (.inl now) (block_mem.mp k).1).1]
    exact congrArg (fun l => Closing.mk l _) w
  split
  · have now : A publicRow 2 (r+1) ∨ g ≤ secondRow :=
      (lt_or_ge secondRow g).imp_left (s.enter o z a.bit)
    have w := equal_before s o e (Nat.lt_succ_of_lt l0) now
    have y := (rows_eq s o e (Nat.lt_succ_of_lt l0) now a.bit).2
    change Closing.mk (before S A (r+1) g ++ [(S).settleLow A (r+1) g]) [] =
      Closing.mk (before T A (r+1) g ++ [(T).settleLow A (r+1) g]) []
    rw [w,y]
  next y =>
    have now := s.enter o z a.bit (s.positive o a.bit (Nat.pos_of_ne_zero y)).1
    have w : freePrefix S A r g = freePrefix T A r g := equal_before s o e (Nat.lt_succ_of_lt l0) (.inl now)
    have v := issue (h:=low g r) s o e
      (fun _ => by rw [(low_paid a.bit (Nat.pos_of_ne_zero y)).2.2.1];exact ⟨.inr z,.inl l0.le⟩) (r+1) (by
        rw [(low_paid a.bit (Nat.pos_of_ne_zero y)).2.2.1]
        exact ⟨⟨_,a.bit⟩,fun ⦃_⦄ u => Nat.lt_succ_iff.mp u.left⟩)
    have b : back L A r H = back V A r H := by
      rw [back,back]
      cases h : link A r H with
      | none => rfl
      | some x =>
        obtain ⟨_,j⟩ := (link_iff.mp h).1
        have pub := s.enter o z j.atRoot.bit (s.gap o p.paid.1 t)
        exact equal_later s o e (l0.trans (Table.lt j.atRoot.bit)) pub (ih (Table.lt j.atRoot.bit) pub) (fun ⦃_ _⦄ a u => a.trans u)
    rw [b]
    simp only [priceBook,book,w,v]
    rfl

theorem equal_owed (l0 : q < r) (z : A publicRow 2 r) : SameDue A K J r := by
  suffices ∀ n, A.n ≤ r+n → SameDue A K J r from this A.n (by omega)
  intro n
  induction n generalizing r with
  | zero => intro y m H p;exact ((Table.bound p.paid.1).not_ge y).elim
  | succ n ih =>
    intro l m H p t
    by_cases h : ∃ g, SlotMax A (r+1) r g ∧ g ≤ secondRow ∧ Continued A (r+1) g
    · obtain ⟨g,a,b,c⟩ := h
      rw [low_out s o K p t a b c,low_out s o J p t a b c]
    have v : (L).atRow r H = (V).atRow r H := by
      rw [priceBook,priceBook,compute,compute,step,step]
      have w := equal_before (H:=H) s o e l0 (.inl z)
      dsimp only
      split
      next a =>
        have b := (slotMax a).choose_spec
        have u := equal_close s o e l0 z p t (fun ⦃y⦄ _ pub => ih (by omega) pub (by omega)) b (fun j =>
          s.enter o z b.bit (lt_of_not_ge fun k => h ⟨_,b,k,j⟩))
        simp only [priceBook] at u
        rw [u];simp only [book,w]
      simp only [book,w]
    rw [Receipts.owed,Receipts.owed,v];rfl

theorem equal_total (l0 : q < x) (z : A publicRow 2 x) : total L A x = total V A x :=
  equal_paid s o e l0 z (equal_owed s o e l0 z) (parents_spec A x) (fun ⦃_ _⦄ _ _ => trivial)
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary
