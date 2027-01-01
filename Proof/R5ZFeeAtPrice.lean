import R5ZFeeReadTag
/-! 只在实际使用的公用层检查首片。首片的真父按次行有效表读取，不必给未用早父逐一作支撑见证。 -/
set_option autoImplicit false
set_option maxHeartbeats 2350000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {A : Table} {q r d j x i m : ℕ} {H h g : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {z : ℕ → Material γ β ν} {C : Cash (Packet γ β ν)}
local notation "booked" => book A (sheet plus z) C

structure AtPrice (A : Table) (q d j : ℕ) (plus : ℕ → Prop) (z : ℕ → Material γ β ν)
    (C : Cash (Packet γ β ν)) : Prop where
  prices : Prices A plus z
  cap : Admissible A (sheet plus z) C
  short : ShortChecks A z
  initialTag : ∀ ⦃r m H g⦄, A publicRow 2 r → LastPaid A r m H → Band A H r g →
    0 < g.deg → LastPaid A (r+1) r g → Quiet A r r ground (initial H r) → FirstTag A r H (z (r+1))
  each : ∀ ⦃r m H g⦄, Couple (book A (sheet plus z) C) A q d j r m H g →
    A publicRow 2 r → A publicRow 2 (r+d) →
    Quiet A q r ground (initial H r) → Quiet A (q+d) (r+d) ground (initial H (r+d)) →
    Matched ((sections A r H).map (moveWord q d)) (sections A (r+d) H)
      (cells (z (r+1))) (cells (z (r+d+1)))

namespace AtPrice
variable (k : AtPrice A q d j plus z C) (o : A.Ordered)
include k o

theorem accounts : Accounts booked A q d j :=
  computed o (accepts k.prices.names) (k.prices.twins o) k.cap (fun _ => bill_pos _) _ _ _

theorem kept : Retained booked A := k.short.kept k.prices o k.cap

theorem rule (s : Anchors A) (f : First A q d j) (v : publicAt A q) (b : A h q (q+d))
    (high : secondRow < h) : PrivateRule booked A q d j := by
  intro r m H g p ih
  obtain ⟨B,w⟩ := f.forecast
  obtain ⟨x,y⟩ := public_couple s o f v b high p
  have a := (s.at_public o b high).2
  have l := p.entry.fromQ
  have t : 0 < (g.map (OneY.Normalization.push q d)).deg := by rw [Addr.deg_map];exact p.level
  have u := (k.prices.tag_read (C:=C) s o y p.entry.right p.right t p.endR
    (a.trans (Nat.le_add_right q d)) (Nat.add_le_add_right l d)
    (k.initialTag y p.entry.right p.right t p.endR)).mp p.openR
  have l0 : Quiet A q r ground (initial H r) := by
    apply Quiet.pull w l p.next
    rw [ground_fixed p.entry,initial_shift p.entry]
    exact u
  have v0 := (k.prices.tag_read (C:=C) s o x p.entry.left p.left p.level p.endL a l
    (k.initialTag x p.entry.left p.left p.level p.endL)).mpr l0
  have c := k.each p x y l0 u
  refine ⟨v0,?_⟩
  rcases c.prices (k.prices.legal _) (section_order f o p.entry p.next p.pos l0 u) with e|⟨e,m⟩
  · exact .inl e
  have connected := reopen_actual f o (k.kept o) p v0.1 l0 u m w (k.accounts o).siblings k.cap
    first_lt.le (s.gap o p.entry.left.paid.1 p.pos) first_lt.le (s.gap o p.entry.right.paid.1 p.pos)
  exact .inr ⟨e,connected.forward w (k.accounts o) f o b p.entry p.next ih⟩

theorem first (s : Anchors A) (f : First A q d j) (v : publicAt A q) (b : A h q (q+d))
    (high : secondRow < h) (p : LastPaid A q m H) (t : 0 < H.deg) (n : ¬ A H q (q+d)) :
    (booked).owed q m H ≤ (booked).owed (q+d) m H :=
  (k.accounts o).first f o b (k.rule o s f v b high) p t n

theorem exact (s : Anchors A) (f : First A q d j) (v : publicAt A q) (b : A h q (q+d))
    (high : secondRow < h) (p : LastPaid A q m H) (t : 0 < H.deg) (n : ¬ A H q (q+d))
    (pay : Route booked A q (q+d)) : ExactExit booked A q d m H :=
  local_exit f o b p t n (k.accounts o) (k.kept o) (k.rule o s f v b high) k.cap pay
end AtPrice
end
end R5Z.Fee.Pieces
