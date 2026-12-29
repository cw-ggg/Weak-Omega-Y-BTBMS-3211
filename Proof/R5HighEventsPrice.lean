import R5HighEventsFibre
import R5HighPriceCuts
import R5HighEmbedStops

/-! R₁ 的实选位完全确定实价集合，无需把非发生的价格列入事件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5HighEvents
open OmegaY.PTO.Gap Thin Reduct HeadClock BoundedDef HullTriangle Function
open HeadClock.OldDef (Base Obj)
open R5HighAux.Old R5HighCuts R5WDescent OneY.PairPTO.ACA R5HighPrice
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {R : RawModel (Tests B.V)} {d K n : ℕ} {D : R5WCode.Decoder d}
  {A C J Key Size : Type} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts B.H A J} {F : R5WPrices.Alphabet A C}

structure Book (T : Table R D P F K n) (z : Ranks B.H C K) (Key Size : Type) where
  oracle : Oracle K (n+6) B
  start : Slice B.H
  init : Obj B → Prop
  key : Obj B → Num B.V → Key
  size : Obj B → Size
  len : T.len = R5WKeys.lengthAt R B.H

namespace Book
variable {T : Table R D P F K n} {z : Ranks B.H C K} (b : Book T z Key Size)

def middle (x : Obj B) := b.oracle 2 (toLex fun _ => zero B.H) (R5HighBody.chosen B x)

def live (p : R5HighPay.Price B.H (n+1) K) :=
  ∃ x, b.middle x ∧ ∃ i, i < T.len x ∧ T.cost z x i = toLex (.inr p)

def grid : Grid K n B := Grid.actual b.live

def history : History b.grid := ⟨b.start,b.oracle⟩

def physical : Physical b.grid Key Size :=
  ⟨R,b.init,b.key,b.size,T.tariff z b.grid,fun x => congrFun b.len x⟩

abbrev Y := b.physical.fibres b.history

theorem mid (x : Obj B) : b.history.pick b.grid.mid x ↔ b.middle x := by
  rw [History.pick,if_neg (mt (Grid.first_iff b.grid.mid).mp b.grid.before.ne')]
  rfl

omit [Zero (Num B.V)] in
theorem first_num (i : Num B.V) : i < R5WRegister.num B.H 1 ↔ i = (BareNumbers.numbers B.H).zero := by
  have a : R5WRegister.num B.H 0 = (BareNumbers.numbers B.H).zero := by
    refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ((BareNumbers.numbers B.H).zero_min _))
    exact (PacketTower.zero B.H).choose_spec.2 _
  rw [← a]
  constructor
  · intro h
    rcases ((bump_exists B.H (R5WRegister.num B.H 0)).choose_spec i.val).mp h with l|l
    · exact ((PacketTower.zero B.H).choose_spec.2 _ l).elim
    exact Subtype.ext l
  rintro rfl; exact bump_gt B.H _

theorem zero_bill (q : Fee K n B) : b.grid.bill q ≤ b.grid.first.val ↔ q = Grid.free K n B := by
  rw [← b.grid.bill_free,b.grid.bill_strict.le_iff_le]
  exact ⟨fun l => le_antisymm l (Grid.free_le _),fun e => e.le⟩

def Clear (T : Table R D P F K n) := ∀ x i, i < T.len x →
  (T.blank x i ↔ i < R5WFreeze.clear R T.names x)

include b in
theorem blank (a : Clear T) (x : Obj B) (i : Num B.V) :
    (i < T.len x ∧ T.cost z x i = toLex (.inl i)) ↔ i < R5WFreeze.clear R T.names x := by
  have l (h : i < R5WFreeze.clear R T.names x) : i < T.len x := by
    rw [b.len]; exact ((R5WFreeze.stop_at R T.names x).choose_spec.2 i h).1
  constructor
  · rintro ⟨u,e⟩
    apply (a x i u).mp
    by_contra k
    rw [Table.cost,if_neg k] at e
    exact Sum.inr_ne_inl (toLex.injective e)
  intro h
  exact ⟨l h,if_pos ((a x i (l h)).mpr h)⟩

theorem first_point (a : Clear T) (x : Obj B) :
    b.physical.L.point b.grid.first x = R5WFreeze.firstIndex B.H (R5WFreeze.clear R T.names x) := by
  let k := R5WFreeze.firstIndex B.H (R5WFreeze.clear R T.names x)
  have spec (i : Num B.V) : b.physical.L.Stops b.grid.first x i ↔ ¬i < k := by
    change (¬(i < T.len x ∧ b.grid.bill (T.cost z x i) ≤ b.grid.first.val)) ↔ _
    rw [b.zero_bill]
    unfold k R5WFreeze.firstIndex
    rw [lt_min_iff,first_num,← b.blank a]
    refine not_congr ⟨?_,?_⟩
    · rintro ⟨l,e⟩
      have u := (Table.physical e).1.symm
      exact ⟨⟨l,by rw [u] at e ⊢; exact e⟩,u⟩
    rintro ⟨⟨l,e⟩,u⟩
    exact ⟨l,by rw [u] at e ⊢; exact e⟩
  have h : ∃ j, b.physical.L.First b.grid.first x j :=
    ⟨k,(spec _).mpr (lt_irrefl _),fun i l w => (spec _).mp w l⟩
  rw [Tariff.point,dif_pos h]
  exact le_antisymm (le_of_not_gt fun l => h.choose_spec.2 _ l ((spec _).mpr (lt_irrefl _)))
    (le_of_not_gt ((spec _).mp h.choose_spec.1))

theorem first_fibre (a : Clear T) : b.Y b.grid.first =
    let at0 := fun x => R5WFreeze.firstIndex B.H (R5WFreeze.clear R T.names x)
    (⟨b.init,fun x => R5WFreeze.label R B.H x (at0 x),fun x => b.key x (at0 x),b.size⟩ :
      Fibre B.H Key Size) := by
  have e := funext (b.first_point a)
  unfold Y Physical.fibres
  rw [e]
  rfl

/-- 正高图仅在 R₁ 选中项上使用。 -/
def Priced : Prop := ∀ x, b.middle x →
  ∀ {X : Type} {Γ : Set (X → B.U)} (i : X → Num B.V), Term Γ (fun y => (i y).val) →
  ∀ (h : Fin (n+2)) (v : X → Time K B), (∀ j, Term Γ (fun y => mark (ofLex (v y) j))) →
    Def B.V Γ (fun y => i y < T.len x ∧ T.cost z x (i y) = toLex (.inr (toLex (h,v y))))

theorem laws (a : Clear T) (p : b.Priced) (rows : ∀ x, b.middle x → T.Row x)
    (ready : ∀ x, b.middle x → T.ready z x)
    (c : Carrier b.Y) (sel : c.chosen = b.history.pick) : (T.tariff z b.grid).Laws c := by
  have e (x : Obj B) : c.chosen b.grid.mid x ↔ b.middle x := by rw [sel,b.mid]
  constructor
  · intro u x hx
    apply R5HighEmbed.stops
    · exact fun _ _ _ q => (Table.physical q).1
    · have t : Def B.V {nat} (fun i => i < R5WFreeze.clear R T.names x) :=
        Def.mem (.inl rfl : Term {nat} (nat (V:=B.V))) (Term.const _)
      exact t.congr fun j => (b.blank a x j).symm
    exact fun l => p x ((e x).mp (c.earlier u x hx _ l))
  · exact fun _ _ _ _ _ _ q => Table.physical q
  · exact fun x m i l _ q => ⟨x,(e x).mp m,i,l,q⟩
  · exact fun x m => (rows x ((e x).mp m)).increasing (ready x ((e x).mp m))
  · exact fun g t _ r _ h => b.physical.same b.history g t r h
  exact fun x _ h => b.physical.spent b.history _ x h

end Book
end
end R5HighEvents
