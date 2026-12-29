import R5HighBlocksReal
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace R5HighBlocks.Order
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WRegister R5WLogic
open R5WInternal R5WPool R5WBranches R5WFreeze R5WTerminal R5WCode R5WHistory
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {n : ℕ} {H : HeadData V} {D : Decoder n}
  {Q : Extra n} {A₀ : Raw (Tests V)} (X : Request H R D Q A₀)

abbrev first := X.first
abbrev pool := R5WBlocks.pool R X.d H X.root.key X.root.r
abbrev key := R5WRead.letter (first X) (pool X) (first X).name (fun _ => false)
abbrev cursor := X.root.cut
local notation "Z₀" => first X

def same (x y : Old V) :=
  ((Z₀).name x = (Z₀).name y ∧ ((Z₀).name x = ⊥ ∨ (Z₀).key x = (Z₀).key y)) ∧
    ((Z₀).name x = ⊥ → ¬ Beats R D H x y ∧ ¬ Beats R D H y x)

theorem rule : Nonempty (R5WRead.Rule V (same X)) := by
  apply Form.rule H
  let Δ := ({Prod.fst,Prod.snd} : Set (Old V × Old V → Old V))
  have t : Term Δ Prod.fst := .inl (.inl rfl)
  have s : Term Δ Prod.snd := .inl (.inr rfl)
  have bot : Form V Δ (fun z => (Z₀).name z.1 = ⊥) := by
    apply local_form (H := H) (P := fun x _ => (Z₀).name x = ⊥)
    exact (Safe.name R X.root.names X.root.cut_read ⊥).fst old
  have p := local_form (H := H) (P := fun x y => (Z₀).name x = (Z₀).name y ∧
    ((Z₀).name x = ⊥ ∨ (Z₀).key x = (Z₀).key y))
    (R5HighReadback.firstTest X.root X.k (R5WKeys.localKey X.root.names X.read) X.root.cut_read)
  exact p.and (bot.imp ((beats_form (R := R) (A := D) (names := X.root.names) t s).neg.and
    (beats_form (names := X.root.names) s t).neg))

theorem test (s : Old V) : ∃ g : Old V, ∀ x y, Mem (part V) x s → Mem (part V) y s →
    (Graph.Entry (part V) g x y ↔ same X x y) :=
  (rule X).some.square H s

theorem eq {x y : Old V} (a : (Z₀).name x = ⊥ → (pool X).member x)
    (b : (Z₀).name y = ⊥ → (pool X).member y) : same X x y ↔ key X x = key X y := by
  simp only [same,key,R5WRead.letter,toLex.injective.eq_iff,Prod.mk.injEq]
  by_cases t : (Z₀).name x = (Z₀).name y
  case neg => simp [t]
  rw [← t]
  by_cases h : (Z₀).name x = ⊥
  case neg => simp [h]
  have paid : ¬Beats R D H x y ∧ ¬Beats R D H y x ↔ (pool X).key x = (pool X).key y := by
    obtain ⟨i,z,e,u,rfl⟩ := a h
    obtain ⟨j,w,f,v,rfl⟩ := b (t.symm.trans h)
    have p : InPool R X.d z := ⟨i,e,u⟩
    have q : InPool R X.d w := ⟨j,f,v⟩
    change ¬Beats R D H (numeral H z) (numeral H w) ∧ ¬Beats R D H (numeral H w) (numeral H z) ↔ _
    simp only [Beats,place_num,exists_eq_left,test_num,← X.root.cmp z w p q,← X.root.cmp w z q p]
    exact ⟨fun l => le_antisymm (not_lt.mp l.2) (not_lt.mp l.1),fun e => ⟨e.not_lt,e.symm.not_lt⟩⟩
  simp [h,paid]
end
end R5HighBlocks.Order
