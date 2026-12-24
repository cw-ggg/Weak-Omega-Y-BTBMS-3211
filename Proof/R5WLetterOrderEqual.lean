import R5WJoin
import R5WRespell

/-! 余高的孩子没有带高标记位。开格比较预执行首表键，闭格读原池数码。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5WLetterOrder
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WRegister R5WLogic
open R5WInternal R5WPool R5WBranches R5WFreeze R5WTerminal R5WCode R5WHistory
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {n : ℕ} {M : Thin.Model true (n+1) V} {D : Decoder n}
  {Q : Extra n} {A₀ : Raw (Tests V)} (X : R5WJoin.Request M R D Q A₀)

abbrev first := X.pre.raw X.pre.first
abbrev pool := R5WBlocks.pool R X.d M.toHeadData X.key X.r
abbrev key := R5WRead.letter (first X) (pool X) (first X).name (fun _ => false)
abbrev scan := (rows R X.names).bare (R5WChart.grid M)
abbrev cursor := (scan X).cut X.pre.first

local notation "H₀" => M.toHeadData
local notation "Z₀" => first X

theorem cut : Bare.Endpoint.Local.Calc H₀ {old} (cursor X) := by
  apply Safe.locate
  have u := Safe.bare_time (R5WChart.grid M) X.pre.first
  have v := u.comp (Δ := up {old (V := V)} nat) Prod.snd
    (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)
  exact ((Safe.below (Safe.clear_read R X.names)).and v).congr fun _ => ((scan X).slot _ _ _).symm

def same (x y : Old V) :=
  ((Z₀).name x = (Z₀).name y ∧ ((Z₀).name x = ⊥ ∨ (Z₀).key x = (Z₀).key y)) ∧
    ((Z₀).name x = ⊥ → ¬ Beats R D H₀ x y ∧ ¬ Beats R D H₀ y x)

theorem rule : Nonempty (R5WRead.Rule V (same X)) := by
  have m := R5WKeys.bareMatch R X.names X.ad X.k X.p X.h X.F X.adm
  apply Form.rule H₀
  let Δ := ({Prod.fst,Prod.snd} : Set (Old V × Old V → Old V))
  have t : Term Δ Prod.fst := .inl (.inl rfl)
  have s : Term Δ Prod.snd := .inl (.inr rfl)
  have bot : Form V Δ (fun z => (Z₀).name z.1 = ⊥) := by
    apply local_form (H := H₀) (P := fun x _ => (Z₀).name x = ⊥)
    unfold first
    rw [m.table]
    exact (Safe.name R X.names (cut X) ⊥).fst old
  have p := local_form (H := H₀) (P := fun x y => (Z₀).name x = (Z₀).name y ∧
    ((Z₀).name x = ⊥ ∨ (Z₀).key x = (Z₀).key y))
    (firstTest m (R5WKeys.localKey X.names X.read) (cut X))
  exact p.and (bot.imp ((beats_form (R := R) (A := D) (names := X.names) t s).neg.and
    (beats_form (names := X.names) s t).neg))

theorem test (s : Old V) : ∃ g : Old V, ∀ x y, Mem (part V) x s → Mem (part V) y s →
    (Graph.Entry (part V) g x y ↔ same X x y) :=
  (rule X).some.square H₀ s

theorem eq {x y : Old V} (a : (Z₀).name x = ⊥ → (pool X).member x)
    (b : (Z₀).name y = ⊥ → (pool X).member y) : same X x y ↔ key X x = key X y := by
  simp only [same,key,R5WRead.letter,toLex.injective.eq_iff,Prod.mk.injEq]
  by_cases t : (Z₀).name x = (Z₀).name y
  case neg => simp [t]
  rw [← t]
  by_cases h : (Z₀).name x = ⊥
  case neg => simp [h]
  have paid : ¬Beats R D H₀ x y ∧ ¬Beats R D H₀ y x ↔ (pool X).key x = (pool X).key y := by
    obtain ⟨i,z,e,u,rfl⟩ := a h
    obtain ⟨j,w,f,v,rfl⟩ := b (t.symm.trans h)
    have p : InPool R X.d z := ⟨i,e,u⟩
    have q : InPool R X.d w := ⟨j,f,v⟩
    change ¬Beats R D H₀ (numeral H₀ z) (numeral H₀ w) ∧ ¬Beats R D H₀ (numeral H₀ w) (numeral H₀ z) ↔ _
    simp only [Beats,place_num,exists_eq_left,test_num,← X.cmp z w p q,← X.cmp w z q p]
    exact ⟨fun l => le_antisymm (not_lt.mp l.2) (not_lt.mp l.1),fun e => ⟨e.not_lt,e.symm.not_lt⟩⟩
  simp [h,paid]
end
end R5WLetterOrder
