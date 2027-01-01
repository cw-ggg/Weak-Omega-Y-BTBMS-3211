import R5ZHZYLReal
/-! 在 Ground 的同一预执行上改写 R5WReselectEqual。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5ZHZYL.Order
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WRegister R5WLogic
open R5WInternal R5WPool R5WBranches R5WFreeze R5WTerminal R5WCode R5WHistory
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {n : ℕ} {M : Bare.Ground V} {D : Decoder n}
  {Q : Extra n} {ℓ : ℕ} (X : Request M R D Q ℓ)

abbrev first := X.pre.raw X.pre.first
abbrev pool := R5WBlocks.pool R X.d M.toHeadData X.key X.r
abbrev key := R5WRead.letter (first X) (pool X) (first X).name (fun _ => false)
abbrev scan := (rows R X.names).bare (X.G)
abbrev cursor := (scan X).cut X.pre.first

local notation "H₀" => M.toHeadData
local notation "Z₀" => first X

theorem cut : Bare.Endpoint.Local.Calc H₀ {old} (cursor X) := by
  apply Safe.locate
  have u := Safe.bare_time (X.G) X.pre.first
  have v := u.comp (Δ := up {old (V := V)} nat) Prod.snd
    (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd _ _ _)
  exact ((Safe.below (Safe.clear_read R X.names)).and v).congr fun _ => ((scan X).slot _ _ _).symm

def same (x y : Old V) :=
  ((Z₀).name x = (Z₀).name y ∧ ((Z₀).name x = ⊥ ∨ (Z₀).key x = (Z₀).key y)) ∧
    ((Z₀).name x = ⊥ → ¬ Beats R D H₀ x y ∧ ¬ Beats R D H₀ y x)

theorem tag : Def V (up {old} (mark (H := H₀))) (fun z => (Z₀).name z.1 = ↑z.2) := by
  unfold first
  rw [X.mat.table]
  exact (R5WArrivals.named R X.names (cut X)).forget

theorem firstTest : Bare.Endpoint.Local.Def H₀ (up {old} old) (fun z => (Z₀).name z.1 = (Z₀).name z.2 ∧
    ((Z₀).name z.1 = ⊥ ∨ (Z₀).key z.1 = (Z₀).key z.2)) := by
  unfold first
  rw [X.mat.table]
  have t : Bare.Endpoint.Local.Term H₀ {old} (old (V := V)) := .inl rfl
  have n := R5WArrivals.equal R X.names (cut X)
  have b := Safe.key (R5WKeys.localKey X.names X.read) (cut X)
  have a := b.comp (fun z : Old V × Old V => (z.2,z.1)) (Δ := up {old (V := V)} old) (by
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact t.fst _
    obtain rfl : j = old := hj;exact Bare.Endpoint.Local.Term.snd H₀ _ _)
  exact n.and (((Safe.name R X.names (cut X) ⊥).fst old).or ((b.neg.and a.neg).congr fun _ =>
    ⟨fun v => le_antisymm (not_lt.mp v.1) (not_lt.mp v.2),fun v => ⟨v.symm.not_lt,v.not_lt⟩⟩))

theorem rule : Nonempty (R5WRead.Rule V (same X)) := by
  apply Form.rule H₀
  let Δ := ({Prod.fst,Prod.snd} : Set (Old V × Old V → Old V))
  have t : Term Δ Prod.fst := .inl (.inl rfl)
  have s : Term Δ Prod.snd := .inl (.inr rfl)
  have bot : Form V Δ (fun z => (Z₀).name z.1 = ⊥) := by
    apply local_form (H := H₀) (P := fun x _ => (Z₀).name x = ⊥)
    unfold first
    rw [X.mat.table]
    exact (Safe.name R X.names (cut X) ⊥).fst old
  have p := local_form (H := H₀) (P := fun x y => (Z₀).name x = (Z₀).name y ∧
    ((Z₀).name x = ⊥ ∨ (Z₀).key x = (Z₀).key y))
    (firstTest X)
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
end R5ZHZYL.Order
