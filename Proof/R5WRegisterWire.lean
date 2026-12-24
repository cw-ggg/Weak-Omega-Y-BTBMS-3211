import R5WRegisterGrid
import R5WRegisterCell

/-! Addresses for an arbitrary sparse, readable set of actual cuts. -/
set_option autoImplicit false
namespace R5WRegister
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {A : Raw (Tests V)} {n : ℕ}
open R5WClock R5WLogic
noncomputable section
abbrev Address (H : HeadData V) (n : ℕ) := Lex (Fin 5 × R5WClock.Cut H n)

structure Chart (C : Events V E) (H : HeadData V) (n : ℕ) where
  site : E → Address H n
  strict : StrictMono site
  row : ∀ j, Def V {C.code} (fun e => (ofLex (site e)).1 = j)
  digits : ∀ i, Point H {C.code} (fun e => cutDigits (ofLex (site e)).2 i)

namespace Chart
variable (L : Chart C H n) (D : Five H (n+2))

def pos (e : E) (s : Slot H) := R5WClock.place
  (toLex ((ofLex (L.site e)).1,toLex ((ofLex (L.site e)).2,s)))

def tick (e : E) (s : Slot H) := time D (L.pos e s)

theorem lt {e f : E} {s t : Slot H} (h : e < f ∨ e = f ∧ s < t) :
    Mem V (L.tick D e s) (L.tick D f t) := by
  apply earlier D
  apply place_strict
  rcases h with h|⟨rfl,h⟩
  · rcases Prod.Lex.lt_iff.mp (L.strict h) with a|⟨a,b⟩
    · exact Prod.Lex.lt_iff.mpr (.inl a)
    exact Prod.Lex.lt_iff.mpr (.inr ⟨a,Prod.Lex.lt_iff.mpr (.inl b)⟩)
  exact Prod.Lex.lt_iff.mpr (.inr ⟨rfl,Prod.Lex.lt_iff.mpr (.inr ⟨rfl,h⟩)⟩)

theorem one {e f : E} {s t : Slot H} (h : L.tick D e s = L.tick D f t) : e = f ∧ s = t := by
  have no {e f : E} {s t : Slot H} (q : L.tick D e s = L.tick D f t)
      (l : e < f ∨ e = f ∧ s < t) : False := by
    have b := L.lt D l
    rw [q] at b
    exact irreflexive H _ b
  rcases lt_trichotomy e f with l|rfl|l
  · exact (no h (.inl l)).elim
  · exact ⟨rfl,le_antisymm (le_of_not_gt fun l => no h.symm (.inr ⟨rfl,l⟩))
      (le_of_not_gt fun l => no h (.inr ⟨rfl,l⟩))⟩
  exact (no h.symm (.inl l)).elim

theorem tick_def {e : X → E} {s : X → Slot H} {i : X → U}
    (u : Term Γ (C.code ∘ e)) (v : Point H Γ (fun z => slotDigit H (s z))) (t : Term Γ i) :
    Def V Γ (fun z => L.tick D (e z) (s z) = i z) := by
  have m : Map Γ {C.code} e := by rintro _ rfl; exact u
  let f := fun z => L.pos (e z) (s z)
  have d (j) : Point H Γ (fun z => (ofLex (f z)).2 j) := by
    cases j using Fin.lastCases with
    | last => simpa only [f,pos,R5WClock.place,R5WClock.digits,ofLex_toLex,Pi.toLex_apply,Fin.snoc_last] using v
    | cast j => simpa only [f,pos,R5WClock.place,R5WClock.digits,ofLex_toLex,Pi.toLex_apply,Fin.snoc_castSucc,
        Function.comp_apply,BoundedDef.Point, Function.comp_def] using (L.digits j).comp e m
  obtain ⟨b,hb⟩ := PacketTower.parts H D.f
  let point := fun (r : Fin 5) z => (HeadBackground.base H).pair (rowNum H r) (word (f z))
  have graph (r) : RowRec.GraphOf V Γ (point r) := RowRec.cons_graph H (Term.const _)
    (RowRec.pack_graph (f := fun z j => (ofLex (f z)).2 j) d)
  have w := Def.any (p := fun r z => (ofLex (L.site (e z))).1 = r ∧
    ∃ y, Mem V y b ∧ point r z = y ∧ Graph.Entry V D.f y (i z)) H.height fun r =>
    ((L.row r).comp e m).and (PacketTower.exists_mem (Term.const b)
      ((graph r _ (Map.fst Γ id) _ (Term.snd _ _)).and
        (Def.entry (Term.const D.f) (Term.snd _ _) (t.fst id))))
  apply w.congr
  intro z
  obtain ⟨x,q,a⟩ := (row_iff ..).mp (entry D (f z))
  have eq : x = point (ofLex (L.site (e z))).1 z := (HeadBackground.base H).pair_eq q
  constructor
  · rintro ⟨_,rfl,y,_,rfl,w⟩
    rw [← eq] at w
    exact row_unique D (entry D (f z)) ((row_iff ..).mpr ⟨_,q,w⟩)
  intro k
  rw [← k]
  exact ⟨_,rfl,x,(hb _ a.choose_spec.1 _ _ a.choose_spec.2).1,eq.symm,a⟩

theorem read {W : X → Bits V} (k : Known V Γ W) {e : X → E} {s : X → Slot H}
    {x : X → Old V} (u : Term Γ (C.code ∘ e)) (v : Point H Γ (fun z => slotDigit H (s z)))
    (a : Term Γ (old ∘ x)) : Def V Γ (fun z => W z (L.tick D (e z) (s z)) (x z)) := by
  apply (PacketTower.exists_mem (Term.const D.d)
    ((L.tick_def D (e := e ∘ Prod.fst) (s := s ∘ Prod.fst) (u.fst id) (v.fst id)
      (Term.snd _ _)).and (k _ (Map.fst Γ id) _ (x ∘ Prod.fst) (Term.snd _ _) (a.fst id)))).congr
  intro z
  exact ⟨fun ⟨_,_,eq,w⟩ => eq.symm ▸ w,fun w => ⟨_,inside D _,rfl,w⟩⟩
end Chart
end
end R5WRegister
