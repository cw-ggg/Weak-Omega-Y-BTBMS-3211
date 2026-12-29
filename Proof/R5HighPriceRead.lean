import R5HighPriceBooks
import R5HighPricePhysical

/-! R₁ 选中者的全部正高票据，以及外层可读的实价图。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5HighPrice
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WChanges R5WPrices Classical R5WChart HeadClock HullTriangle BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : HeadClock.OldDef.Base}
local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {R : RawModel (Tests B.V)} {K n : ℕ}
  {D : R5WCode.Decoder (K+1)} {A C J : Type} [LinearOrder A] [LinearOrder J] [LinearOrder C]
  {P : R5WKeys.Parts B.H A J} {F : Alphabet A C} {T : Table R D P F K n}
  {Y : Rows B.H} {z : Ranks B.H C K}

namespace Table

def active (T : Table R D P F K n) (selected : Old B.V → Prop)
    (read : Def B.V {old} selected) : Rows B.H :=
  let Y := R5WFreeze.rows R T.names
  { Y with
    len := fun x => if selected x then Y.len x else Y.clear x
    le := by intro x; split; exact Y.le x; exact le_rfl
    lengths := by
      refine (((read.fst nat).and Y.lengths).or ((read.neg.fst nat).and Y.counts)).congr ?_
      rintro ⟨x,i⟩
      by_cases e : selected x <;> simp [e] }

theorem active_iff {sel : Old B.V → Prop} (read : Def B.V {old} sel) (x : Old B.V) (i : Num B.V) :
    (T.active sel read).active x i ↔ sel x ∧ R5WFreeze.clear R T.names x ≤ i ∧
      i < R5WKeys.lengthAt R B.H x := by
  by_cases e : sel x
  · simp only [active,Rows.active,e,true_and];rfl
  simp only [active,Rows.active,e,false_and]
  exact iff_of_false (fun h => h.2.not_ge h.1) id

variable {sel : Old B.V → Prop} (read : Def B.V {old} sel)
    (len : T.len = R5WKeys.lengthAt R B.H)
    (clear : ∀ x i, i < T.len x → (T.blank x i ↔ i < R5WFreeze.clear R T.names x))
    (rows : ∀ x, sel x → T.Row x)

include len clear rows in
theorem actual : Actual T (T.active sel read) := by
  have a (x : (T.active sel read).Occ) := (active_iff (T := T) read _ _).mp x.property
  refine ⟨fun x => rows _ (a x).1,fun x => by rw [len];exact (a x).2.2,fun x => ?_⟩
  let k := R5WFreeze.clear R T.names x.val.1
  have l : k < T.len x.val.1 := by rw [len]; exact (a x).2.1.trans_lt (a x).2.2
  refine ((rows _ (a x).1).bounds _ l).1.lt_of_ne ?_
  intro q
  have e : T.blank x.val.1 k := by
    intro i v
    rcases ((R5WBlocks.lt_next R).mp v).eq_or_lt with f|f
    · rw [f];exact q.symm
    exact (clear _ i (f.trans l)).mpr f _ ((R5WBlocks.lt_next R).mpr le_rfl)
  exact (lt_irrefl k) ((clear _ k l).mp e)

include len clear in
theorem positive_iff {x : Old B.V} (sx : sel x) (i : Num B.V) :
    (T.active sel read).active x i ↔ i < T.len x ∧ ¬ T.blank x i := by
  rw [active_iff,and_iff_right sx]
  constructor
  · intro a
    have l : i < T.len x := by rw [len];exact a.2
    exact ⟨l,mt (clear x i l).mp a.1.not_gt⟩
  exact fun a => ⟨le_of_not_gt (mt (clear x i a.1).mpr a.2),by rw [← len];exact a.1⟩

theorem start_def (T : Table R D P F K n) (h : Fin (n+2)) :
    Def B.V (up {old} nat) (fun t => T.start t.1 t.2 K = T.numeral h.val) := by
  have x : Bare.Endpoint.Local.Term B.H {old} (old (V:=B.V)) := .inl rfl
  have a := Bare.Endpoint.Local.Eval.number B.H (Γ := up {old (V:=B.V)} nat)
    (a := Prod.snd) (Bare.Endpoint.Local.Term.snd B.H _ _)
  have u := R5WKeys.apply_test R T.names Raw.PR.id.succ a
  exact (Bare.Endpoint.Local.Eval.num_eq
    (offset_def R D T.names T.test K (x := Prod.fst) (x.fst _) u)
    (Bare.Endpoint.Local.Eval.constant B.H (T.numeral h.val))).forget

variable (rank : ∀ a, Eval B.V {fun x => (Y.ticket x).val} mark
  (fun x => z.rank a (T.segment x.val.1 x.val.2 a)))
  {X : Type} {Γ : Set (X → B.U)}

include rank in
theorem ranks_def (x : X → Old B.V) (u : Term Γ (old ∘ x))
    (i : X → Num B.V) (m : Term Γ (fun y => (i y).val))
    (v : X → Lex (Aux.Keys K (O B.H))) (terms : ∀ a, Term Γ (fun y => mark (ofLex (v y) a))) :
    Def B.V Γ (fun y => Y.active (x y) (i y) ∧
      toLex (fun a => z.rank a (T.segment (x y) (i y) a)) = v y) := by
  let code := fun t => (Y.ticket t).val
  let Δ := up Γ code
  have tag : Def B.V Δ (fun t => NameCode.pair B.H (x t.1) (OldInduction.old B.H (i t.1)) = Y.ticket t.2) :=
    Rows.pair_def (Γ := Δ) (r := fun t => x t.1) (i := fun t => i t.1) (z := fun t => Y.ticket t.2)
      (Term.snd _ _) (u.fst _) (m.fst _)
  have cmp : Def B.V Δ (fun t => ∀ a, z.rank a (T.segment t.2.val.1 t.2.val.2 a) = ofLex (v t.1) a) := by
    refine Def.finite B.H.height fun a => ?_
    apply Def.comp (rank a) (fun t : X × Y.Occ => (t.2,ofLex (v t.1) a))
    rintro _ (rfl|⟨⟨f,h⟩,rfl⟩)
    · exact (terms a).fst _
    obtain rfl : f = code := h
    exact Term.snd _ _
  refine ((tag.and cmp).ex Y.bounded.choose_spec).congr ?_
  intro y
  constructor
  · rintro ⟨⟨⟨r,j⟩,a⟩,e,p⟩
    obtain ⟨g,f⟩ := NameCode.pair_inj e
    change x y = r at g
    obtain rfl : i y = j := OldInduction.old_inj B.H f
    subst r
    exact ⟨a,ofLex.injective (funext p)⟩
  rintro ⟨a,e⟩
  refine ⟨⟨(x y,i y),a⟩,rfl,fun j => ?_⟩
  rw [← e];rfl

include len clear rows in
theorem graph (ev : ∀ a, Eval B.V {fun x => ((T.active sel read).ticket x).val} mark
    (fun x => z.rank a (T.segment x.val.1 x.val.2 a)))
    (x : X → Old B.V) (u : Term Γ (old ∘ x))
    (i : X → Num B.V) (m : Term Γ (fun y => (i y).val)) (h : Fin (n+2))
    (v : X → Lex (Aux.Keys K (O B.H))) (terms : ∀ a, Term Γ (fun y => mark (ofLex (v y) a))) :
    Def B.V Γ (fun y => sel (x y) ∧ i y < T.len (x y) ∧ T.cost z (x y) (i y) = toLex (.inr (toLex (h,v y)))) := by
  have t := (T.start_def h).comp (Δ := Γ) (fun y => (x y,i y)) (by
    rintro _ (rfl|⟨⟨f,p⟩,rfl⟩)
    · exact m
    obtain rfl : f = old := p
    exact u)
  refine ((ranks_def ev x u i m v terms).and t).congr ?_
  intro y
  by_cases s : sel (x y)
  · rw [positive_iff read len clear s,and_iff_right s]
    by_cases l : i y < T.len (x y)
    · have a : T.start (x y) (i y) K = T.numeral h.val ↔ T.sheet (x y) (i y) = h := by
        rw [← (rows _ s).sheet_eq l,T.numStrict.injective.eq_iff,Fin.val_inj]
      dsimp only [Function.comp_apply]
      by_cases e : T.blank (x y) (i y)
      · simp [e,cost]
      simp [a,e,cost,price,l,and_comm]
    simp [l]
  simp [active_iff,s]

include len clear rows in
theorem priced (ev : ∀ a, Eval B.V {fun x => ((T.active sel read).ticket x).val} mark
    (fun x => z.rank a (T.segment x.val.1 x.val.2 a))) (x : Old B.V) (s : sel x)
    (i : X → Num B.V) (m : Term Γ (fun y => (i y).val)) (h : Fin (n+2))
    (v : X → Lex (Aux.Keys K (O B.H))) (terms : ∀ a, Term Γ (fun y => mark (ofLex (v y) a))) :
    Def B.V Γ (fun y => i y < T.len x ∧ T.cost z x (i y) = toLex (.inr (toLex (h,v y)))) := by
  exact (graph read len clear rows ev (fun _ => x) (Term.const _) i m h v terms).congr
    fun _ => and_iff_right s

variable {G : Fin (K+1) → Type} [∀ a, LinearOrder (G a)]
  {L : ∀ a, R5WClock.LocalOrder B.H (G a)} {b : Letters P F}

/-- 用真实中切票据所需的各个局部序的旧前段表取秩。 -/
theorem acquire (books : ∀ a, Book b (L a))
    (cover : ∀ a x, ∃ y, (books a).row y =
      (actual read len clear rows).audit.tails x a.succ)
    (tab : ∀ a y, ∃ s r, (L a).Table y s r) :
    ∃ z : Ranks B.H C K, (∀ x, sel x → T.ready z x) ∧ ∀ x, sel x →
      ∀ {X : Type} {Γ : Set (X → B.U)} (i : X → Num B.V), Term Γ (fun y => (i y).val) →
      ∀ (h : Fin (n+2)) (v : X → Lex (Aux.Keys K (O B.H))),
      (∀ a, Term Γ (fun y => mark (ofLex (v y) a))) →
        Def B.V Γ (fun y => i y < T.len x ∧ T.cost z x (i y) = toLex (.inr (toLex (h,v y)))) := by
  obtain ⟨z,cov,ev,_⟩ := (actual read len clear rows).prices books cover tab
  exact ⟨z,fun x s i l p => cov ⟨(x,i),(positive_iff read len clear s i).mpr ⟨l,p⟩⟩,
    fun x s _ _ => priced read len clear rows ev x s⟩

end Table
end
end R5HighPrice
