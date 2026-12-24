import R5WRegisterTrace

/-! Recode events by their actual preparation stamps. -/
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
namespace Chart
variable (L : Chart C H n) (D : Five H (n+2))

/-- The event domain is obtained by separation from the five-row grid.
It skips unused positions, including unused cuts between two actual cuts. -/
theorem stamps : ∃ B : Events V E, Stamped B ∧ B.code = (fun e => L.tick D e (R5WClock.prepare H)) ∧
    Eval V {B.code} C.code id := by
  let code := fun e => L.tick D e (R5WClock.prepare H)
  have cmp (e f) : Mem V (code e) (code f) ↔ e < f := by
    refine ⟨fun t => ?_,fun l => L.lt D (.inl l)⟩
    rcases lt_trichotomy e f with l|rfl|l
    · exact l
    · exact (irreflexive H _ t).elim
    have b : Mem V (code f) (code e) := L.lt D (.inl l)
    exact (irreflexive H _ (D.grid.2.2.1.2 _ (inside D _) _ b _ t)).elim
  let T := {x : U // Mem V x D.d}
  let k := fun x : T => x.val
  have p : Def V {k} (fun x : T => ∃ e, code e = x.val) :=
    (L.tick_def D (e := Prod.snd) (s := fun _ => R5WClock.prepare H) (Term.snd _ _)
      (Eval.constAxis _) ((show Term {k} k from .inl rfl).fst C.code)).ex C.cover
  obtain ⟨s,sub,r⟩ := p.separate H D.d fun x => x.property
  have a : Term {code} code := .inl rfl
  refine ⟨⟨code,s,fun u => ⟨fun m => (r ⟨u,sub u m⟩).mp m,?_⟩,?_⟩,cmp,rfl,?_⟩
  · rintro ⟨e,rfl⟩
    exact (r ⟨_,inside D _⟩).mpr ⟨e,rfl⟩
  · exact (Def.mem (Term.snd _ _) (a.fst code)).neg.congr fun z =>
      (not_congr (cmp z.2 z.1)).trans not_lt
  exact (L.tick_def D (e := Prod.snd) (s := fun _ => R5WClock.prepare H) (Term.snd _ _)
    (Eval.constAxis _) (a.fst C.code)).congr fun z => ⟨fun h => (L.one D h).1.symm,by
      rintro e; rw [show z.1 = z.2 from e]⟩

variable {B : Events V E} {Y : Type} {a : X → U} {b : Y → U}

theorem lift1 (r : Eval V {B.code} C.code id) {q : E × X → Prop}
    (p : Def V (up {C.code} a) q) : Def V (up {B.code} a) q := by
  refine (r.fst a).bind C.cover (S := fun z => q (z.2,z.1.2)) ?_
  apply p.comp (fun z : (E × X) × E => (z.2,z.1.2))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact (Term.snd _ _).fst _
  obtain rfl : j = C.code := hj
  exact Term.snd _ _

theorem lift2 (r : Eval V {B.code} C.code id) {q : (E × X) × Y → Prop}
    (p : Def V (up (up {C.code} a) b) q) : Def V (up (up {B.code} a) b) q := by
  refine ((r.fst a).fst b).bind C.cover (S := fun z => q ((z.2,z.1.1.2),z.1.2)) ?_
  apply p.comp (fun z : ((E × X) × Y) × E => ((z.2,z.1.1.2),z.1.2))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩)
  · exact (Term.snd _ _).fst _
  · exact ((Term.snd _ _).fst _).fst _
  obtain rfl : j = C.code := hj
  exact Term.snd _ _

theorem recode (w : TableData C T) :
    ∃ B : Events V E, Stamped B ∧ B.code = (fun e => L.tick D e (R5WClock.prepare H)) ∧
      TableData B T ∧ ∃ L' : Chart B H n, L'.site = L.site := by
  obtain ⟨B,t,q,r⟩ := L.stamps D
  refine ⟨B,t,q,⟨lift1 r w.member,lift2 r w.label,lift2 r w.less⟩,
    ⟨L.site,L.strict,?_,fun i => lift1 r (L.digits i)⟩,rfl⟩
  exact fun j => r.bind C.cover (S := fun z => (ofLex (L.site z.2)).1 = j)
    ((L.row j).comp Prod.snd (by rintro _ rfl; exact Term.snd _ _))

/-- Read a chart from its raw old ordinal coordinates and a left/right tag.
The last coordinate is packed by actual ordinal doubling. -/
def ofKey (row : E → Fin 5) (key : E → Key H n) (side : E → Bool)
    (strict : StrictMono fun e => toLex (row e,toLex (key e,side e)))
    (rows : ∀ j, Def V {C.code} (fun e => row e = j))
    (sides : ∀ b, Def V {C.code} (fun e => side e = b))
    (keys : ∀ i, Eval V {C.code} mark (fun e => key e i)) : Chart C H n where
  site e := toLex (row e,toLex (key e,side e))
  strict := strict
  row := rows
  digits i := by
    by_cases eq : i = Fin.last n
    · have d := Def.any (p := fun b (z : E × Axis H) => side z.1 = b ∧
          (R5WClock.side (key z.1 i) b).val = z.2) H.height fun b =>
        ((sides b).fst Axis.val).and (old_point (side_eval b (keys i)))
      apply d.congr
      intro z
      simp only [cutDigits,Pi.toLex_apply,ofLex_toLex,if_pos eq,exists_eq_left']
    simpa only [cutDigits,Pi.toLex_apply,ofLex_toLex,if_neg eq] using old_point (keys i)

end Chart
end R5WRegister
