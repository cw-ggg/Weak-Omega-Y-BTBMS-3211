import R5HighEventsStage
import R5HighPayOrder

/-! 有限序数向量的可读编码。比较按坐标进行，向量码仅用于外层量化。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5HighEvents
open OmegaY.PTO.Gap Thin Reduct HeadClock BoundedDef HullTriangle Function
open HeadClock.OldDef (Base)
open R5HighAux.Old (Time)
noncomputable section
variable {B : Base} {K n d : ℕ} {X : Type} {Γ : Set (X → B.U)}

def numeral (B : Base) : ℕ → O B.H := Nat.rec (zero B.H) (fun _ => next B.H)

theorem numeral_strict (B : Base) : StrictMono (numeral B) :=
  strictMono_nat_of_lt_succ fun _ => lt_next B.H _

def key (s : Stage K n B) : Fin (K+2) → O B.H :=
  Fin.cons (numeral B (ofLex s).1.val) (ofLex (ofLex s).2)

theorem key_strict : StrictMono (fun s : Stage K n B => toLex (key s)) := by
  intro s t h
  rcases Prod.Lex.lt_iff.mp h with a|⟨e,i,b,l⟩
  · refine ⟨0,fun i hi => (Fin.not_lt_zero _ hi).elim,?_⟩
    change key s 0 < key t 0
    simp only [key,Fin.cons_zero]
    exact numeral_strict B a
  refine ⟨i.succ,fun j hj => ?_,?_⟩
  · change key s j = key t j
    cases j using Fin.cases with
    | zero => simp only [key,Fin.cons_zero,e]
    | succ j => simp only [key,Fin.cons_succ]; exact b _ (Fin.succ_lt_succ_iff.mp hj)
  change key s i.succ < key t i.succ
  simp only [key,Fin.cons_succ]
  exact l

def pack (B : Base) {d : ℕ} : (Fin d → O B.H) → O B.H :=
  Nat.rec (motive:=fun k => (Fin k → O B.H) → O B.H) (fun _ => zero B.H)
    (fun _ f v => combine (v 0) (f (fun i => v i.succ))) d

theorem pack_succ (v : Fin (d+1) → O B.H) :
    pack B v = combine (v 0) (pack B (fun i : Fin d => v i.succ)) := rfl

theorem pack_inj : Injective (@pack B d) := by
  induction d with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ d ih =>
    intro v w e
    rw [pack_succ,pack_succ] at e
    obtain ⟨a,b⟩ := combine_inj e
    funext j
    cases j using Fin.cases with
    | zero => exact a
    | succ j => exact congrFun (ih b) j

theorem pack_def {v : X → Fin d → O B.H} {z : X → O B.H}
    (q : ∀ j, Term Γ (fun x => mark (v x j))) (r : Term Γ (fun x => mark (z x))) :
    Def B.V Γ (fun x => pack B (v x) = z x) := by
  induction d generalizing X with
  | zero => exact eq_mark (x:=fun _ => zero B.H) (Term.const _) r
  | succ d ih =>
    have a : Def B.V Γ (fun x => ∃ u, pack B (fun i : Fin d => v x i.succ) = u ∧
        combine (v x 0) u = z x) := by
      refine exOrd ?_
      intro Y Δ π m u l
      exact (ih (v:=fun y i => v (π y) i.succ) (fun i => m.term (q _)) l).and
        (combine_def (m.term (q 0)) l (m.term r))
    exact a.congr fun x => by rw [pack_succ]; simp

def stamp (s : Stage K n B) := pack B (key s)

theorem stamp_inj : Injective (@stamp B K n) :=
  fun _ _ e => key_strict.injective (congrArg toLex (pack_inj e))

def Visible (Γ : Set (X → B.U)) (s : X → Stage K n B) :=
  ∀ i, Term Γ (fun x => mark (key (s x) i))

theorem visible {t : X → Time K B} (i : Fin (n+6))
    (p : ∀ j, Term Γ (fun x => mark (ofLex (t x) j))) : Visible Γ (fun x => toLex (i,t x)) := by
  intro j
  cases j using Fin.cases with
  | zero => simp only [key,ofLex_toLex,Fin.cons_zero]; exact Term.const _
  | succ j => simpa only [key,ofLex_toLex,Fin.cons_succ] using p j

theorem stage_lt {s t : X → Stage K n B} (a : Visible Γ s) (b : Visible Γ t) :
    Def B.V Γ (fun x => s x < t x) := by
  have q : Def B.V Γ (fun x => toLex (key (s x)) < toLex (key (t x))) := by
    change Def B.V Γ (fun x => ∃ i, (∀ j, j < i → key (s x) j = key (t x) j) ∧
      key (s x) i < key (t x) i)
    refine Def.any B.H.height fun i => Def.and (Def.finite B.H.height ?_) (lt_mark (a i) (b i))
    intro j
    exact (Def.constProp B.H.height (j < i)).imp (eq_mark (a j) (b j))
  exact q.congr fun _ => key_strict.lt_iff_lt

theorem exTime {P : X → Time K B → Prop}
    (p : ∀ {Y : Type} {Δ : Set (Y → B.U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ t : Y → Time K B, (∀ i, Term Δ (fun y => mark (ofLex (t y) i))) →
        Def B.V Δ (fun y => P (π y) (t y))) : Def B.V Γ (fun x => ∃ t, P x t) := by
  have a : Def B.V Γ (fun x => ∀ v : Fin (K+1) → O B.H, ¬P x (toLex v)) := by
    refine Def.vectors (F:=fun _ => O B.H) (bounded B.H) (fun _ => id) ?_ ?_
    · exact (Def.constProp B.H.height True).congr fun _ => iff_of_true trivial ⟨_,rfl⟩
    intro Y Δ π m v l
    exact (p π m (fun y => toLex (v y)) l).neg
  refine a.neg.congr fun x => ?_
  rw [not_forall]
  simp only [not_not]
  exact toLex.surjective.exists

end
end R5HighEvents
