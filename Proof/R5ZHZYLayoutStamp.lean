import R5ZHZYLayoutGrid
/-! 初切与裸切占首块。中切在第二块的零点。每个实价块只用自己的旧序数坐标。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZHZYLayout
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R5WClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZHZYScan R5ZHZYCover.Price.Shape
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k b : ℕ}
  {Γ : Set (X → U)}

def point (x : Lex (O H × Bool)) := next H (side (ofLex x).1 (ofLex x).2)

theorem positive (x : Lex (O H × Bool)) : zero H < point x :=
  (zero_le H _).trans_lt (lt_next H _)

theorem increasing : StrictMono (point (H := H)) := fun _ _ h =>
  next_strict H (side_lt (Prod.Lex.lt_iff.mp h))

abbrev Head (H : HeadData V) := WithBot (WithTop (Lex (O H × Bool)))

def early (x : Head H) : Pos H (k+2) :=
  WithBot.recBotCoe (toLex (0,zero H))
    (WithTop.recTopCoe (toLex ((0 : Fin (k+1)).succ,zero H)) (fun p => toLex (0,point p))) x

def late (x : Lex (Fin (k+1) × Lex (O H × Bool))) : Pos H (k+2) :=
  toLex ((ofLex x).1.succ,point (ofLex x).2)

theorem early_strict : StrictMono (early (H := H) (k := k)) := by
  intro x y l
  cases y using WithBot.recBotCoe with
  | bot => exact (not_lt_bot l).elim
  | coe y =>
    cases x using WithBot.recBotCoe with
    | bot =>
      cases y using WithTop.recTopCoe with
      | top => exact Prod.Lex.left _ _ (Fin.succ_pos _)
      | coe p => exact Prod.Lex.right _ (positive p)
    | coe x =>
      have e := WithBot.coe_lt_coe.mp l
      cases x using WithTop.recTopCoe with
      | top => exact (not_top_lt e).elim
      | coe x =>
        cases y using WithTop.recTopCoe with
        | top => exact Prod.Lex.left _ _ (Fin.succ_pos _)
        | coe y => exact Prod.Lex.right _ (increasing (WithTop.coe_lt_coe.mp e))

theorem gap (x : Head H) (y : Lex (Fin (k+1) × Lex (O H × Bool))) : early x < late y := by
  cases x using WithBot.recBotCoe with
  | bot => exact Prod.Lex.left _ _ (Fin.succ_pos _)
  | coe x =>
    cases x using WithTop.recTopCoe with
    | top =>
      apply Prod.Lex.lt_iff.mpr
      rcases (Fin.zero_le (ofLex y).1).eq_or_lt with e|l
      · exact .inr ⟨congrArg Fin.succ e,positive _⟩
      exact .inl (Fin.succ_lt_succ_iff.mpr l)
    | coe x => exact Prod.Lex.left _ _ (Fin.succ_pos _)

def place (x : Core H (k+1)) : Pos H (k+2) := Sum.elim early late (ofLex x)

theorem place_strict : StrictMono (place (H := H) (k := k)) := by
  intro x y h
  obtain ⟨x,rfl⟩ := toLex.surjective x
  obtain ⟨y,rfl⟩ := toLex.surjective y
  cases x <;> cases y <;> simp only [place,ofLex_toLex,Sum.elim_inl,Sum.elim_inr] at *
  · exact early_strict (Sum.Lex.inl_lt_inl_iff.mp h)
  · exact gap _ _
  · cases h
  apply Prod.Lex.lt_iff.mpr
  exact (Prod.Lex.lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp h)).imp Fin.succ_lt_succ_iff.mpr
    fun t => ⟨congrArg Fin.succ t.1,increasing t.2⟩

namespace Grid
variable (G : Grid H (k+2))

def stamp (t : Time H (k+1) b) := Sum.elim (G.atPos ∘ place) (fun i => G.tail i.val) (ofLex t)

theorem bounded_stamp (t : Time H (k+1) b) : Mem V (G.stamp t) (G.tail (2*(b+1)+1)) := by
  obtain ⟨t,rfl⟩ := toLex.surjective t
  cases t with
  | inl p => exact G.above (place p) _
  | inr i => exact G.later i.isLt

theorem earlier {p q : Time H (k+1) b} (l : p < q) : Mem V (G.stamp p) (G.stamp q) := by
  obtain ⟨p,rfl⟩ := toLex.surjective p
  obtain ⟨q,rfl⟩ := toLex.surjective q
  cases p <;> cases q
  · exact (G.lt _ _).mpr (place_strict (Sum.Lex.inl_lt_inl_iff.mp l))
  · exact G.above _ _
  · cases l
  exact G.later (Fin.lt_def.mp (Sum.Lex.inr_lt_inr_iff.mp l))

theorem order (p q : Time H (k+1) b) : Mem V (G.stamp p) (G.stamp q) ↔ p < q := by
  refine ⟨fun h => ?_,G.earlier⟩
  rcases lt_trichotomy p q with l|rfl|l
  · exact l
  · exact (irreflexive H _ h).elim
  exact (irreflexive H _ ((G.ordinal _).2 _ (G.bounded_stamp p) _ (G.earlier l) _ h)).elim

theorem side_read (i : Fin (k+2)) (s : Bool) {x : X → O H} {y : X → U}
    (a : Eval V Γ mark x) (d : Term Γ y) :
    Def V Γ (fun z => G.atPos (toLex (i,point (toLex (x z,s)))) = y z) := by
  apply G.read i _ d
  refine ((side_eval s a).fst mark).bind (bounded H) (S := fun z => next H z.2 = z.1.2) ?_
  exact HullTriangle.next_def (x := Prod.snd) (y := fun z : (X × O H) × O H => z.1.2) (Term.snd _ _) ((Term.snd _ _).fst _)
end Grid
end
end R5ZHZYLayout
