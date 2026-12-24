import R5WChartScan
import OneYTruth.Gap.NameCode

/-! Internal row indices and actual positive prefixes. The first pass can
truncate unpriced records at their bare prefix. No separate list of words,
set of addresses or map assigning an event to a slot is supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace R5WChart
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WDescent R5WClock
noncomputable section
variable {U Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)] {L : ∀ i, LocalOrder H (G i)}
  {Γ : Set (Y → U)}

/-- The effective length and the number of leading bare slots, both internal. -/
structure Rows (H : HeadData V) where
  len : Old V → Num V
  clear : Old V → Num V
  le : letI := numOrder H; ∀ r, clear r ≤ len r
  lengths : Calc H {old} len
  counts : Calc H {old} clear

namespace Rows
variable (B : Rows H)

def active (r : Old V) (i : Num V) := letI := numOrder H; B.clear r ≤ i ∧ i < B.len r
abbrev Occ := {z : Old V × Num V // B.active z.1 z.2}

def ticket (x : B.Occ) := NameCode.pair H x.val.1 (OldInduction.old H x.val.2)

theorem active_def {r : Y → Old V} {i : Y → Num V} (t : Term Γ (fun y => old (r y)))
    (a : Term Γ (fun y => nat (i y))) : Def V Γ (fun y => B.active (r y) (i y)) := by
  letI := numOrder H
  have u := Eval.number H (a := i) a
  exact (((u.num_lt (B.counts.comp r (by rintro _ rfl; exact t))).neg).congr fun _ => not_lt).and
    (u.num_lt (B.lengths.comp r (by rintro _ rfl; exact t)))

theorem pair_def {r z : Y → Old V} {i : Y → Num V} (a : Term Γ (fun y => old (z y)))
    (b : Term Γ (fun y => old (r y))) (c : Term Γ (fun y => nat (i y))) :
    Def V Γ (fun y => NameCode.pair H (r y) (OldInduction.old H (i y)) = z y) :=
  (pair_old_def (H := H) (x := r) (y := fun y => OldInduction.old H (i y)) a b c).congr
    fun _ => NameCode.pair_eq.symm

theorem bounded : ∃ s, ∀ u, Mem V u s ↔ ∃ x, (B.ticket x).val = u := by
  have p : Def V {old} (fun z : Old V => ∃ r i, B.active r i ∧
      NameCode.pair H r (OldInduction.old H i) = z) := by
    let ctx := up (up {old (V := V)} (old (V := V))) (nat (V := V))
    have t : Term {old} (old (V := V)) := .inl rfl
    have h : Def V ctx (fun z => B.active z.1.2 z.2) :=
      B.active_def (Γ := ctx) (r := fun z => z.1.2) (i := Prod.snd) ((Term.snd _ _).fst _) (Term.snd _ _)
    have k : Def V ctx (fun z => NameCode.pair H z.1.2 (OldInduction.old H z.2) = z.1.1) :=
      pair_def (Γ := ctx) (r := fun z => z.1.2) (i := Prod.snd) (z := fun z => z.1.1)
        ((t.fst _).fst _) ((Term.snd _ _).fst _) (Term.snd _ _)
    exact ((h.and k).ex (numbers H)).ex (olds H)
  obtain ⟨z,s,e⟩ := p.separate H _ fun u => (olds H _).mpr ⟨u,rfl⟩
  refine ⟨z,fun u => ⟨fun m => ?_,?_⟩⟩
  · obtain ⟨r,rfl⟩ := (olds H _).mp (s _ m)
    obtain ⟨w,i,g,q⟩ := (e r).mp m
    exact ⟨⟨(w,i),g⟩,congrArg Subtype.val q⟩
  rintro ⟨x,rfl⟩
  exact (e _).mpr ⟨_,_,x.property,rfl⟩

end Rows

/-- One vector for each positive physical prefix after normalization.
Only the comparability of two prefixes of a single record is needed here. -/
structure Groups (B : Rows H) (L : ∀ i, LocalOrder H (G i)) where
  word : B.Occ → Lex (∀ i, G i)
  strict : letI := numOrder H; ∀ x y, x.val.1 = y.val.1 → x.val.2 < y.val.2 → word x < word y
  read : ∀ i, Eval V {fun x => (B.ticket x).val} old (fun x => (L i).code (word x i))

namespace Groups
variable {B : Rows H} (W : Groups B L) (p : ∀ i, R5WLogic.Prices (L i))

def source : Source H n B.Occ where
  code x := (B.ticket x).val
  bound := B.bounded.choose
  cover := B.bounded.choose_spec
  key x := R5WLogic.key p (W.word x)
  read i := (p i).rank_eval (W.read i)

theorem paid_iff (x y : B.Occ) (b c : Bool) :
    paid (W.source p) x b < paid (W.source p) y c ↔
      W.word x < W.word y ∨ W.word x = W.word y ∧ b < c := by
  rw [paid_lt]
  exact or_congr (R5WLogic.key_strict p).lt_iff_lt
    (and_congr (R5WLogic.key_strict p).injective.eq_iff Iff.rfl)

end Groups
end
end R5WChart
