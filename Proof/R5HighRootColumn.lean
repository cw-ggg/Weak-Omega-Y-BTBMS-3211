import R5HighRootTrace

/-! 任一首名有候选时，逐格读出的列确为可容许的最小坏列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5HighRoot.Search
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5HighCuts R5WDescent R5WChoose R4Forest
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef (old nat)
noncomputable section
variable {B : Base} {K n : ℕ} {v : Env B}
  {L S : Type} [LinearOrder L] {P : Inputs B.H} {F : Fibre B.H L S} {a : Label B.H}
  {c : Search K 1} {u z : Obj B} {T : Obj B → Oracle K (n+6) B}
  {b : R5HighAux.Old.Tables K (n+6)}
local infixr:67 " ::: " => Hist.cons

theorem blank (K : ℕ) (B : Base) : R5HighAux.Old.Stored B (fun _ => Syntax.empty K B) := by
  intro i
  exact ⟨(obj B.H (zero B.H)).val,fun t x y => iff_of_false (HeadClock.empty B.H (address B t x y)) id⟩

theorem constant {E : Type} [LinearOrder E] (C : Events B.V E)
    (h : c.Valid (Syntax.empty K B) v P F a) : Sheet C (fun _ => F) (fun _ => a) := by
  constructor
  · refine (c.member.bounded (blank K B) (z:=fun _ => obj B.H (zero B.H))
      (v:=fun x : E × Obj B => x.2 ::: v) ?_ (BoundedDef.Term.const _)).congr (fun x => h.member x.2)
    rintro (_|i)
    · exact BoundedDef.Term.snd _ _
    exact BoundedDef.Term.const (v i).val
  refine (c.less.bounded (blank K B) (z:=fun _ => obj B.H (zero B.H))
    (v:=fun x : (E × Obj B) × Obj B => x.1.2 ::: x.2 ::: v) ?_
    (BoundedDef.Term.const _)).congr (fun x => h.less _ _)
  rintro (_|_|i)
  · exact (BoundedDef.Term.snd _ _).fst _
  · exact BoundedDef.Term.snd _ _
  exact BoundedDef.Term.const (v i).val

theorem column (w : R5HighUp.Ready B) (st : R5HighAux.Old.Stored B T)
    (sol : Solves b z (T z))
    (h : c.Valid (Syntax.empty K B) (u ::: R5HighBody.base (bottom K B) z) P F a) :
    letI := numOrder B.H
    letI := numBot (H:=B.H) P.h
    (∃ d, F.candidate P.D a d) → ∃ d, Best F P.D P.p.rank a d ∧
      (∀ i y, (greedy P.D P.p F a).Reach B.H P.A i y ↔ d i = y) ∧
      (∀ x, P.hit F a x ↔ ∃ i, d i = x) := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) P.h
  intro can
  have t : BoundedDef.Term {nat} (nat (V:=B.V)) := .inl rfl
  let e : Events B.V (Num B.V) := ⟨nat,B.H.omega,BoundedDef.numbers B.H,
    (BoundedDef.Def.mem (BoundedDef.Term.snd _ _) (t.fst nat)).neg.congr fun p =>
      (show ¬p.2 < p.1 ↔ p.1 ≤ p.2 from not_lt)⟩
  obtain ⟨d,read,q,_,_,_,best⟩ := (constant e h).column w.names P.h P.p ⊥ P.D P.adm can
  have low : BoundedDef.Def B.V (BoundedDef.up {nat} old)
      (fun y => (greedy P.D P.p F a).Reach B.H P.A y.1 y.2) := read.congr fun y => (q _ _).symm
  obtain ⟨g,dom,graph⟩ := w.fuse.sequence _ low (first_trace w st sol h)
    (fun i => ⟨d i,(q i _).mpr rfl,fun _ j => ((q i _).mp j).symm⟩)
  have ad : Admissible B.H d := ⟨g,dom,fun i y => (graph i y).trans (q i y)⟩
  exact ⟨d,best ad,q,fun x => exists_congr fun i => q i x⟩
end
end R5HighRoot.Search
