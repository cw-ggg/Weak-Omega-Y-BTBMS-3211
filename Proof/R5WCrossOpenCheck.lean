import R5WCrossOpenStandard
import R5WLetterOrder
/-! 一次验史中合取跨层比较、兄弟块分割和实体行检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5WCrossOpen
open OneY.PairPTO.ACA R5WCode R5WInternal R5WBlocks R5WBranches R5WPool R5WHistory
open R5WMixedRows (terminal)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {a b c d e f g h k : Raw.Func}

theorem price_pr (s : Raw.PR a) (v : Raw.PR b) (n : Raw.PR c) (t : Raw.PR d)
    (j : Raw.PR e) (i : Raw.PR f) (r : Raw.PR g) (p : Raw.PR h) (l : Raw.PR k) :
    Raw.PRPred (fun A z => Price A D (a A z) (b A z) (c A z) (d A z) (e A z)
      (f A z) (g A z) (h A z) (k A z)) := by
  have x := (v.pair n).lookup.left
  have y := (v.pair t).lookup.left
  have u := levels_pr.comp (v.pair n)
  have w := levels_pr.comp (v.pair t)
  have row := get_pr x j
  have cap := add_pr u j
  have old := add_pr w i
  have eq := ((get_pr (l.comp Raw.PR.id.left) Raw.PR.id.right).eq Raw.PR.id.right).allBound cap
  have pay := R5WRebase.paid_pr D (site_pr x u j) l (site_pr y w i) l cap.succ
  have path := reaches_pr (once_pr s cap) r old
  have tail := (p.lt old).imp (path.imp (eq.imp pay))
  have keep := (parent_pr row Raw.PR.zero r).imp ((parent_pr row Raw.PR.zero.succ p).imp
    (((get_pr row Raw.PR.zero).right.eq Raw.PR.zero).imp tail))
  have hd := (t.lt n).imp ((((v.pair t).lookup.right.left.lt i).neg).imp ((j.lt (len_pr x)).imp keep))
  refine ((R5WCrossStep.follows_pr s v n).imp ((attached_pr s u x s).imp hd)).of_iff ?_
  intro M _ _ Y A z
  simp only [Price,not_lt,A.left_pair,A.right_pair];rfl

def Test (x z : N) :=
  let l := R.left (R.left z)
  let o := R.right (R.left z)
  let u := R.left (R.right z)
  let v := R.right (R.right z)
  Walk R x (R.right l) (R.left o) → Price R D (R.left l) (R.right l) (R.left o) (R.right o)
    (R.left u) (R.right u) (R.left (R.left v)) (R.right (R.left v)) (R.right v)

def Check (u : N) := ∀ h < R.S u, terminal R m h ≠ R.zero → ∀ z < R.S u, Test R D (terminal R m h) z

theorem check_pr : Raw.PRPred (fun A z => Check A D z) := by
  have x := Raw.PR.id.left
  have i := Raw.PR.id.right
  have l := i.left.left
  have o := i.left.right
  have u := i.right.left
  have v := i.right.right
  have t := ((frame_pr m).comp (i.pair (time_pr.comp i))).right
  have price := price_pr D l.left l.right o.left o.right u.left u.right v.left.left v.left.right v.right
  have chk := ((walk_pr (t.comp x) l.right o.left).imp price).allBound x.succ
  refine ((((t.eq Raw.PR.zero).neg.imp chk).allBound Raw.PR.id.succ)).of_iff ?_
  intro M _ _ Y A z
  simp only [Check,Test,terminal,atTime,A.left_pair,A.right_pair]

open Encodable BTBMS BTBMS.Closure
open scoped R5WCode

theorem source_std {i : Nat} (ne : terminal StdM m i ≠ StdM.zero) :
    ∃ E, terminal StdM m i = code E ∧ IsStd E := by
  rw [terminal,frame_std,StdM.right_pair,time,compute_std,List.take_length] at ne ⊢
  cases a : TBMSY.BTBMS.NER.Raw.walk (WeakE.Fn m) (R5WHistory.script i) with
  | none => exact (ne (by rw [a];rfl)).elim
  | some t =>
    have path : Relation.TransGen TBMSY.BTBMS.NER.Raw.Step t (WeakE.Fn m) := by
      rw [R5WHistory.script,TBMSY.BTBMS.NER.Raw.walk] at a
      split at a
      · contradiction
      next h =>
        obtain ⟨z,hz,hx⟩ := Option.bind_eq_some_iff.mp a
        exact .tail' (TBMSY.BTBMS.NER.Raw.walk_path hx) ⟨h,_,hz⟩
    obtain ⟨E,rfl,std,_⟩ := R5WColors.descendants path
    exact ⟨E,rfl,std⟩

def extra : Extra m where
  check A := Check A D
  pr := check_pr D
  std := by
    intro u _ i _ ne z _
    obtain ⟨E,e,std⟩ := source_std ne
    rw [e];exact fun w => price_std D std w

abbrev query (D : Decoder m) (Q : Extra m) := R5WLetterOrder.query D ((extra D).and Q)
abbrev checks (D : Decoder m) (Q : Extra m) := R5WTapes.checks D (query D Q)

theorem congruent {E : Decoder m} (e : E.compare = D.compare) (x : N) :
    (extra E).check R x ↔ (extra D).check R x := by
  have g : EntryLT R E = EntryLT R D := by funext a b; rw [EntryLT,EntryLT,e]
  simp only [extra,Check,Test,Price,R5WRebase.PaidLT,EarlierCol,g]

variable {D} {T : R5KProgram.BitTest (good m)}
theorem program (c : Certified D T) (l : D.Linear) (Q : Extra m := R5WSiblings.unitCheck m) :
    ∃ E : Decoder m, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WLetterOrder.program c l ((extra D).and Q)
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y A i ne e
  obtain ⟨z,h⟩ := w A i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,κ,τ,x,y,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h j g
  exact ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,κ,τ,x,y,h₁,h₂,h₃,h₄,h₅,(congruent A D b _).mpr h₆,h₇⟩
end
end R5WCrossOpen
