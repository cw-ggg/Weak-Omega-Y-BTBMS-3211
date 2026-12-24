import R5WLetterOrderStandard
import R5WLetterOrderEqual

/-! 同一比较程序；两份实址和读名表可在内数域任意选取。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5WLetterOrder
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R4Forest R5WDescent R5WRegister R5WLogic
open R5WInternal R5WPool R5WBranches R5WCode R5WHistory R5KProgram R5WRebase
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n} {T : BitTest (good n)}

abbrev checks (D : Decoder n) (Q : Extra n) := R5WJoin.checks D ((extra D).and Q)

theorem congruent {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
    {E : Decoder n} (e : E.compare = D.compare) (x : N) :
    (extra E).check R x ↔ (extra D).check R x := by
  have f : EntryLT R E = EntryLT R D := by funext a b;rw [EntryLT,EntryLT,e]
  simp only [extra,Check,Pair,Whole,priced,R5WRebase.Mixed,PaidLT,CleanLT,R5WBlocks.EarlierCol,f]

theorem joint (c : Certified D T) (l : D.Linear) (Q : Extra n := R5WSiblings.unitCheck n) :
    ∃ E : Decoder n, Certified E T ∧ E.Linear ∧ Verified E (checks E Q) ∧
      E.output = D.output ∧ E.audit = D.audit ∧ E.compare = D.compare ∧
      ∀ k, D.SafeWords k → E.SafeWords k := by
  obtain ⟨E,u,v,w,o,a,b,t⟩ := R5WTapes.joint c l ((extra D).and Q)
  refine ⟨E,u,v,?_,o,a,b,t⟩
  intro M _ _ Y R i ne e
  obtain ⟨z,h⟩ := w R i ne e
  refine ⟨z,fun j g => ?_⟩
  obtain ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,κ,τ,x,y,h₁,h₂,h₃,h₄⟩ := h j g
  exact ⟨r,s,q,p,d,f,m,α,β,γ,δ,ε,ζ,η,θ,ι,κ,τ,x,y,h₁,h₂,(congruent R b _).mpr h₃,h₄⟩

variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} {d h : Num V → Num V}

theorem available (book : Book R H D Q d h) {x : Num V} (w : Covered R d (place R x)) :
    ∃ l, ∀ u, l ≤ u → x < R.S u ∧ Realized R n u (place R x) := by
  obtain ⟨p,i,ne,a⟩ := w
  refine ⟨max x (h i),fun u b => ⟨(R5WBlocks.lt_next R).mpr ((max_le_iff.mp b).1),p,
    h i,(R5WBlocks.lt_next R).mpr (max_le_iff.mp b).2,?_⟩⟩
  rw [show R5WMixedRows.terminal R n (h i) = d i from (book.finish i).2];exact ⟨ne,a⟩

theorem checked (names : BareRun.Named H) (book : Book R H D (checks D Q) d h)
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (ok : ∀ i, Marked R D (d i)) {x y b : Num V} (u : Covered R d (place R x)) (a : Direct R x b)
    (v : Covered R d (place R y)) (c : Direct R y b) : Pair R D x y b := by
  obtain ⟨j,p⟩ := available book u
  obtain ⟨k,q⟩ := available book v
  obtain ⟨t,l⟩ := R5WMixedRows.unbounded R names ad fall (max b (max j k))
  rw [max_le_iff,max_le_iff] at l
  obtain ⟨_,_,_,_,_,_,_,test⟩ := R5WTapes.checked names book ad fall ok
  exact (test t).1 b ((R5WBlocks.lt_next R).mpr l.1) x (p _ l.2.1).1 (p _ l.2.1).2 a
    y (q _ l.2.2).1 (q _ l.2.2).2 c
end
end R5WLetterOrder
