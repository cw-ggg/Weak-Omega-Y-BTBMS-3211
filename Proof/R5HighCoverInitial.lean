import R5HighCoverWords
import R5HighCoverMin

/-! 逐个实际端点分离旧闭前段与严格图，再对任意非空旧子集取极小元。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5HighCover
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open R5WChanges R5WPrices Classical R5WChart HeadClock HullTriangle R5WGoodPart
open R5WFreeze R5WArrivals R5WDescent
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A C J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : ℕ} {D : R5WCode.Decoder d} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts H A J} {F : Alphabet A C} {Y : Rows H}
  (B : R5HighFuse.Base H) (a : Audit R D P F Y) (b : Letters P F) (e : Fin (d+1))

open Bare.Endpoint.Local in
include B in
theorem closed (active : ActiveTest Y) (sm : SmallLetters a b e) (x : Y.Occ) :
    ∃ s r : Old V, (∀ t, Mem (part V) t s ↔ R5WGoodPart.LE a b e t (code a b e x)) ∧
      (∀ u v, Graph.Entry (part V) r u v ↔ Mem (part V) u s ∧ Mem (part V) v s ∧
        R5WGoodPart.LE a b e u v ∧ u ≠ v) := by
  obtain ⟨u,p⟩ := bounds B a b e sm x
  have t := comparison B a b e active
  obtain ⟨g,q⟩ := restrict (P:=R5WGoodPart.LE a b e) t u
  have test : Def H {old} (fun z => Graph.Entry (part V) g z (code a b e x)) :=
    Safe.entry_old_def (x:=id) (y:=fun _ => code a b e x) (z:=fun _ => g)
      (.const H (.old g.property)) (.inl rfl) (.const H (.old (code a b e x).property))
  obtain ⟨s,ps⟩ := R5HighRoot.separate test u
  have f : Term H {old} (old (V:=V)) := .inl rfl
  obtain ⟨r,pr⟩ := restrict (P:=fun u v => R5WGoodPart.LE a b e u v ∧ u ≠ v)
    (t.and (.ofDef (Safe.eq_old_def (x:=Prod.fst) (y:=Prod.snd) (f.fst old) (Term.snd H _ _)).neg)) s
  refine ⟨s,r,fun z => ?_,pr⟩
  rw [ps,q]
  refine ⟨fun h => h.2.2.2,fun h => ?_⟩
  have m : Mem (part V) z u := by
    obtain ⟨y,w,rfl,eq,l⟩ := h
    rw [(code_eq a b e _ _).mp eq] at l
    exact p y l
  exact ⟨m,m,p x (R5WKeys.diff_irrefl _),h⟩

variable {Q : Raw (Tests V)}
include B in
theorem initial (h : letI := numOrder H; KeyDecode.Numbers Q)
    (active : ActiveTest Y) (sm : SmallLetters a b e) (stop : NoLetters a b e) :
    R5HighPrice.Initial a b e := by
  intro x
  obtain ⟨s,r,ps,pr⟩ := closed B a b e active sm x
  refine ⟨s,r,ps,pr,?_⟩
  obtain ⟨G,ord,⟨o⟩⟩ := R5WGoodPart.order a e
  let c := code a b e ∘ o.rep
  have inj : Injective c := R5WGoodPart.inj a b e o
  simp only [relation a b e o] at ps pr
  have trans (x y z) (l : Graph.Entry (part V) r y x) (m : Graph.Entry (part V) r z y) :
      Graph.Entry (part V) r z x := by
    obtain ⟨_,hx,⟨j,i,rfl,rfl,t⟩,ne⟩ := (pr _ _).mp l
    obtain ⟨hz,_,⟨k,u,rfl,eq,q⟩,_⟩ := (pr _ _).mp m
    obtain rfl := inj eq
    exact (pr _ _).mpr ⟨hz,hx,⟨k,i,rfl,rfl,q.trans t⟩,
      fun l => (q.trans_lt (lt_of_le_of_ne t (mt (congrArg c) ne))).ne (inj l)⟩
  intro u sub non
  by_contra fail
  push Not at fail
  obtain ⟨d,v,m,l⟩ := orbit B h u r non fail trans
  have rep (i) : ∃ g, c g = d i := by
    obtain ⟨g,_,q,_⟩ := (ps _).mp (sub _ (m i))
    exact ⟨g,q⟩
  choose w q using rep
  have ad : Admissible H (code a b e ∘ (o.rep ∘ w)) := by
    rw [show code a b e ∘ (o.rep ∘ w) = d from funext q]
    exact v
  have dec (i j) (t : smallLt H i j) : Diff (a.tails (o.rep (w j)) e) (a.tails (o.rep (w i)) e) := by
    obtain ⟨_,_,⟨u,z,p,y,le⟩,ne⟩ := (pr _ _).mp (l _ _ t)
    rw [← inj (p.trans (q j).symm),← inj (y.trans (q i).symm),← o.lt]
    exact lt_of_le_of_ne le fun eq => ne (p.symm.trans ((congrArg c eq).trans y))
  obtain ⟨f,g,t,p⟩ := extract a b e h (o.rep ∘ w) ad dec
  exact stop f g t p
end
end R5HighCover
