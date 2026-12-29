import R5HighReadbackData
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 10000
namespace R5HighReadback
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches
open R5WFreeze hiding Child Step push_load zero_load inherit_slots
open R5WCrossStep (Below Valid)
open R5WTerminal (Has Chain Inherit lenAt kid Output markHigh)
noncomputable section
variable {U K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)} [LinearOrder K]
  {x y r t f : Old V} {z w i j : Num V} {a b : O H}
  {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V} {A₀ : Raw (Tests V)}
  (M : R5HighRoot.Request R H A d A₀) (keys : Keys V K)

open R5WTerminal (MatchKey Form local_form high_form beats_form High)
theorem firstTest (key : R5WFreeze.Safe.LocalKey H keys) (cut : Bare.Endpoint.Local.Calc H {old} (M.cut)) :
    let T := M.raw keys
    Bare.Endpoint.Local.Def H (up {old} old) (fun z => T.name z.1 = T.name z.2 ∧
      (T.name z.1 = ⊥ ∨ T.key z.1 = T.key z.2)) := by
  have n := R5WArrivals.equal R M.names cut
  have t : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
  have b := R5WFreeze.Safe.key key cut
  have a := b.comp (fun z : Old V × Old V => (z.2,z.1)) (Δ := up {old (V := V)} old) (by
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact t.fst _
    obtain rfl : j = old := hj;exact Bare.Endpoint.Local.Term.snd H _ _)
  exact n.and (((R5WFreeze.Safe.name R M.names cut ⊥).fst old).or ((b.neg.and a.neg).congr fun _ =>
    ⟨fun v => le_antisymm (not_lt.mp v.1) (not_lt.mp v.2),fun v => ⟨v.symm.not_lt,v.not_lt⟩⟩))

theorem equal_rule (D : R5WCode.Decoder k) (key : R5WFreeze.Safe.LocalKey H keys)
    (cut : Bare.Endpoint.Local.Calc H {old} (M.cut)) :
    Nonempty (R5WRead.Rule V (MatchKey R D (M.raw keys))) := by
  apply Form.rule H
  let Δ := ({Prod.fst,Prod.snd} : Set (Old V × Old V → Old V))
  have t : Term Δ Prod.fst := .inl (.inl rfl)
  have s : Term Δ Prod.snd := .inl (.inr rfl)
  have bot : Form V Δ (fun z => (M.raw keys).name z.1 = ⊥) := by
    apply local_form (H := H) (P := fun x _ => (M.raw keys).name x = ⊥)
    exact (R5WFreeze.Safe.name R M.names cut ⊥).fst old
  have test := local_form (H := H) (P := fun x y => (M.raw keys).name x = (M.raw keys).name y ∧
    ((M.raw keys).name x = ⊥ ∨ (M.raw keys).key x = (M.raw keys).key y)) (firstTest M keys key cut)
  exact (test.and ((high_form (R := R) (names := M.names) t).iff (high_form (names := M.names) s))).and
    (bot.imp ((beats_form (R := R) (A := D) (names := M.names) t s).neg.and (beats_form (names := M.names) s t).neg))

end
end R5HighReadback
