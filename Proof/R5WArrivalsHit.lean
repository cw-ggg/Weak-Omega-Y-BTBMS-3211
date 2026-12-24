import R5WArrivalsBind
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WArrivals
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {g : U}
  {P : Setup C M.toHeadData n K S} {e : E}
open R5WFreeze.Safe (at_def on_def)
namespace Inputs
variable (q : Inputs M P e) (w : Test M.toHeadData {old} (P.base (view V g) e).member)
  (t : Context M Γ) {x y : X → Old V}
include q w t

theorem bad (l : Var Γ (old ∘ x)) (r : Var Γ (old ∘ y)) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    Test M.toHeadData Γ (fun z => (P.base (view V g) e).bad P.D ((P.raw e).name (x z)) (y z)) := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  let B := P.base (view V g) e
  let D := fun (z : X) (h : Old V) => Graph.OnDomain (part V) h (NatPlus.wObj H) ∧ At H h ⊥ (y z) ∧
    (∀ i a, At H h i a → B.member a ∧ B.name a = B.name (x z)) ∧
    ∀ i j, i < j → ∀ a b, At H h i a → At H h j b → B.key b < B.key a
  have d : Test H Γ (fun z => ∃ h, D z h) := by
    refine t.exObj ?_
    intro Y Δ u π m h f
    refine (Test.ofDef (on_def H (x := h) (y := fun _ => NatPlus.wObj H) (f.term H)
      (Term.const H (.old H.shared)))).and ?_
    refine (Test.ofDef (at_def H (g := h) (j := fun _ => ⊥) (r := y ∘ π) (f.term H)
      (Term.const H (.old (OldInduction.old H ⊥).property)) ((m.var r).term H))).and ?_
    refine Test.and (u.allNum ?_) (u.allNum ?_)
    · intro Z Θ v ρ n i a
      refine v.allObj ?_
      intro W Λ _ σ k b c
      refine (Test.ofDef (at_def H (g := h ∘ ρ ∘ σ) (j := i ∘ σ) (r := b)
        (((n.trans k).var f).term H) ((k.var a).term H) (c.term H))).imp ?_
      exact (lift₁ (x := b) w c).and (lift₂ (x := b) (y := x ∘ π ∘ ρ ∘ σ) q.same c ((m.trans (n.trans k)).var l))
    intro Z Θ v ρ n i a
    refine v.allNum ?_
    intro W Λ s σ k j b
    refine (Test.ofDef (Def.mem ((k.var a).term H) (b.term H))).imp (s.allObj ?_)
    intro A Φ t₁ τ m₁ r₁ d₁
    refine t₁.allObj ?_
    intro B₁ Ξ _ υ m₂ r₂ d₂
    let p := m₁.trans m₂
    have gh := (((n.trans k).trans p).var f).term H
    refine (Test.ofDef (at_def H (g := h ∘ ρ ∘ σ ∘ τ ∘ υ) (j := i ∘ σ ∘ τ ∘ υ) (r := r₁ ∘ υ)
      gh (((k.trans p).var a).term H) ((m₂.var d₁).term H))).imp ?_
    exact (Test.ofDef (at_def H (g := h ∘ ρ ∘ σ ∘ τ ∘ υ) (j := j ∘ τ ∘ υ) (r := r₂)
      gh ((p.var b).term H) (d₂.term H))).imp (lift₂ (x := r₂) (y := r₁ ∘ υ) q.key d₂ (m₂.var d₁))
  refine d.congr ?_
  intro z
  constructor
  · rintro ⟨f,dom,start,mem,lt⟩
    choose v atV uniq using fun i => dom.2 _ (NatPlus.mem H i)
    have rep : Represents H f v := ⟨dom,fun i a =>
      ⟨fun h => (uniq i a h).symm,fun h => h ▸ atV i⟩⟩
    exact ⟨v,⟨by rw [P.adm];exact ⟨f,rep⟩,fun i => mem i _ (atV i),
      fun {i j} h => lt i j h _ _ (atV i) (atV j)⟩,(rep.2 _ _).mp start⟩
  rintro ⟨v,⟨adm,mem,lt⟩,eq⟩
  rw [P.adm] at adm
  obtain ⟨h,onD,read⟩ := adm
  refine ⟨h,onD,(read _ _).mpr eq,fun i a u => ?_,fun i j l a b m n => ?_⟩
  · rw [← (read _ _).mp u];exact mem i
  rw [← (read _ _).mp m,← (read _ _).mp n]
  exact lt l

theorem opt (l : Var Γ (old ∘ x)) (r : Var Γ (old ∘ y)) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    Test M.toHeadData Γ (fun z => (greedy P.D P.p (P.base (view V g) e) ((P.raw e).name (x z))).root (y z)) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) P.h
  refine (q.bad w t l r).and (t.allObj ?_)
  intro Y Δ u π m b d
  exact (q.bad w u (x := x ∘ π) (y := b) (m.var l) d).imp
    (lift₂ (x := y ∘ π) (y := b) q.rank (m.var r) d)

theorem step {a : X → Old V} (l : Var Γ (old ∘ x)) (r : Var Γ (old ∘ y)) (s : Var Γ (old ∘ a)) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    Test M.toHeadData Γ (fun z => (greedy P.D P.p (P.base (view V g) e) ((P.raw e).name (x z))).step (a z) (y z)) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) P.h
  refine ((q.bad w t l r).and (lift₂ (x := y) (y := a) q.key r s)).and (t.allObj ?_)
  intro Y Δ u π m b d
  exact ((q.bad w u (x := x ∘ π) (y := b) (m.var l) d).and
    (lift₂ (x := b) (y := a ∘ π) q.key d (m.var s))).imp
    (lift₂ (x := y ∘ π) (y := b) q.rank (m.var r) d)

theorem hit (l : Var Γ (old ∘ x)) :
    Test M.toHeadData Γ (fun z => P.hit (P.base (view V g) e) ((P.raw e).name (x z)) (x z)) := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  obtain ⟨s,hs⟩ := RowMatrix.succ_graph P.names.frame P.h
  unfold Setup.hit Occurs R5WChoose.Rule.Reach
  refine t.exNum ?_
  intro Y Δ v π m i j
  refine v.exObj ?_
  intro Z Θ u ρ n h f
  refine Test.and (u.allNum ?_) (Test.ofDef (at_def H (g := h) (j := i ∘ ρ) (r := x ∘ π ∘ ρ)
    (f.term H) ((n.var j).term H) (((m.trans n).var l).term H)))
  intro W Λ r σ k o d
  refine r.allObj ?_
  intro A Ξ r₀ τ m₀ y a
  let p := k.trans m₀
  have j₀ := at_def H (g := h ∘ σ ∘ τ) (j := o ∘ τ) (r := y) ((p.var f).term H)
    ((m₀.var d).term H) (a.term H)
  have z : Def H Ξ (fun b => o (τ b) = P.A.zero) :=
    (Def.eq ((m₀.var d).term H) (Term.const H (.old (OldInduction.old H P.A.zero).property))).congr
      fun _ => Subtype.val_inj
  refine (Test.ofDef j₀).imp (((Test.ofDef z).imp ?_).and (r₀.allNum ?_))
  · exact q.opt w r₀ (x := x ∘ π ∘ ρ ∘ σ ∘ τ) (y := y) (((m.trans n).trans p).var l) a
  intro B Φ t₁ υ m₁ b c
  have succ : Def H Φ (fun r => P.A.S (b r) = o (τ (υ r))) :=
    (Def.entry (Term.const H (.old s.property)) (c.term H) ((m₁.var (m₀.var d)).term H)).congr
      fun _ => (hs _ _).trans eq_comm
  refine (Test.ofDef succ).imp (t₁.exObj ?_)
  intro D Ω t₂ η m₂ a₂ c₂
  let p' := m₁.trans m₂
  refine (Test.ofDef (at_def H (g := h ∘ σ ∘ τ ∘ υ ∘ η) (j := b ∘ η) (r := a₂)
    (((p.trans p').var f).term H) ((m₂.var c).term H) (c₂.term H))).and ?_
  exact q.step w t₂ (x := x ∘ π ∘ ρ ∘ σ ∘ τ ∘ υ ∘ η) (y := y ∘ υ ∘ η) (a := a₂)
    (((m.trans n).trans (p.trans p')).var l) (p'.var a) c₂
end Inputs
end R5WArrivals
