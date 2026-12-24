import R5WEarlyStage

/-! 允许时间改变的比较、坏首项、最优轨道和后向证书。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5WEarly
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {g : U}
  {P : Setup C M.toHeadData n K S} {e : Num V → E} {W : Num V → Old V → Prop}

structure Panel (M : Thin.Model true (n+1) V) (P : Setup C M.toHeadData n K S) (g : U)
    (e : Num V → E) (W : Num V → Old V → Prop) : Prop where
  fixed : ∀ i, Inputs M P (e i)
  base : Stage M.toHeadData (up {nat} old) (W ∘ Prod.fst)
    (fun z => (P.base (view V g) (e z.1)).member z.2)
  key : Def M.toHeadData (up (up {nat} old) old)
    (fun z => (P.raw (e z.1.1)).key z.1.2 < (P.raw (e z.1.1)).key z.2)
  named : Def M.toHeadData (up (up {nat} old) (mark (H := M.toHeadData)))
    (fun z => (P.raw (e z.1.1)).name z.1.2 = ↑z.2)

namespace Panel
variable (q : Panel M P g e W) (t : Frame M.toHeadData Γ) {i : X → Num V}
  (w : Var Γ (nat ∘ i)) {x y : X → Old V}
include q w

theorem namedAt {a : X → O M.toHeadData} (l : Var Γ (old ∘ x)) (r : Var Γ (mark ∘ a)) :
    Stage M.toHeadData Γ (W ∘ i) (fun z => (P.raw (e (i z))).name (x z) = ↑(a z)) := by
  apply Stage.ofDef
  apply q.named.comp (fun z => ((i z,x z),a z))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,h⟩,rfl⟩⟩,rfl⟩)
  · exact r.term _
  · exact l.term _
  obtain rfl : j = nat := h
  exact w.term _

theorem less (l : Var Γ (old ∘ x)) (r : Var Γ (old ∘ y)) :
    Stage M.toHeadData Γ (W ∘ i) (fun z => (P.raw (e (i z))).key (x z) < (P.raw (e (i z))).key (y z)) := by
  apply Stage.ofDef
  apply q.key.comp (fun z => ((i z,x z),y z))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,h⟩,rfl⟩⟩,rfl⟩)
  · exact r.term _
  · exact l.term _
  obtain rfl : j = nat := h
  exact w.term _

theorem mem (l : Var Γ (old ∘ x)) :
    Stage M.toHeadData Γ (W ∘ i) (fun z => (P.base (view V g) (e (i z))).member (x z)) := by
  apply q.base.comp (fun z => (i z,x z))
  rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
  · exact l
  obtain rfl : j = nat := h
  exact w

include t
theorem bot (l : Var Γ (old ∘ x)) :
    Stage M.toHeadData Γ (W ∘ i) (fun z => (P.raw (e (i z))).name (x z) = ⊥) := by
  refine Stage.congr (P := fun z => ¬∃ a : O M.toHeadData, (P.raw (e (i z))).name (x z) = ↑a)
    (Stage.neg (t.exOrd ?_)) ?_
  · intro Y Δ _ π m a d
    exact q.namedAt (m.var w) (m.var l) d
  intro z
  cases (P.raw (e (i z))).name (x z) using WithBot.recBotCoe <;> simp

theorem le (l : Var Γ (old ∘ x)) (r : Var Γ (old ∘ y)) :
    Stage M.toHeadData Γ (W ∘ i) (fun z => (P.raw (e (i z))).name (x z) ≤ (P.raw (e (i z))).name (y z)) := by
  let H := M.toHeadData
  refine Stage.congr (P := fun z => (P.raw (e (i z))).name (x z) = ⊥ ∨ ∃ a b : O H,
    (P.raw (e (i z))).name (x z) = ↑a ∧ (P.raw (e (i z))).name (y z) = ↑b ∧ ¬ b < a)
    ((q.bot t w l).or (t.exOrd ?_)) ?_
  · intro Y Δ u π m a d
    refine u.exOrd ?_
    intro Z Θ _ ρ k b f
    have v := m.trans k
    exact (q.namedAt (v.var w) (v.var l) (k.var d)).and
      ((q.namedAt (v.var w) (v.var r) f).and (.ofDef (Def.mem (f.term H) ((k.var d).term H)).neg))
  intro z
  cases (P.raw (e (i z))).name (x z) using WithBot.recBotCoe <;>
    cases (P.raw (e (i z))).name (y z) using WithBot.recBotCoe <;> simp

theorem same (l : Var Γ (old ∘ x)) (r : Var Γ (old ∘ y)) :
    Stage M.toHeadData Γ (W ∘ i) (fun z => (P.raw (e (i z))).name (x z) = (P.raw (e (i z))).name (y z)) :=
  ((q.le t w l r).and (q.le t w r l)).congr fun _ => le_antisymm_iff.symm

open R5WFreeze.Safe (at_def on_def)
theorem bad (l : Var Γ (old ∘ x)) (r : Var Γ (old ∘ y)) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    Stage M.toHeadData Γ (W ∘ i) (fun z => (P.base (view V g) (e (i z))).bad P.D ((P.raw (e (i z))).name (x z)) (y z)) := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  let B := fun z => P.base (view V g) (e (i z))
  let D := fun (z : X) (h : Old V) => Graph.OnDomain (part V) h (NatPlus.wObj H) ∧ At H h ⊥ (y z) ∧
    (∀ i a, At H h i a → (B z).member a ∧ (B z).name a = (B z).name (x z)) ∧
    ∀ i j, i < j → ∀ a b, At H h i a → At H h j b → (B z).key b < (B z).key a
  have d : Stage H Γ (W ∘ i) (fun z => ∃ h, D z h) := by
    refine t.exObj ?_
    intro Y Δ u π m h f
    refine (Stage.ofDef (on_def H (x := h) (y := fun _ => NatPlus.wObj H) (f.term H)
      (Term.const H (.old H.shared)))).and ?_
    refine (Stage.ofDef (at_def H (g := h) (j := fun _ => ⊥) (r := y ∘ π) (f.term H)
      (Term.const H (.old (OldInduction.old H ⊥).property)) ((m.var r).term H))).and ?_
    refine Stage.and (u.allNum ?_) (u.allNum ?_)
    · intro Z Θ v ρ n i a
      refine v.allObj ?_
      intro W Λ t₀ σ k b c
      refine (Stage.ofDef (at_def H (g := h ∘ ρ ∘ σ) (j := i ∘ σ) (r := b)
        (((n.trans k).var f).term H) ((k.var a).term H) (c.term H))).imp ?_
      exact (q.mem ((m.trans (n.trans k)).var w) c).and (q.same t₀ ((m.trans (n.trans k)).var w) c ((m.trans (n.trans k)).var l))
    intro Z Θ v ρ n i a
    refine v.allNum ?_
    intro W Λ s σ k j b
    refine (Stage.ofDef (Def.mem ((k.var a).term H) (b.term H))).imp (s.allObj ?_)
    intro A Φ t₁ τ m₁ r₁ d₁
    refine t₁.allObj ?_
    intro B₁ Ξ _ υ m₂ r₂ d₂
    let p := m₁.trans m₂
    have gh := (((n.trans k).trans p).var f).term H
    refine (Stage.ofDef (at_def H (g := h ∘ ρ ∘ σ ∘ τ ∘ υ) (j := i ∘ σ ∘ τ ∘ υ) (r := r₁ ∘ υ)
      gh (((k.trans p).var a).term H) ((m₂.var d₁).term H))).imp ?_
    exact (Stage.ofDef (at_def H (g := h ∘ ρ ∘ σ ∘ τ ∘ υ) (j := j ∘ τ ∘ υ) (r := r₂)
      gh ((p.var b).term H) (d₂.term H))).imp (q.less (((m.trans (n.trans k)).trans p).var w) d₂ (m₂.var d₁))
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
    Stage M.toHeadData Γ (W ∘ i) (fun z => (greedy P.D P.p (P.base (view V g) (e (i z))) ((P.raw (e (i z))).name (x z))).root (y z)) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) P.h
  refine (q.bad t w l r).and (t.allObj ?_)
  intro Y Δ u π m b d
  exact (q.bad u (m.var w) (x := x ∘ π) (y := b) (m.var l) d).imp
    (Stage.ofTest (lift₂ (x := y ∘ π) (y := b) (q.fixed P.A.zero).rank (m.var r) d))

theorem step {a : X → Old V} (l : Var Γ (old ∘ x)) (r : Var Γ (old ∘ y)) (s : Var Γ (old ∘ a)) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) P.h
    Stage M.toHeadData Γ (W ∘ i) (fun z => (greedy P.D P.p (P.base (view V g) (e (i z))) ((P.raw (e (i z))).name (x z))).step (a z) (y z)) := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) P.h
  refine ((q.bad t w l r).and (q.less w r s)).and (t.allObj ?_)
  intro Y Δ u π m b d
  exact ((q.bad u (m.var w) (x := x ∘ π) (y := b) (m.var l) d).and
    (q.less (m.var w) d (m.var s))).imp
    (Stage.ofTest (lift₂ (x := y ∘ π) (y := b) (q.fixed P.A.zero).rank (m.var r) d))

theorem hit (l : Var Γ (old ∘ x)) :
    Stage M.toHeadData Γ (W ∘ i) (fun z => P.hit (P.base (view V g) (e (i z))) ((P.raw (e (i z))).name (x z)) (x z)) := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  obtain ⟨s,hs⟩ := RowMatrix.succ_graph P.names.frame P.h
  unfold Setup.hit Occurs R5WChoose.Rule.Reach
  refine t.exNum ?_
  intro Y Δ v π m i j
  refine v.exObj ?_
  intro Z Θ u ρ n h f
  refine Stage.and (u.allNum ?_) (Stage.ofDef (at_def H (g := h) (j := i ∘ ρ) (r := x ∘ π ∘ ρ)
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
  refine (Stage.ofDef j₀).imp (((Stage.ofDef z).imp ?_).and (r₀.allNum ?_))
  · exact q.opt r₀ (((m.trans n).trans p).var w) (x := x ∘ π ∘ ρ ∘ σ ∘ τ) (y := y) (((m.trans n).trans p).var l) a
  intro B Φ t₁ υ m₁ b c
  have succ : Def H Φ (fun r => P.A.S (b r) = o (τ (υ r))) :=
    (Def.entry (Term.const H (.old s.property)) (c.term H) ((m₁.var (m₀.var d)).term H)).congr
      fun _ => (hs _ _).trans eq_comm
  refine (Stage.ofDef succ).imp (t₁.exObj ?_)
  intro D Ω t₂ η m₂ a₂ c₂
  let p' := m₁.trans m₂
  refine (Stage.ofDef (at_def H (g := h ∘ σ ∘ τ ∘ υ ∘ η) (j := b ∘ η) (r := a₂)
    (((p.trans p').var f).term H) ((m₂.var c).term H) (c₂.term H))).and ?_
  exact q.step t₂ (((m.trans n).trans (p.trans p')).var w) (x := x ∘ π ∘ ρ ∘ σ ∘ τ ∘ υ ∘ η) (y := y ∘ υ ∘ η) (a := a₂)
    (((m.trans n).trans (p.trans p')).var l) (p'.var a) c₂
end Panel
end R5WEarly
