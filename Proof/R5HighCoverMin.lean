import R5HighCoverBase

/-! 任意旧集上的传递关系，若无极小元就有实际旧降列。按旧枚举的首次可行指标前进。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5HighCover
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HullTriangle R5WChoose R5WDescent R5WFreeze
open BoundedDef (up)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {A : Raw (Tests V)}
  {Γ : Set (X → U)}

def below (H : HeadData V) (f r x : Old V) (i : Num V) :=
  ∃ y, At H f i y ∧ Graph.Entry (part V) r y x

def pick (H : HeadData V) (f r x y : Old V) :=
  ∃ i, At H f i y ∧ Graph.Entry (part V) r y x ∧ ∀ j, smallLt H j i → ¬below H f r x j

section
open Bare.Endpoint.Local
variable (f r : Old V)

theorem below_def {x : X → Old V} {i : X → Num V} (u : Term H Γ (old ∘ x)) (v : Term H Γ (nat ∘ i)) :
    Def H Γ (fun z => below H f r (x z) (i z)) := by
  refine Safe.exOld H ?_
  intro Y Δ π m y t
  exact (Safe.entry_old_def (z:=fun _ => f) (x:=OldInduction.old H ∘ i ∘ π) (y:=y)
    (.const H (.old f.property)) (m.term v) t).and (Safe.entry_old_def (z:=fun _ => r) (x:=y) (y:=x ∘ π)
      (.const H (.old r.property)) t (m.term u))

theorem pick_def (H : HeadData V) : Def H (up {old} old) (fun z => pick H f r z.1 z.2) := by
  have t : Term H {old} (old (V:=V)) := .inl rfl
  refine Safe.exN H ?_
  intro Y Δ π m i l
  have x := m.term (t.fst old)
  have y := m.term (Term.snd H _ _)
  refine (Safe.entry_old_def (z:=fun _ => f) (x:=OldInduction.old H ∘ i) (y:=Prod.snd ∘ π)
    (.const H (.old f.property)) l y).and ((Safe.entry_old_def (z:=fun _ => r)
      (x:=Prod.snd ∘ π) (y:=Prod.fst ∘ π) (.const H (.old r.property)) y x).and ?_)
  exact ((Def.mem (Term.snd H _ _) (l.fst nat)).imp (below_def f r (x:=Prod.fst ∘ π ∘ Prod.fst)
    (i:=Prod.snd) (x.fst nat) (Term.snd H _ _)).neg).all (numbers H)
end

open BoundedDef

theorem orbit (B : R5HighFuse.Base H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (s r : Old V) (non : ∃ x, Mem (part V) x s)
    (move : ∀ x, Mem (part V) x s → ∃ y, Mem (part V) y s ∧ Graph.Entry (part V) r y x)
    (tr : ∀ x y z, Graph.Entry (part V) r y x → Graph.Entry (part V) r z y → Graph.Entry (part V) r z x) :
    ∃ d, Admissible H d ∧ (∀ i, Mem (part V) (d i) s) ∧
      ∀ i j, smallLt H i j → Graph.Entry (part V) r (d j) (d i) := by
  letI := numOrder H
  obtain ⟨f,dom,sur⟩ := B.hc (NatPlus.wObj H) ((H.nameOmega _).mpr rfl) s non
  obtain ⟨g,eg⟩ := R5HighRoot.restrict (P:=pick H f r) (pick_def f r H) s
  have uniq (x) (mx : Mem (part V) x s) : ∃! y, Graph.Entry (part V) g x y := by
    obtain ⟨y,my,l⟩ := move x mx
    obtain ⟨k,m⟩ := (sur y).mp my
    obtain ⟨j,rfl⟩ := NatPlus.numbers H k (dom.domain m)
    have low : Def V {nat} (below H f r x) :=
      (below_def f r (Γ:={nat}) (x:=fun _ => x) (i:=id) (.const H (.old x.property)) (.inl rfl)).forget
    obtain ⟨i,⟨z,u,v⟩,first⟩ := leastNum H low ⟨j,y,m,l⟩
    refine ⟨z,(eg _ _).mpr ⟨mx,(sur z).mpr ⟨_,u⟩,i,u,v,first⟩,fun w a => ?_⟩
    obtain ⟨_,_,n,p,q,b⟩ := (eg _ _).mp a
    rcases lt_trichotomy n i with t|rfl|t
    · exact (first n t ⟨w,p,q⟩).elim
    · exact dom.single p u
    exact (b i t ⟨z,u,v⟩).elim
  obtain ⟨a,ma⟩ := non
  let L := Rule.mk (fun z => z = a) (Graph.Entry (part V) g)
  have inside (i x) (e : L.Reach H A i x) : Mem (part V) x s := by
    obtain ⟨_,t,b⟩ := e
    rcases h.pred i with rfl|⟨j,rfl⟩
    · exact (show x = a from (t _ _ b).1 rfl).symm ▸ ma
    obtain ⟨_,_,q⟩ := (t _ _ b).2 _ rfl
    exact ((eg _ _).mp q).2.1
  have low {Z : Type} {Δ : Set (Z → U)} {j : Z → Num V} {z : Z → Old V}
      (u : Term Δ (nat ∘ j)) (v : Term Δ (old ∘ z)) : Def V Δ (fun x => L.Reach H A (j x) (z x)) := by
    refine Rule.low (r := fun _ => L) ?_ B.names h (i := j) (y := z) u v
    exact ⟨eq_old_def (x := Prod.snd) (y := fun _ => a) (Term.snd _ _) (Term.const _),
      entry_old_def (H := H) (z := fun _ => g) (x := fun z : (Z × Old V) × Old V => z.1.2) (y := Prod.snd)
        (Term.const _) ((Term.snd _ _).fst _) (Term.snd _ _)⟩
  obtain ⟨d,v,w,_,step⟩ := L.run B.names h @low ⟨a,rfl,fun _ e => e⟩ (fun i x e => uniq x (inside i x e))
  refine ⟨d,old_run B.names h a g d w,fun i => inside i _ ((w _ _).mpr rfl),?_⟩
  have edge (i) : Graph.Entry (part V) r (d (A.S i)) (d i) := by
    obtain ⟨_,_,_,_,l,_⟩ := (eg _ _).mp (step i)
    exact l
  refine strictThrough B.names h (R:=fun i j => Graph.Entry (part V) r (d j) (d i)) ?_ edge
    (fun _ _ _ => tr _ _ _)
  intro i
  refine Eval.bind v (olds H) (S:=fun z => Graph.Entry (part V) r z.2 (d i)) ?_
  exact entry_old_def (H:=H) (z:=fun _ => r) (x:=Prod.snd) (y:=fun _ => d i)
    (Term.const _) (Term.snd _ _) (Term.const _)
end R5HighCover
