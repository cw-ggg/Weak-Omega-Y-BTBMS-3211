import R5WSampleMiddle

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WSample
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {A : Raw (Tests V)} {d : Num V → Old V}
open R5WChart
variable {n : ℕ} {M : Thin.Model true (n+1) V} {K S X : Type} [LinearOrder K]
  {F : Source M.toHeadData n X} {D : Five M.toHeadData (n+2)}
  {P : Setup (events F D) M.toHeadData n K S} {t : Event F} {g : U}

/-- A strict relation on old objects is tested only on old sets of objects. -/
def MinimalOnSets (R : Old V → Old V → Prop) :=
  ∀ s : Old V, (∃ x, Mem (part V) x s) →
    ∃ x, Mem (part V) x s ∧ ∀ y, Mem (part V) y s → ¬ R y x

theorem low_min (names : BareRun.Named M.toHeadData)
    {R : Old V → Old V → Prop} (low : Def V (up {old} old) (fun z => R z.1 z.2))
    (sq : OnSquares M R) (wf : MinimalOnSets R) {Q : Old V → Prop} (test : Def V {old} Q)
    (ne : ∃ x, Q x) : ∃ x, Q x ∧ ∀ y, Q y → ¬ R y x := by
  let H := M.toHeadData
  obtain ⟨x,hx⟩ := ne
  let step := fun u v => ∃ i j : Old V, i.val = u ∧ j.val = v ∧ Q j ∧ R j i
  have small : Small V step := by
    intro X Γ u v a b
    refine HullTriangle.exOld H ?_
    intro Y Δ π p i l
    refine HullTriangle.exOld H ?_
    intro Z Θ ρ t j m
    refine (Def.eq (t.term l) ((p.trans t).term a)).and ((Def.eq m ((p.trans t).term b)).and
      ((test.comp j (by rintro _ rfl; exact m)).and ?_))
    apply low.comp (fun z => (j z,i (ρ z)))
    rintro _ (rfl|⟨⟨k,hk⟩,rfl⟩)
    · exact t.term l
    obtain rfl : k = old := hk
    exact m
  obtain ⟨δ,_,mx,close⟩ := Packet.reflect M names (grid M) step small x
  let b : Old V := ⟨_,Packet.level_old (grid M) δ⟩
  obtain ⟨r,t⟩ := sq.restrict b
  have m : SetRank.Min (part V) b r := by
    intro s sub h
    obtain ⟨i,mi,a⟩ := wf s h
    exact ⟨i,mi,fun j mj f => a j mj ((t _ _).mp f).2.2⟩
  obtain ⟨f,_,total,down⟩ := SetRank.collapse H.model m
  have q : Def V {old (V := V)} (fun z => ∃ i, Mem (part V) i b ∧ Q i ∧ Graph.Entry (part V) f i z) := by
    have a : Term {old} (old (V := V)) := .inl rfl
    refine HullTriangle.exOld H ?_
    intro Y Δ π p i l
    exact (Def.mem l (Term.const _)).and ((test.comp i (by rintro _ rfl;exact l)).and
      (HullTriangle.entry_old_def (H := H) (z := fun _ => f) (x := i) (y := π) (Term.const _) l (p.term a)))
  obtain ⟨u,sub,eq⟩ := q.separate H H.carrier (fun y => (H.old _).mp y.property)
  obtain ⟨o,_,h⟩ := total x mx
  obtain ⟨z,l,minimal⟩ := regular H u ⟨o.val,(eq o).mpr ⟨_,mx,hx,h⟩⟩
  let v : Old V := ⟨z,(H.old _).mpr (sub _ l)⟩
  obtain ⟨i,mi,qi,fi⟩ := (eq v).mp l
  refine ⟨i,qi,fun j qj less => ?_⟩
  obtain ⟨_,mb,i',j',ei,rfl,q',r'⟩ := close _ mi
    ⟨_,(H.old _).mp j.property,i,j,rfl,rfl,qj,less⟩
  obtain rfl : i' = i := Subtype.ext ei
  obtain ⟨y,_,fy⟩ := total j' mb
  exact minimal _ ((down _ _ fi y).mpr ⟨_,mb,(t _ _).mpr ⟨mb,mi,r'⟩,fy⟩)
    ((eq y).mpr ⟨_,mb,q',fy⟩)

/-- Delete all candidates containing one record, and require a real deletion. -/
def Prune (w s' s : Old V) :=
  (∀ x, Mem (part V) x s → Mem (part V) x w) ∧
  ∃ y, (∃ x, Mem (part V) x s ∧ Mem (part V) y x) ∧
    ∀ x, Mem (part V) x s' ↔ Mem (part V) x s ∧ ¬ Mem (part V) y x

theorem prune_test (H : HeadData V) (w : Old V) :
    Bare.Endpoint.Local.Def H (up {old} old) (fun z => Prune w z.1 z.2) := by
  have a : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
  have s := Bare.Endpoint.Local.Term.snd H {old (V := V)} (old (V := V))
  refine (R5WFreeze.Safe.allOld H ?_).and (R5WFreeze.Safe.exOld H ?_)
  · intro Y Δ π l x b
    exact (Bare.Endpoint.Local.Def.mem b (l.term s)).imp
      (Bare.Endpoint.Local.Def.mem b (.const _ (.old w.property)))
  intro X Γ π m y t
  refine (R5WFreeze.Safe.exOld H ?_).and (R5WFreeze.Safe.allOld H ?_)
  · intro Y Δ ρ l x b
    exact (Bare.Endpoint.Local.Def.mem b ((m.trans l).term s)).and
      (Bare.Endpoint.Local.Def.mem (l.term t) b)
  intro Y Δ ρ l x b
  exact (Bare.Endpoint.Local.Def.mem b ((m.trans l).term (a.fst old))).iff
    ((Bare.Endpoint.Local.Def.mem b ((m.trans l).term s)).and
      (Bare.Endpoint.Local.Def.mem (l.term t) b).neg)

/-- Every low property of records can be imposed simultaneously on all
members of each candidate, if the envelope admits no endless deletions. -/
theorem prune (names : BareRun.Named M.toHeadData) (w : Old V) (wf : MinimalOnSets (Prune w))
    {L : Old V → Prop} (p : Def V {old} L) :
    ∃ s : Old V, ∀ x, Mem (part V) x s ↔ Mem (part V) x w ∧
      ∀ y, Mem (part V) y x → L y := by
  let H := M.toHeadData
  let good := fun x => ∀ y, Mem (part V) y x → L y
  let Q := fun s => (∀ x, Mem (part V) x s → Mem (part V) x w) ∧
    ∀ x, Mem (part V) x w → good x → Mem (part V) x s
  have test : Def V {old} Q := by
    have a : Term {old} (old (V := V)) := .inl rfl
    refine (HullTriangle.allOld H ?_).and (HullTriangle.allOld H ?_)
    · intro X Γ i m x b
      exact (Def.mem b (m.term a)).imp (Def.mem b (.const _))
    intro X Γ i m x b
    refine (Def.mem b (.const _)).imp (Def.imp (HullTriangle.allOld H ?_) (Def.mem b (m.term a)))
    intro Y Δ π l y c
    exact (Def.mem c (l.term b)).imp (p.comp y (by rintro _ rfl; exact c))
  have r := prune_test H w
  obtain ⟨s,⟨sub,keep⟩,minimal⟩ := low_min names (R := Prune w) r.forget
    (R5WFreeze.Safe.square r) wf test ⟨w,fun _ h => h,fun _ h _ => h⟩
  refine ⟨s,fun x => ⟨fun m => ⟨sub x m,fun y my => ?_⟩,fun k => keep _ k.1 k.2⟩⟩
  by_contra no
  obtain ⟨u,e⟩ := H.model.separate (.neg (bel 6 0)) (.neg (.mem _ _))
    (by simp [bel,Formula.free]) (update (fun _ => s) 6 y) (fun _ _ => False)
  simp (disch := decide) only [bel,Formula.Real,update_self,update_of_ne] at e
  exact minimal u ⟨fun z l => sub _ ((e z).mp l).1,fun z l a =>
    (e z).mpr ⟨keep _ l a,fun hy => no (a y hy)⟩⟩ ⟨sub,y,⟨x,m,my⟩,e⟩
end R5WSample
