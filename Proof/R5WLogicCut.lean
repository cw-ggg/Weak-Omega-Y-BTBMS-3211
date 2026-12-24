import R4ReverseRecursion
import OneYTruth.Gap.HistoryRoom

/-! Reflection to actual levels of a packet below its old height. -/
set_option autoImplicit false
namespace R5WLogic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open BoundedDef PacketTower HullClosure Levels.History
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k i : ℕ}
  {N : Num V} {ex : Bool} {a b c d f : U}

def Small (V : ℕ → U → U → Prop) (R : U → U → Prop) :=
  ∀ {X : Type} {Γ : Set (X → U)} {x y : X → U}, Term Γ x → Term Γ y →
    Def V Γ (fun z => R (x z) (y z))

/-- Collection indexed by an arbitrary old set. The relation can be partial. -/
theorem collect_set (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (a : Old V) (R : U → U → Prop) (p : Small V R) :
    ∃ b : Old V, ∀ z, Mem V z a.val → (∃ y, Mem V y M.carrier ∧ R z y) →
      ∃ y, Mem V y b.val ∧ R z y := by
  let H := M.toHeadData
  by_cases ne : ∃ z, Mem (part V) z a
  · obtain ⟨g,f,t⟩ := M.hc (NatPlus.wObj H) ((H.nameOmega _).mpr rfl) a ne
    let P := fun (n : Num V) (u : Old V) => ∃ z : Old V, Graph.Entry V g.val n.val z.val ∧
      ((∃ y, Mem V y H.carrier ∧ R z.val y) → R z.val u.val)
    have small : Def V (up {nat} old) (fun w => P w.1 w.2) := by
      let Γ := up {nat (V := V)} (old (V := V))
      let x := Term.snd Γ (old (V := V))
      let l : Term {nat} (nat (V := V)) := .inl rfl
      exact ((Def.entry (Term.const g.val) ((l.fst old).fst old) x).and
        ((exists_mem (Term.const H.carrier) (p (x.fst id) (Term.snd _ _))).imp
          (p x ((Term.snd _ _).fst old)))).ex (olds H)
    have ok (n) : ∃ y, P n y := by
      obtain ⟨z,q,_⟩ := f.2 _ (NatPlus.mem H n)
      have e := (Image.entry_part H _ _ _).mp q
      by_cases h : ∃ y, Mem V y H.carrier ∧ R z.val y
      · obtain ⟨y,m,r⟩ := h
        exact ⟨⟨_,(H.old _).mpr m⟩,z,e,fun _ => r⟩
      exact ⟨a,z,e,fun l => (h l).elim⟩
    obtain ⟨b,hb⟩ := R4ReverseRecursion.collect M names P small ok
    refine ⟨b,fun z mz q => ?_⟩
    let u : Old V := ⟨_,H.closed a.property mz⟩
    obtain ⟨x,m⟩ := (t u).mp mz
    obtain ⟨n,rfl⟩ := NatPlus.numbers H x (f.domain m)
    obtain ⟨y,my,v,r,s⟩ := hb n
    have e := f.single m ((Image.entry_part H _ (OldInduction.old H n) v).mpr r)
    exact ⟨_,my,show R u.val y.val from e.symm ▸ s (e ▸ q)⟩
  exact ⟨a,fun z m => (ne ⟨⟨z,H.closed a.property m⟩,m⟩).elim⟩

def OpenLimit (V : ℕ → U → U → Prop) (a : U) :=
  ∀ z, Mem V z a → ∃ y, Mem V y a ∧ Mem V z y

namespace Packet
variable (D : Data H k N)

theorem top : Levels.Through V D.c H.height := by
  obtain ⟨w,p⟩ := word_exists H k
  obtain ⟨_,_,m,_⟩ := D.rank N.val (.inr rfl) p
  obtain ⟨x,y⟩ := D.stage _ m
  exact .inl (D.run.1.1 _ y _ x)

theorem low (z : Cut H) : Levels.Through V D.c (label z) :=
  .inl ((top D).down D.run.1 z.property.2)

theorem before (m : Levels.Through V D.c a) (lim : OpenLimit V a)
    (ne : ∃ y, Mem V y a) (h : Mem V b (D.L a)) : ∃ i, Mem V i a ∧ Mem V b (D.L i) := by
  obtain ⟨_,_,r⟩ := D.rows _ m
  have no : ¬∃ i, Levels.Before V i a := by
    rintro ⟨i,l,q⟩
    obtain ⟨j,p,t⟩ := lim i l
    rcases q _ p with w|rfl
    · exact irreflexive H _ ((m.ord D.run.1).2 _ p _ t _ w)
    exact irreflexive H _ t
  obtain ⟨_,_,_,_,f,_⟩ := D.run.2.2.2.1 _ _ _ _ r
  obtain ⟨i,e,_,_,_,q,x⟩ := (f ⟨fun t => t _ ne.choose_spec,no⟩ b).mp h
  exact ⟨i,e,D.unique q ▸ x⟩

theorem room (m : Levels.Through V D.c a) (lim : OpenLimit V a)
    (ne : ∃ y, Mem V y a) : Room V (D.L a) := by
  intro x y mx my
  obtain ⟨u,mu,p⟩ := before D m lim ne mx
  obtain ⟨v,mv,q⟩ := before D m lim ne my
  have o := m.ord D.run.1
  have joint : ∃ z, Mem V z a ∧ Mem V x (D.L z) ∧ Mem V y (D.L z) := by
    by_cases l : Mem V u v
    · exact ⟨v,mv,D.nested _ _ l (.inl (m.down D.run.1 mv)) _ p,q⟩
    by_cases r : Mem V v u
    · exact ⟨u,mu,p,D.nested _ _ r (.inl (m.down D.run.1 mu)) _ q⟩
    obtain rfl := HeadClock.compareIn H o mu mv l r
    exact ⟨_,mu,p,q⟩
  have next (z) (l : Mem V z a) : ∃ w, Mem V w a ∧ Levels.Before V z w := by
    obtain ⟨w,n,t⟩ := lim _ l
    obtain ⟨b,h,e⟩ := PacketTower.succ H (PairLex.member_ord o n) t
    exact ⟨b,h.elim (o.1 _ n _) (fun e => e.symm ▸ n),e⟩
  obtain ⟨z,l,k,r⟩ := joint
  obtain ⟨i,s,d⟩ := next _ l
  obtain ⟨j,t,e⟩ := next _ s
  exact ⟨_,_,_,k,r,D.step (.inl (m.down D.run.1 s)) d,D.step (.inl (m.down D.run.1 t)) e,
    D.nested _ _ t m⟩

include D in
theorem head_room : Room V H.carrier := by
  rw [← D.head]
  exact room D (top D) (limit H) ⟨_,omega_below H⟩

theorem above (x : Old V) : ∃ s : Cut H, Mem V x.val (D.L (label s)) := by
  have m : Mem V x.val (D.L H.height) := D.head.symm ▸ (H.old _).mp x.property
  obtain ⟨i,l,t⟩ := before D (top D) (limit H) ⟨_,omega_below H⟩ m
  obtain ⟨s,lt,h⟩ := (chart H).lim _ (max_lt (gamma_lt H) ((old_iff H ⟨i,.inl l⟩).mpr l))
  obtain ⟨q,r⟩ := max_lt_iff.mp h
  let c : Cut H := ⟨s,q,lt⟩
  exact ⟨c,D.nested _ _ r (low D c) _ t⟩

theorem in_head (s : Cut H) : Below V (D.L (label s)) H.carrier := by
  rw [← D.head]
  exact D.nested _ _ s.property.2 (top D)

theorem level_old (s : Cut H) : V 9 (D.L (label s)) (D.L (label s)) := by
  by_cases h : ∃ x, Mem V x (D.L (label s))
  · obtain ⟨x,m⟩ := h
    obtain ⟨j,l,b⟩ := PacketTower.succ H H.height_ord (i := label s) s.property.2
    have e := (D.step ((top D).trans D.run.1 l) b).level H m
    apply (H.old _).mpr
    rw [← D.head]
    rcases l with l|rfl
    · exact D.nested _ _ l (top D) _ e
    exact e
  obtain ⟨z,m,v⟩ := PacketTower.zero H
  have e := Check.ext H (D.L (label s)) z fun u =>
    iff_of_false (fun n => h ⟨u,n⟩) (v u)
  rw [e]
  exact H.closed H.shared m

def Demand (R : U → U → Prop) (x y : Cut H) := x < y ∧
  ∀ z, Mem V z (D.L (label x)) → (∃ w, Mem V w H.carrier ∧ R z w) →
    ∃ w, Mem V w (D.L (label y)) ∧ R z w

theorem demand_def {R : U → U → Prop} (p : Small V R) :
    Def V (up {label} label) (fun t => Demand D R t.1 t.2) := by
  let x := (show Term {label} (label (H:=H)) from .inl rfl).fst (label (H:=H))
  let y := Term.snd {label (H:=H)} (label (H:=H))
  let Γ := up {label (H:=H)} (label (H:=H))
  let a := Term.snd Γ (id : U → U)
  let b := Term.snd (up Γ id) (id : U → U)
  let z := Term.snd (up (up Γ id) id) (id : U → U)
  have e := p (z.fst id) (Term.snd _ _)
  have q := (Def.mem (V:=V) x y).and (atLevel H D.g x (atLevel H D.g (y.fst id)
    (forall_mem (a.fst id) ((exists_mem (Term.const H.carrier) e).imp
      (exists_mem (b.fst id) e)))))
  let F : Family V D.c D.g D.last D.L := ⟨D.run,D.rows⟩
  apply q.congr
  intro t
  apply and_congr Iff.rfl
  constructor
  · rintro ⟨_,m,_,n,v⟩
    obtain rfl := (F.iff (low D t.1)).mp m
    obtain rfl := (F.iff (low D t.2)).mp n
    exact v
  exact fun v => ⟨_,(F.iff (low D t.1)).mpr rfl,_,(F.iff (low D t.2)).mpr rfl,v⟩

/-- Close an actual transitive level under all inhabited fibers of a
bounded relation on the old carrier. -/
theorem reflect (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (D : Data M.toHeadData (i+1) N) (R : U → U → Prop) (p : Small V R) (x : Old V) :
    ∃ δ : Cut M.toHeadData, OpenLimit V (label δ) ∧ Mem V x.val (D.L (label δ)) ∧
      ∀ z, Mem V z (D.L (label δ)) → (∃ w, Mem V w M.carrier ∧ R z w) →
        ∃ w, Mem V w (D.L (label δ)) ∧ R z w := by
  let H := M.toHeadData
  obtain ⟨s,ls⟩ := above D x
  have each (u : Cut H) : ∃ v, Demand D R u v := by
    obtain ⟨b,hb⟩ := collect_set M names ⟨_,level_old D u⟩ R p
    obtain ⟨q,m⟩ := above D b
    obtain ⟨y,l,e⟩ := (chart H).lim _ (max_lt u.property.2 q.property.2)
    obtain ⟨a,b⟩ := max_lt_iff.mp e
    let v : Cut H := ⟨y,u.property.1.trans a,l⟩
    refine ⟨v,a,fun z mz h => ?_⟩
    obtain ⟨w,mw,r⟩ := hb z mz h
    exact ⟨w,D.nested _ _ b (low D v) _ (D.trans _ (low D q) _ m _ mw),r⟩
  obtain ⟨δ,l,c⟩ := R4ReverseRecursion.close_cut M names s (Demand D R)
    (demand_def D p) each (fun _ _ h => h.1)
  have more (z : U) (m : Mem V z (label δ)) : ∃ u v : Cut H,
      Mem V z (label u) ∧ u < v ∧ v < δ ∧ Demand D R u v := by
    have mz := H.height_ord.1 _ δ.property.2 _ m
    let a : Axis H := ⟨z,.inl mz⟩
    have lt : a < δ.val := m
    let y : Cut H := ⟨max s.val a,lt_of_lt_of_le s.property.1 (le_max_left ..),
      max_lt s.property.2 mz⟩
    obtain ⟨u,v,q,t,h,e⟩ := c y (max_lt (show s.val < δ.val from l) lt)
    exact ⟨u,v,lt_of_le_of_lt (le_max_right s.val a) (show y.val < u.val from q),t,h,e⟩
  have lim : OpenLimit V (label δ) := by
    intro z m
    obtain ⟨u,v,n,q,t,_⟩ := more z m
    exact ⟨_,q.trans t,n⟩
  refine ⟨δ,lim,D.nested _ _ l (low D δ) _ ls,fun z mz h => ?_⟩
  obtain ⟨j,mj,p⟩ := before D (low D δ) lim ⟨label s,l⟩ mz
  obtain ⟨u,v,n,_,t,e⟩ := more _ mj
  obtain ⟨w,mw,r⟩ := e.2 _ (D.nested _ _ n (low D u) _ p) h
  exact ⟨w,D.nested _ _ t (low D δ) _ mw,r⟩

#print axioms room
#print axioms reflect
end Packet
#print axioms collect_set
end R5WLogic
