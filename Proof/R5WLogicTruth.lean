import R5WLogicCut

/-! An actual truth row on the head reflects to a lower row. No bound on
formula depth in the metatheory, or on the length of a valuation. -/
set_option autoImplicit false
namespace R5WLogic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open BoundedDef PacketTower HullClosure Levels.History Truth
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {i : ℕ}
  {N : Num V} {ex : Bool} {a b c d e f t s v n : U}

/-- All internal finite lists with entries in a closed transitive level
belong to the level, even if initially exhibited by an outer graph. -/
theorem valuation (H : HeadData V) (tr : Head.Trans V a) (w : Mem V H.omega a)
    (room : Room V a) (dom : Val.Domain V a d) (m : Mem V v d) : Mem V v a := by
  let g := fun z : {x // Mem V x d} => z.val
  have p : Def V {g} (fun z => Mem V z.val a) := Def.mem (.inl rfl) (Term.const _)
  obtain ⟨r,sub,eq⟩ := p.separate H d (fun z => z.property)
  have localVal : Val.Local V a r := by
    refine ⟨fun z h => (dom.1 z).mp (sub _ h),?_,?_⟩
    · obtain ⟨z,l,empty⟩ := dom.2.1
      obtain ⟨x,mx,x0⟩ := H.least.1.1
      obtain rfl := Check.ext H z x fun i => iff_of_false (empty i) (x0 i)
      exact ⟨z,(eq ⟨z,l⟩).mpr (tr _ w _ mx),empty⟩
    intro z mz x mx
    have l := sub _ mz
    obtain ⟨y,ny,h⟩ := dom.2.2 _ l _ mx
    obtain ⟨y',ny',h'⟩ := (room.closed H).append H tr w ((eq ⟨_,l⟩).mp mz) ((dom.1 _).mp l) mx
    obtain rfl := h.unique H h'
    exact ⟨y,(eq ⟨_,ny⟩).mpr ny',h⟩
  exact (eq ⟨_,m⟩).mp (Val.Bounded.full H localVal ((dom.1 _).mp m))

def Witness (H : HeadData V) (d t z x : U) :=
  ∃ q, Mem V q H.carrier ∧ ∃ v, Mem V v d ∧ Graph.Pair V z q v ∧
    ∃ g, Mem V g d ∧ Val.Bounded.Grows V H.omega H.carrier v x g ∧ Graph.Entry V t q g

theorem witness_def (H : HeadData V) (d t : U) : Small V (Witness H d t) := by
  intro X Γ z x a b
  let q := Term.snd Γ (id : U → U)
  let v := Term.snd (up Γ id) (id : U → U)
  let g := Term.snd (up (up Γ id) id) (id : U → U)
  have gd : Def V (up (up (up Γ id) id) id)
      (fun y => Val.Bounded.Grows V H.omega H.carrier y.1.2 (x y.1.1.1) y.2) := by
    let σ := fun i => if i = 8 then fun _ : ((X × U) × U) × U => H.omega else
      if i = 9 then fun _ => H.carrier else if i = 11 then fun y => y.1.2 else
      if i = 12 then fun y => x y.1.1.1 else fun y => y.2
    refine ⟨_,Val.Bounded.grows_small,σ,?_,fun y => ?_⟩
    · intro i
      unfold σ
      split_ifs
      · exact Term.const _
      · exact Term.const _
      · exact v.fst id
      · exact ((b.fst id).fst id).fst id
      exact g
    exact Val.Bounded.grows_real
  exact exists_mem (Term.const H.carrier) (exists_mem (Term.const d)
    ((PacketTower.pair ((a.fst id).fst id) (q.fst id) v).and (exists_mem (Term.const d)
      (gd.and (Def.entry (Term.const t) ((q.fst id).fst id) g)))))

structure Restriction (H : HeadData V) (a d e t : U) : Prop where
  big : RowTest V H.carrier d t
  small : Val.Domain V a e
  sub : Below V a H.carrier
  tr : Head.Trans V a
  omega : Mem V H.omega a
  room : Room V a
  pick : ∀ z, Mem V z a → (∃ x, Mem V x H.carrier ∧ Witness H d t z x) →
    ∃ x, Mem V x a ∧ Witness H d t z x

namespace Restriction
variable (R : Restriction H a d e t)
include R

theorem val_up (m : Mem V v e) : Mem V v d := by
  obtain ⟨n,l,b,r⟩ := (R.small.1 v).mp m
  exact (R.big.1.1 v).mpr ⟨n,l,b,fun i x h => R.sub _ (r i x h)⟩

theorem val_down (m : Mem V v d) (l : Mem V v a) : Mem V v e := by
  obtain ⟨n,p,b,_⟩ := (R.big.1.1 v).mp m
  refine (R.small.1 v).mpr ⟨n,p,b,?_⟩
  rintro i y ⟨z,mz,q⟩
  obtain ⟨u,h,k⟩ := q.coords.mpr (.inr (rfl : y = y))
  exact R.tr _ (R.tr _ (R.tr _ l _ mz) _ h) _ k

theorem some_iff (q : U) (m : Mem V v e) :
    SomeValue V H.carrier d t q v ↔ SomeValue V a e t q v := by
  constructor
  · rintro ⟨x,g,mx,mg,l,f⟩
    obtain ⟨n,_,_,syn⟩ := R.big.admits f
    obtain ⟨q',_,eq,_,_⟩ := Parse.Inside.room_syntax H R.tr R.omega R.room syn
    have mq : Mem V q a := eq ▸ q'.property
    have mv := valuation H R.tr R.omega R.room R.small m
    obtain ⟨z,mz,p⟩ := (R.room.closed H).pair _ _ mq mv
    have fn := (R.big.1.1 v).mp (R.val_up m)
    obtain ⟨y,my,_,_,_,_,b,h,_,r,k⟩ := R.pick z mz
      ⟨x,mx,q,R.sub _ mq,v,R.val_up m,p,g,mg,(Val.Bounded.grows_iff H fn _).mpr l,f⟩
    obtain ⟨rfl,rfl⟩ := p.injective b
    have j := (Val.Bounded.grows_iff H fn _).mp r
    obtain ⟨w,mw,a⟩ := R.small.2.2 _ m _ my
    obtain rfl := j.unique H a
    exact ⟨_,_,my,mw,j,k⟩
  exact fun ⟨x,g,mx,mg,l,f⟩ => ⟨x,g,R.sub _ mx,R.val_up mg,l,f⟩

theorem eval_iff (m : Mem V v e) :
    Truth.Eval V H.carrier d t f v n ↔ Truth.Eval V a e t f v n := by
  unfold Truth.Eval
  exact exists_congr fun q => or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl
    (or_congr Iff.rfl (and_congr Iff.rfl (R.some_iff q m)))))

theorem agree (r : RowTest V a e s) (w : Parse.Well V f n) : Agree V e t s f := by
  obtain ⟨_,b,m,g⟩ := w
  obtain ⟨bad,sep⟩ := separate_bad H b e t s
  by_contra no
  apply Parse.Descent.no_descent H bad ⟨f,(sep _).mpr ⟨m,no⟩⟩
  intro x z
  obtain ⟨p,q⟩ := (sep _).mp z
  by_contra fail
  apply q
  have four (u) (l : Mem V u b) (k : Parse.Descent.Path V 4 x u) : Agree V e t s u :=
    Classical.byContradiction fun j => fail (.inl ⟨u,(sep _).mpr ⟨l,j⟩,k⟩)
  have six (u) (l : Mem V u b) (k : Parse.Descent.Path V 6 x u) : Agree V e t s u :=
    Classical.byContradiction fun j => fail (.inr ⟨u,(sep _).mpr ⟨l,j⟩,k⟩)
  intro v mv
  constructor
  · intro h
    obtain ⟨n,adm⟩ := R.big.admits h
    exact (r.2.2 _ _ n ⟨mv,adm.2⟩).mpr (Truth.Eval.move H (g _ p) mv four six
      ((R.eval_iff mv).mp ((R.big.2.2 _ _ _ adm).mp h)))
  intro h
  obtain ⟨n,adm⟩ := r.admits h
  exact (R.big.2.2 _ _ n ⟨R.val_up mv,adm.2⟩).mpr ((R.eval_iff mv).mpr
    (Truth.Eval.move H (g _ p) mv (fun u l k => (four u l k).rev)
      (fun u l k => (six u l k).rev) ((r.2.2 _ _ _ adm).mp h)))

/-- The restriction of a definable subset has the same defining formula
and valuation. The parameter graph is required to lie in the small level. -/
theorem restrict_def {p x : U} (r : RowTest V a e s) (next : Levels.Def V (tests V) b a e s)
    (legal : Levels.Legal V (tests V) H.carrier d f p)
    (defn : Levels.Defines V (tests V) H.carrier d t f p x) (mp : Mem V p a) :
    ∃ y, Mem V y b ∧ ∀ z, Mem V z y ↔ Mem V z a ∧ Mem V z x := by
  have me := R.val_down legal.1 mp
  obtain ⟨n,l,dom,step,syn⟩ := legal.2
  obtain ⟨y,my,eq⟩ := next.2 f p ⟨me,n,l,dom,step,syn⟩
  refine ⟨y,my,fun z => ?_⟩
  rw [eq,defn]
  apply and_congr_right
  intro mz
  rw [and_iff_right (R.sub _ mz)]
  constructor
  · rintro ⟨q,m,h,u⟩
    exact ⟨q,R.val_up m,h,(R.agree r syn _ m).mpr u⟩
  rintro ⟨q,_,h,u⟩
  obtain ⟨w,m,k⟩ := R.small.2.2 _ me _ mz
  obtain rfl := Val.Append.unique H h k
  exact ⟨q,m,h,(R.agree r syn _ m).mp u⟩
end Restriction

open Packet

theorem reflection (M : Model ex i V) (names : BareRun.Named M.toHeadData)
    (D : Data M.toHeadData (i+1) N) (big : RowTest V M.carrier d t) (x : Old V) :
    ∃ (δ : Cut M.toHeadData) (e s : U), Mem V x.val (D.L (label δ)) ∧
      RowTest V (D.L (label δ)) e s ∧ Restriction M.toHeadData (D.L (label δ)) d e t ∧
      ∀ f n, Parse.Well V f n → Agree V e t s f := by
  let H := M.toHeadData
  obtain ⟨z,m⟩ := Image.double H.model x (NatPlus.wObj H)
  obtain ⟨δ,lim,mz,h⟩ := Packet.reflect M names D _ (witness_def H d t) z
  have l := low D δ
  have tr := D.trans _ l
  have w := tr _ mz _ (show Mem V H.omega z.val from (m _).mpr (.inr rfl))
  have mx := tr _ mz _ (show Mem V x.val z.val from (m _).mpr (.inl rfl))
  have room := Packet.room D l lim ⟨H.omega,δ.property.1⟩
  obtain ⟨e,s,_,q⟩ := D.truth l
  have r : Restriction H (D.L (label δ)) d e t := ⟨big,q.1,in_head D δ,tr,w,room,h⟩
  exact ⟨δ,e,s,mx,q,r,fun _ _ => r.agree q⟩

#print axioms valuation
#print axioms witness_def
#print axioms Restriction.some_iff
#print axioms Restriction.agree
#print axioms Restriction.restrict_def
#print axioms reflection
end R5WLogic
