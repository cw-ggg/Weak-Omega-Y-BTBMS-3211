import R5ZCantorLiftHull
import R5ZTipDescent

namespace R5ZHullDescent
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun R5ZHeadWF
open R5ZTipDepth R5ZTipDescent
open Named (Books)
set_option maxHeartbeats 2000000
variable {X Z : Type} [LinearOrder X] {A : LiftRun X} {D : LiftRun Z} {F : Face X}
  {N : Names X} {S : X → Prop} {c x y : X} {n : ℕ} {b : Books X X} {w : List X}

/-- 严格比较使用本头自己的稠密代表。 -/
def Below (F : Face X) (c x : X) := ∃ d, F.dense x = some d ∧ d < c

def U (A : LiftRun X) (F : Face X) (c x : X) := F.Fin x ∧ A.stable x = true ∧ Below F c x

structure Native (A : LiftRun X) (D : LiftRun Z) (F : Face X) (N : Names X) (S : X → Prop) : Prop where
  rules : Rules A F N S
  wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop)
  keeps : Keeps A F
  crown : Crown A F.Fin
  lift : Lift A D F.Fin

theorem weak : Native yRun bRun yFace Y R5ZYFirst.Native :=
  ⟨rulesY,wellY,R5ZTipDescent.weak,crownY,liftY⟩

theorem ordinary : Native bRun yRun bFace B R5ZSupportBT.Supplied :=
  ⟨rulesB,wellB,R5ZTipDescent.ordinary,crownB,liftB⟩

namespace Native
variable (a : Native A D F N S)
include a

theorem below_rename (v : F.Fin x) {k : X → Option X} (o : On N N k (F.q.support x))
    (e : F.rename k x = some y) : Below F c y ↔ Below F c x := by
  have h : F.dense y = F.dense x := a.rules.model.law.normal a.rules.model.ready.toCorrect v.1 o e
  rw [Below,Below,h]

theorem basis (c : X) : Basis A F N (U A F c) where
  stable _ h := level_zero.mpr ⟨h.1,h.2.1⟩
  inv := by
    intro x h k o y e v
    exact ⟨v,(a.rules.stable _ h.1 k o y e).symm.trans h.2.1,(a.below_rename h.1 o e).mpr h.2.2⟩

theorem below (v : F.Fin x) (l : x < c) : Below F c x := by
  obtain ⟨d,e,_,le⟩ := dense a.rules.model a.wf v
  exact ⟨d,e,le.trans_lt l⟩

/-- 高头随低名表换名，字母树内的头不变。只在压紧后的整次升层上应用原号严格界。 -/
theorem below_calls (v : F.Fin c) (s : A.stable c = true) (r : F.Fin x) (l : Below F c x)
    (t : A.stable x = false) (e : A.raise x = some (b,w)) (h : X) (m : A.Calls b w h) :
    Below F c h := by
  obtain ⟨d,p,u,_⟩ := R5ZHeadNatural.lower a.rules.model r
  obtain ⟨_,j,lt⟩ := l
  obtain rfl := Option.some.inj (j.symm.trans p)
  have o : On N N (F.c.low (F.q.support x)) (F.q.support x) :=
    Reletter.indexed a.rules.model.ready.toCorrect (a.rules.model.law.valid _ r.1)
  obtain ⟨b',e',_,g⟩ := a.rules.run x r _ o _ p _ _ e
  have bound := all_calls a.keeps a.crown v s u lt e'
  have valid := (a.lift.drop.drop _ r t _ _ e _ m).1
  rcases m with i|i
  · obtain ⟨z,j,q⟩ := Table.memberLeft (Table.map_iff.mp g) i
    have sub : F.q.support h ⊆ F.q.support x :=
      fun _ k => (a.rules.uses _ r.1 _ _ e _).mpr (.inr ⟨_,i,k⟩)
    have tz := (a.rules.stable _ r _ o _ p).symm.trans t
    exact (a.below_rename valid (o.sub sub) q).mp
      (a.below (a.lift.drop.drop _ u tz _ _ e' _ (.inl j)).1 (bound _ (.inl j)))
  exact a.below valid (bound _ (.inr i))

theorem layer (v : F.Fin c) (s : A.stable c = true) (r : A.Level F n x) (l : Below F c x) :
    A.Layer F (U A F c) n x := by
  induction n generalizing x with
  | zero => exact layer_zero.mpr ⟨r.fin,(level_zero.mp r).2,l⟩
  | succ n ih =>
    cases t : A.stable x with
    | true => exact Layer.of_mem ⟨r.fin,t,l⟩
    | false =>
      obtain ⟨b,w,e⟩ := a.lift.drop.raise _ r.fin t
      exact layer_succ.mpr (.inr ⟨r.fin,t,_,_,e,fun h m =>
        ih (r.calls t e h m) (a.below_calls v s r.fin l t e h m)⟩)

theorem hull_dense (v : F.Fin c) (s : A.stable c = true) (r : F.Fin x) (l : Below F c x) :
    A.Hull F (U A F c) x :=
  ⟨_,a.layer v s (a.lift.drop.level r (Nat.lt_succ_self _)) l⟩

theorem hull (v : F.Fin c) (s : A.stable c = true) (r : F.Fin x) (l : x < c) :
    A.Hull F (U A F c) x := a.hull_dense v s r (a.below r l)

/-- 稠密严格界等价于存在某次合法换名，把该头送到原号严格段。 -/
theorem below_iff (v : F.Fin x) : Below F c x ↔ ∃ k y,
    On N N k (F.q.support x) ∧ F.rename k x = some y ∧ F.Fin y ∧ y < c := by
  constructor
  · rintro ⟨_,j,l⟩
    obtain ⟨d,e,r,_⟩ := R5ZHeadNatural.lower a.rules.model v
    obtain rfl := Option.some.inj (j.symm.trans e)
    exact ⟨_,_,Reletter.indexed a.rules.model.ready.toCorrect (a.rules.model.law.valid _ v.1),e,r,l⟩
  rintro ⟨_,_,o,e,r,l⟩
  exact (a.below_rename v o e).mp (a.below r l)

omit a in
theorem stable_iff (s : A.stable x = true) :
    A.Hull F (U A F c) x ↔ F.Fin x ∧ Below F c x := by
  constructor
  · rintro ⟨_,i⟩
    exact ⟨(i.mem s).1,(i.mem s).2.2⟩
  rintro ⟨r,l⟩
  exact ⟨0,layer_zero.mpr ⟨r,s,l⟩⟩

theorem canonical (v : F.Fin x) (s : A.stable x = true) :
    ∃ d, F.dense x = some d ∧ F.Fin d ∧ A.stable d = true ∧ F.dense d = some d := by
  obtain ⟨d,p,_,j⟩ := a.rules.point_info (level_zero.mpr ⟨v,s⟩)
  have o : On N N (F.c.low (F.q.support x)) (F.q.support x) :=
    Reletter.indexed a.rules.model.ready.toCorrect (a.rules.model.law.valid _ v.1)
  exact ⟨d,p,j.fin,(level_zero.mp j).2,
    (a.rules.model.law.normal a.rules.model.ready.toCorrect v.1 o p).trans p⟩

/-- 在压紧的稳定界处，稳定头所属的域严格变小。 -/
theorem prior (e : F.dense c = some c) (i : U A F c x) :
    ∃ d, F.dense x = some d ∧ F.Fin d ∧ A.stable d = true ∧ F.dense d = some d ∧
      d < c ∧ (∀ h, U A F d h → U A F c h) ∧ U A F c d ∧ ¬ U A F d d ∧ ¬ U A F c c := by
  obtain ⟨d,p,r,t,f⟩ := a.canonical i.1 i.2.1
  obtain ⟨z,q,l⟩ := i.2.2
  have eq := Option.some.inj (q.symm.trans p)
  subst z
  have self {z : X} (g : F.dense z = some z) : ¬ U A F z z := by
    intro u
    obtain ⟨_,k,w⟩ := u.2.2
    exact w.ne (Option.some.inj (k.symm.trans g))
  refine ⟨_,p,r,t,f,l,?_,⟨r,t,_,f,l⟩,self f,self e⟩
  rintro h ⟨v,s,z,k,u⟩
  exact ⟨v,s,z,k,u.trans l⟩

/-- 对同一压紧代表的所有换名同时归纳。 -/
theorem dense_induction {Q : X → Prop}
    (step : ∀ d, F.Fin d → A.stable d = true → F.dense d = some d →
      (∀ z, U A F d z → Q z) → ∀ y, F.Fin y → A.stable y = true → F.dense y = some d → Q y)
    (r : F.Fin x) (s : A.stable x = true) : Q x := by
  suffices k : ∀ u : Subtype F.Fin, A.stable u.val = true → F.dense u.val = some u.val →
      ∀ y, F.Fin y → A.stable y = true → F.dense y = some u.val → Q y by
    obtain ⟨d,p,v,t,f⟩ := a.canonical r s
    exact k ⟨d,v⟩ t f x r s p
  intro u
  induction u using a.wf.induction with
  | h u ih =>
    intro t f
    apply step u.val u.property t f
    intro z i
    obtain ⟨d,p,v,j,g,l,_⟩ := a.prior f i
    exact ih ⟨d,v⟩ l j g z i.1 i.2.1 p
end Native
end R5ZHullDescent
