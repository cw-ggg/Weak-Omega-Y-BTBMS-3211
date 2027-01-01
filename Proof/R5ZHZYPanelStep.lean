import R5ZHZYPanelFlag
/-! 签发持久性与实切取用，参照 R5WArrivalsRule。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZHZYPanel
open R5ZHZYL
open R5WArrivals R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X Y E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {Δ : Set (Y → U)} {n : ℕ} {M : Bare.Ground V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {A : Raw (Tests V)} {W : E → Row M.toHeadData}
  {P : Plan M.toHeadData A E K S} {e : E}
open R5WModelReview

theorem selects (run : P.Runs W) (q : Data M P e) (table : TableData C (P.T W)) :
    ∃ β, Selects P W e β := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) P.h
  obtain ⟨b,_,_,_,least⟩ := table.first P.h P.D q.adm
  let B := P.base W e
  let β := if e = P.first then (↑(zero H) : Label H) else b e
  have read (a x) (h : Occurs P.D P.p A B a x) : (P.raw e).name x = a := by
    obtain ⟨_,d,rfl⟩ := hit_bad P.h P.p B a _ P.D h
    exact (d.2.1 ⊥).2
  have rule (a x) (h : Occurs P.D P.p A B a x) :
      (if e = P.first then a = ↑(zero H) else B.leastBad P.D a) ↔ a = β := by
    unfold β
    split
    · rfl
    next ne =>
      have eq : P.T W e = B := by simp [Plan.T,B,ne]
      obtain ⟨v,g,k⟩ := hit_bad P.h P.p B a x P.D h
      have l := least e
      rw [eq] at l
      have f := l ⟨a,v,g⟩
      refine ⟨fun r => le_antisymm ?_ (f.2 a x ⟨v,g,k⟩),fun z => z.symm ▸ f⟩
      obtain ⟨y,t⟩ := f.1
      exact r.2 _ y t
  refine ⟨β,fun x => ?_⟩
  rw [Plan.take run]
  unfold Hit Plan.hit
  constructor
  · rintro (⟨a,l,h⟩|⟨a,t,h⟩)
    · have k := read _ _ h
      exact ⟨k.symm ▸ h,.inl (k.trans ((rule _ _ h).mp l))⟩
    have k := P.named W e h
    exact ⟨k.symm ▸ (show Occurs P.D P.p A B ↑a x from h),.inr ⟨a,k,t⟩⟩
  rintro ⟨h,t|⟨a,k,t⟩⟩
  · exact .inl ⟨_,(rule _ _ h).mpr t,h⟩
  exact .inr ⟨a,t,k ▸ (show Occurs P.D P.p A B ((P.raw e).name x) x from h)⟩

def Supported (P : Plan H A E K S) := ∀ t x,
  (P.raw t).name x = ⊥ ∨ ∃ i a, P.slots.atSlot x i a ∧ (P.raw t).name x = ↑a

variable (run : P.Runs W) (clock : Stamped C) (vis : Plan.Visible C W) (f : Supported P)
include run clock vis f

theorem persist {a : O M.toHeadData} {y : Old V} (pos : zero M.toHeadData < a)
    (i : Issued M.toHeadData a y) (onD : Graph.OnDomain (part V) y (NatPlus.wObj M.toHeadData))
    (m : ∀ j x, At M.toHeadData y j x → (W e).take x ∧ ∀ k b, P.slots.atSlot x k b → b < a) :
    (W e).keep a := by
  have test : BoundedDef.Def V {C.code} (fun u => u ≤ e → (W u).keep a) := by
    have t : BoundedDef.Term {C.code} C.code := .inl rfl
    exact (C.le (g := id) (h := fun _ => e) t (.const _)).imp (vis.small a)
  suffices all : ∀ u, u ≤ e → (W u).keep a from all e le_rfl
  apply clock.induction M.toHeadData test
  intro u ih l
  refine (Plan.request run _ _).mpr ⟨pos,fun t lt => ih _ lt (lt.le.trans l),y,i,onD,?_⟩
  rintro x ⟨j,r⟩
  obtain ⟨p,s⟩ := m j x r
  refine ⟨l.eq_or_lt.elim (fun t => t.symm ▸ p) (fun t => (Plan.present run p).1.2 u t),?_,s⟩
  rcases f u x with b|⟨k,c,q,b⟩
  · rw [b]; exact WithBot.bot_lt_coe _
  rw [b];exact WithBot.coe_lt_coe.mpr (s _ _ q)

theorem recurrence {β : Label M.toHeadData} (h : Selects P W e β) (a : O M.toHeadData) :
    (W e).keep a ↔ Permit P W e β (W e).keep a := by
  constructor
  · intro keep
    obtain ⟨pos,_,y,i,d,m⟩ := (Plan.request run _ _).mp keep
    refine ⟨pos,y,i,d,fun j x l => ?_⟩
    obtain ⟨r,n,s⟩ := m x ⟨j,l⟩
    obtain ⟨t,w⟩ := (h x).mp r
    refine ⟨s,t,w.imp_right ?_⟩
    rintro ⟨b,z,k⟩
    rw [z] at n
    exact ⟨b,WithBot.coe_lt_coe.mp n,z,k⟩
  rintro ⟨pos,y,i,d,m⟩
  refine persist run clock vis f pos i d ?_
  intro j x l
  obtain ⟨s,t,w⟩ := m j x l
  refine ⟨(h x).mpr ⟨t,w.imp_right ?_⟩,s⟩
  rintro ⟨b,_,n,k⟩
  exact ⟨b,n,k⟩

theorem step (gl : Bare.Global M.toHeadData (n+2)) (table : TableData C (P.T W))
    (q : Data M P e) (w : Test M.toHeadData {old} (P.base W e).member) :
    Test M.toHeadData {old} (W e).take := by
  let H := M.toHeadData
  obtain ⟨b,h⟩ := selects run q table
  have r := recurrence run clock vis f h
  have cert := q.witness w b gl
  have flags := cert.congr fun a => (flag_iff vis r cert a).symm
  have t := boxes gl q.names (objects H)
  have x : Var {old} (old (V := V)) := rfl
  refine Test.congr (Q := (W e).take) (P := fun z => Hit P W e z ∧
    ((P.raw e).name z = b ∨ ∃ a : O H, (P.raw e).name z = ↑a ∧
    (W e).keep a)) ?_ fun z => (h z).symm
  refine (q.hit w t (x := id) x).and ((q.fixed b).or (t.exOrd ?_))
  intro Y Δ _ π m a l
  exact (lift₂ (x := π) (y := a) q.named (m.var x) l).and (lift₁ (x := a) flags l)
end R5ZHZYPanel
