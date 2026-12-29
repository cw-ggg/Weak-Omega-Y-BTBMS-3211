import R5HighLetters

/-! 旧目录中同一余带的最早代表存在，且旧式恰好识别它。实际入口保留文字序的满射性。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace R5HighLetters
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock
open HeadClock.OldDef (Base Obj)
open R5WFreeze R5WDescent R5WPrices R5HighUp R5HighChoice
open Bare.Endpoint.Local
open BoundedDef (up)
open HullTriangle (mark)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B}

theorem safeRank {q : Ranking B.H} (h : Earliest (B:=B) q) :
    Eval B.H {old} mark q.code := by
  let H := B.H
  let Γ := up {old (V := B.V)} (mark (H := H))
  have t : Term H {old} (old (V := B.V)) := .inl rfl
  have u : Def H Γ (fun z => HullCatalog.Value H z.2 z.1) :=
    Safe.value_def (Term.snd H _ _) (t.fst _)
  have d : Def H Γ (fun z => ∀ a, a < z.2 → ¬ HullCatalog.Value H a z.1) := by
    refine Safe.allOrd ?_
    intro Y Δ π m a w
    exact (Safe.lt_mark (x := a) (y := fun y => (π y).2) w (m.term (Term.snd H _ _))).imp
      (Safe.value_def (i := a) (z := fun y => (π y).1) w (m.term (t.fst _))).neg
  refine (u.and d).congr ?_
  rintro ⟨x,a⟩
  dsimp only
  exact ⟨fun ⟨v,l⟩ => le_antisymm (le_of_not_gt fun lt => (h x).2 a lt v)
    (le_of_not_gt fun lt => l _ lt (h x).1),by rintro rfl; exact h x⟩

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)]
variable (e : Entry B.H K n z) {C : Type} [LinearOrder C]
  (t : Trim e.order (pureZero e.sound e.X.names) C)

theorem decoded (d : ℕ) (x : Obj B) (i : Num B.V) :
    t.decode (t.alpha.strip d (e.split.height x i)) =
      tapeAt e.R B.H x (R5WKeys.rise e.R (address e.R B.H x) i) (span B.H d) := by
  rw [e.complete.top]
  exact t.spec d (_, _)

theorem leastUnique {q : Ranking B.H} {u : Num B.V → WithBot (R5WKeys.Glyph B.H)}
    {x y : Obj B} (a : LeastTape e.R q u x) (b : LeastTape e.R q u y) : x = y :=
  q.inj (le_antisymm (le_of_not_gt fun l => a.2 _ l b.1) (le_of_not_gt fun l => b.2 _ l a.1))

theorem recognized {q : Ranking B.H} (h : Earliest (B:=B) q) (b : Letters e.split t.alpha)
    (ok : ∀ c, LeastTape e.R q (t.decode c) (b.code c)) : Reads (B:=B) e t b := by
  intro r I d x i y v
  refine ((lookup d K r).choose_spec ⟨B,K,n,z,e⟩ I (y,i,x,v)).trans ?_
  let c := t.alpha.strip d (e.split.height x i)
  change (Presents e.R B.H (tapeAt e.R B.H x (R5WKeys.rise e.R (address e.R B.H x) i) (span B.H d)) y ∧
    ¬∃ a, Presents e.R B.H (tapeAt e.R B.H x (R5WKeys.rise e.R (address e.R B.H x) i) (span B.H d)) a ∧
      ¬R5HighChoice.precedes B y a) ↔ b.code c = y
  rw [← decoded e t d x i]
  constructor
  · rintro ⟨p,m⟩
    exact leastUnique e (ok c) ⟨p,fun a l g => m ⟨a,g,fun s => l.not_ge ((precedes_iff h y a).mp s)⟩⟩
  rintro rfl
  exact ⟨(ok c).1,fun ⟨a,g,k⟩ => k ((precedes_iff h _ a).mpr (le_of_not_gt fun l => (ok c).2 a l g))⟩

theorem represented (w : Ready B) (e : Entry B.H K n z)
    (t : Trim e.order (pureZero e.sound e.X.names) C) :
    ∃ b : Letters e.split t.alpha, Reads (B:=B) e t b ∧
      ∀ c, Presents e.R B.H (t.decode c) (b.code c) := by
  obtain ⟨q,h⟩ := R5HighChoice.catalogue w
  have read := safeRank h
  choose code ok using R5WPrices.catalogue e.R e.X.names t q read
  have inj : Injective code := by
    intro a b g
    exact t.inj (unique_text e.R (ok a).1 (g.symm ▸ (ok b).1))
  refine ⟨⟨code,inj,?_⟩,recognized e t h _ ok,fun c => (ok c).1⟩
  intro d T Δ x y i a f g
  refine (least_def e.R e.X.names q read a g (R5WKeys.rise_test e.R e.X.names a f)
    (Eval.constant B.H (span B.H d))).congr ?_
  intro s
  rw [← decoded e t d (x s) (i s)]
  exact ⟨leastUnique e (ok _),fun l => l ▸ ok _⟩

theorem alphabet (w : Ready B) (e : Entry B.H K n z) (all : Onto (B:=B) e) :
    ∃ (C : Type) (_ : LinearOrder C) (t : Trim e.order (pureZero e.sound e.X.names) C)
      (b : Letters e.split t.alpha), Reads (B:=B) e t b ∧
      ∀ c, Presents e.R B.H (t.decode c) (b.code c) := by
  obtain ⟨C,o,⟨t⟩⟩ := R5WPrices.trim e.order (pureZero e.sound e.X.names) e.X.names all
  exact ⟨C,o,t,represented w e t⟩

/-- 重取文字序、部件和键，保留物理输入及规范目录。 -/
theorem restrict (h : Normal (B:=B) e) :
    ∃ e' : Entry B.H K n z, Normal (B:=B) e' ∧ Onto (B:=B) e' := by
  obtain ⟨A,_,⟨d⟩⟩ := R5WKeys.order e.R e.X.names
  obtain ⟨D,b,P,c⟩ := R5WKeys.parts e.R e.X.names (restrictText d)
  obtain ⟨L,o,⟨s⟩⟩ := R5WRender.scale e.R (restrictText d) e.X.names
  obtain ⟨k,r,value,key⟩ := R5WRender.keys c s e.X.names
  exact ⟨⟨e.R,e.d,e.t,e.graph,e.term,e.height,e.book,e.tables,e.check,e.sound,e.profile,e.X,
    _,D,L,restrictText d,P,s,k,c,r,value,key⟩,h,onto d⟩

open OmegaY.PTO

/- 实际反例中可同时要求目录规范且文字序满射。程序仍先于模型选取。 -/
omit [Zero (Num B.V)] in
theorem fromCuts (P : R5HighAux.Old.Tables K (n+6))
    (run : ∀ x : R5HighPay.Case P, letI := numOrder x.B.H
      ∀ [Zero (Num x.B.V)] (e : Entry x.B.H K n x.z), Normal (B:=x.B) e →
        Onto (B:=x.B) e → e.opening.Continues (n+1) K) :
    R5TriProbe.R (R5TriProbe.child (K+1) n) < rho (child (root (K+2)) (2*n+60)) := by
  by_contra h
  obtain ⟨x,o,e,_,_⟩ := uncontinued P h
  letI := numOrder x.B.H
  letI := o
  obtain ⟨e',he',_⟩ := normalize x.ready e
  obtain ⟨f,hf,all⟩ := restrict e' he'
  exact f.opening.good x.ready.fuse (run x f hf all) f.bad
end
end R5HighLetters
