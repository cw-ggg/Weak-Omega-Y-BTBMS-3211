import R5WLogicBare
import R5WClockRank

/-! A single low comparison graph suffices for the clock ranks of all
words, including when their combined class has no old bound. -/
set_option autoImplicit false
namespace R5WLogic
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second Formula Function
open BoundedDef PacketTower HeadClock HullTriangle R5WClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U B X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {i : ℕ}
  {N : Num V} {ex : Bool} {x j : U} [LinearOrder B] {Γ : Set (X → U)}

/-- The restriction of an arbitrary first-level relation to a given old
square is an actual old relation, with no extra pairs. -/
theorem restrict_rel (M : Model ex i V)
    (D : Data M.toHeadData (i+1) N) (mj : Levels.Through V D.c j)
    (sj : Levels.Before V M.height j) (mx : Mem V x (D.L j)) (u : Old V) :
    ∃ g : Old V, ∀ y z, Graph.Entry (part V) g y z ↔
      Mem (part V) y u ∧ Mem (part V) z u ∧ Graph.Entry V x y.val z.val := by
  let H := M.toHeadData
  obtain ⟨s,q⟩ := TestGraphs.product H.model u u
  obtain ⟨h,k,l⟩ := bare_trace M D mj sj mx s
  obtain ⟨g,r⟩ := H.model.separate (bel 0 6) (.mem _ _)
    (by simp [bel,free]) (update (fun _ => s) 6 h) (fun _ _ => False)
  simp (disch := decide) only [bel,Real,update_self,update_of_ne] at r
  refine ⟨g,fun y z => ?_⟩
  constructor
  · rintro ⟨w,m,p⟩
    obtain ⟨a,b⟩ := (r _).mp m
    obtain ⟨y',i,z',j,p'⟩ := (q _).mp a
    obtain ⟨rfl,rfl⟩ := p.injective p'
    exact ⟨i,j,_,l w.val b,(Image.pair_part H _ _ _).mp p⟩
  rintro ⟨a,b,w,m,p⟩
  obtain ⟨u,c⟩ := Image.pair H.model y z
  have t := (q _).mpr ⟨_,a,_,b,c⟩
  obtain rfl := Val.Bounded.pair_unique H p ((Image.pair_part H _ _ _).mp c)
  exact ⟨u,(r _).mpr ⟨t,k _ t m⟩,c⟩

/-- An order graph may range over all old codes. -/
def Comparison (L : LocalOrder H B) (x : U) := ∀ u v : Old V,
    Graph.Entry V x u.val v.val ↔ L.LECode u v

theorem local_table (M : Model ex i V)
    (D : Data M.toHeadData (i+1) N) (mj : Levels.Through V D.c j)
    (sj : Levels.Before V M.height j) (mx : Mem V x (D.L j))
    (L : LocalOrder M.toHeadData B) (y : B) (u : Old V)
    (q : ∀ z, z ≤ y → Mem (part V) (L.code z) u)
    (cmp : ∀ a b, Mem (part V) a u → Mem (part V) b u →
      (Graph.Entry V x a.val b.val ↔ L.LECode a b)) :
    ∃ s r, L.Table y s r := by
  let H := M.toHeadData
  obtain ⟨g,h⟩ := restrict_rel M D mj sj mx u
  obtain ⟨s,w⟩ := H.model.separate (Graph.entry 6 0 7) (Pure.entry_matrix _ _ _)
    (by intro a; have := Pure.entry_slots 6 0 7 2 a; omega)
    (update (update (fun _ => u) 6 g) 7 (L.code y)) (fun _ _ => False)
  simp (disch := decide) only [Graph.entry_real,update_self,update_of_ne] at w
  have init (z) : Mem (part V) z s ↔ L.LECode z (L.code y) := by
    rw [w,h]
    refine ⟨fun a => (cmp _ _ a.1 a.2.2.1).mp a.2.2.2,fun a => ?_⟩
    have l : Mem (part V) z u := by
      obtain ⟨i,j,rfl,k,t⟩ := a
      exact q i (L.inj k ▸ t)
    exact ⟨l,l,q y le_rfl,(cmp _ _ l (q _ le_rfl)).mpr a⟩
  let p := Formula.ex 7 (.ex 8 (.and (Graph.pair 0 7 8)
    (.and (bel 7 6) (.and (bel 8 6) (.neg (.eq 7 8))))))
  have small : Matrix false p := .exists' _ rfl (.exists' _ rfl
    (.both (Pure.pair_matrix _ _ _) (.both (.mem _ _) (.both (.mem _ _) (.neg (.eq _ _))))))
  have fr : ¬p.free false 2 := by
    have := Pure.pair_slots 0 7 8 2
    simp only [p,bel,free,forall_const]
    grind
  obtain ⟨r,t⟩ := H.model.separate _ small fr (update (fun _ => g) 6 s) (fun _ _ => False)
  simp (disch := decide) only [p,Graph.pair_real,bel,Real,update_self,update_of_ne] at t
  refine ⟨s,r,init,fun a b => ?_⟩
  constructor
  · rintro ⟨z,m,e⟩
    obtain ⟨mg,_,_,k,i,j,l⟩ := (t _).mp m
    obtain ⟨rfl,rfl⟩ := e.injective k
    exact ⟨i,j,(cmp _ _ ((w _).mp i).1 ((w _).mp j).1).mp ((h _ _).mp ⟨z,mg,e⟩).2.2,l⟩
  rintro ⟨i,j,a,n⟩
  obtain ⟨z,m,e⟩ := (h _ _).mpr ⟨((w _).mp i).1,((w _).mp j).1,(cmp _ _ ((w _).mp i).1 ((w _).mp j).1).mpr a⟩
  exact ⟨z,(t _).mpr ⟨m,_,_,e,i,j,n⟩,e⟩

theorem first_table (M : Model ex i V)
    (D : Data M.toHeadData (i+1) N) (mj : Levels.Through V D.c j)
    (sj : Levels.Before V M.height j) (mx : Mem V x (D.L j))
    (L : LocalOrder M.toHeadData B) (cmp : Comparison L x) (y : B) :
    ∃ s r, L.Table y s r := by
  obtain ⟨u,q⟩ := L.bound y
  exact local_table M D mj sj mx L y u q (fun a b _ _ => cmp a b)

/-- The clock's own price relation, equipped with totality and uniqueness. -/
theorem rank_of_tables (L : LocalOrder H B) (tab : ∀ y, ∃ s r, L.Table y s r) :
    ∃ f : B → O H, StrictMono f ∧ ∀ b z, L.Price b z ↔ f b = z := by
  have total (x) : ∃ z, L.Price x z := by
    obtain ⟨s,r,T⟩ := tab x
    obtain ⟨v,p⟩ := SetRank.total H.model T.min ((T.1 _).mpr (L.le_code.mpr le_rfl))
    exact ⟨asOrd H v (T.ordinal p),s,r,T,p⟩
  choose f q using total
  refine ⟨f,fun x y e => ?_,fun b z => ?_⟩
  · obtain ⟨_,_,A,p⟩ := q x
    obtain ⟨_,_,C,r⟩ := q y
    exact (C.pred r _).mpr ⟨_,L.lt_code.mpr e,A.extend C e.le p⟩
  constructor
  · rintro ⟨s,r,T,m⟩
    obtain ⟨_,_,T',v⟩ := q b
    exact obj_inj H (SetRank.unique H.model T.min (T'.extend T le_rfl v) m)
  rintro rfl
  exact q b

structure Prices (L : LocalOrder H B) where
  rank : B → O H
  strict : StrictMono rank
  eq : ∀ b z, L.Price b z ↔ rank b = z

theorem Prices.rank_def {L : LocalOrder H B} (P : Prices L)
    {b : X → B} {z : X → O H} (e : Term Γ (fun t => (L.code (b t)).val))
    (w : Term Γ (fun t => mark (z t))) : Def V Γ (fun t => P.rank (b t) = z t) :=
  (L.score_def e w).congr fun t => P.eq (b t) (z t)

theorem Prices.rank_eval {L : LocalOrder H B} (P : Prices L) {b : X → B}
    (e : Eval V Γ old (fun t => L.code (b t))) : Eval V Γ mark (fun t => P.rank (b t)) := by
  refine Def.congr (P := fun z : X × O H => L.Score (L.code (b z.1)) z.2) ?_
    (fun z => P.eq _ _)
  refine (e.fst mark).bind (olds H) (S := fun z => L.Score z.2 z.1.2) ?_
  exact L.score_def (Term.snd _ _) ((Term.snd Γ mark).fst old)

theorem first_prices (M : Model ex i V)
    (D : Data M.toHeadData (i+1) N) (mj : Levels.Through V D.c j)
    (sj : Levels.Before V M.height j) (mx : Mem V x (D.L j))
    (L : LocalOrder M.toHeadData B) (cmp : Comparison L x) : Nonempty (Prices L) := by
  obtain ⟨f,a,b⟩ := rank_of_tables L (first_table M D mj sj mx L cmp)
  exact ⟨f,a,b⟩

/-- Even the packet and the comparison witness can depend on the right endpoint. -/
theorem local_prices (M : Model ex i V) (L : LocalOrder M.toHeadData B)
    (localAt : ∀ y, ∃ (u : Old V) (N : Num V) (D : Data M.toHeadData (i+1) N) (j x : U),
      Levels.Through V D.c j ∧ Levels.Before V M.height j ∧ Mem V x (D.L j) ∧
      (∀ z, z ≤ y → Mem (part V) (L.code z) u) ∧
      ∀ a b, Mem (part V) a u → Mem (part V) b u →
        (Graph.Entry V x a.val b.val ↔ L.LECode a b)) : Nonempty (Prices L) := by
  have tab (y) : ∃ s r, L.Table y s r := by
    obtain ⟨u,_,D,_,_,mj,sj,mx,q,c⟩ := localAt y
    exact local_table M D mj sj mx L y u q c
  obtain ⟨f,a,b⟩ := rank_of_tables L tab
  exact ⟨f,a,b⟩

def key {n : ℕ} {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
    {L : ∀ i, LocalOrder H (G i)} (P : ∀ i, Prices (L i)) (v : Lex (∀ i, G i)) : Key H n :=
  toLex fun i => (P i).rank (v i)

theorem key_strict {n : ℕ} {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
    {L : ∀ i, LocalOrder H (G i)} (P : ∀ i, Prices (L i)) : StrictMono (key P) := by
  intro x y h
  obtain ⟨i,e,l⟩ := h
  exact ⟨i,fun j hj => congrArg ((P j).rank) (e j hj),(P i).strict l⟩

#print axioms restrict_rel
#print axioms first_table
#print axioms rank_of_tables
#print axioms Prices.rank_def
#print axioms Prices.rank_eval
#print axioms first_prices
#print axioms key_strict
end
end R5WLogic
