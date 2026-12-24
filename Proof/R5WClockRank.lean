import R5WClock

/-! Internal ordinal prices on a class of old codes. No ambient well-foundedness is used. -/
set_option autoImplicit false
namespace R5WClock
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OmegaY.PTO.Gap.Thin.Canonical HeadClock BoundedDef HullTriangle
noncomputable section
variable {U B X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} [LinearOrder B]
  {Γ : Set (X → U)}

/-- Data on comparison words, with duplicates removed. Only a bound for each
inclusive initial segment and minima for old subsets of the domain are required. -/
structure LocalOrder (H : HeadData V) (B : Type) [LinearOrder B] where
  code : B → Old V
  inj : Function.Injective code
  low : Def V (up {old} old) (fun p : Old V × Old V =>
    ∃ x y, code x = p.1 ∧ code y = p.2 ∧ x ≤ y)
  bound : ∀ y, ∃ s : Old V, ∀ x, x ≤ y → Mem (part V) (code x) s
  least : ∀ s : Old V, (∀ z, Mem (part V) z s → ∃ x, code x = z) →
    (∃ z, Mem (part V) z s) → ∃ x, Mem (part V) (code x) s ∧
      ∀ y, Mem (part V) (code y) s → ¬ y < x

namespace LocalOrder
variable (L : LocalOrder H B)

def LECode (u v : Old V) := ∃ x y, L.code x = u ∧ L.code y = v ∧ x ≤ y

theorem le_def {u v : X → Old V} (a : Term Γ (fun t => (u t).val))
    (b : Term Γ (fun t => (v t).val)) : Def V Γ (fun t => L.LECode (u t) (v t)) := by
  apply L.low.comp (fun t => (u t,v t))
  rintro _ (rfl|⟨⟨f,h⟩,rfl⟩)
  · exact b
  obtain rfl : f = old := h
  exact a

theorem le_code {x y : B} : L.LECode (L.code x) (L.code y) ↔ x ≤ y := by
  constructor
  · rintro ⟨a,b,i,j,l⟩
    exact L.inj i ▸ L.inj j ▸ l
  exact fun l => ⟨x,y,rfl,rfl,l⟩

def LTCode (u v : Old V) := L.LECode u v ∧ u ≠ v

theorem lt_code {x y : B} : L.LTCode (L.code x) (L.code y) ↔ x < y := by
  rw [LTCode,le_code,Ne,L.inj.eq_iff,← ne_eq,← lt_iff_le_and_ne]

theorem sep (H : HeadData V) (closed : R4ReverseRecursion.NoNewSubsets V)
    (P : Old V → Prop) (low : Def V {old} P) (s : Old V) :
    ∃ w : Old V, ∀ t, Mem (part V) t w ↔ Mem (part V) t s ∧ P t := by
  let T := {x : Old V // Mem (part V) x s}
  let var := fun x : T => x.val.val
  have obs : Def V {var} (fun x : T => P x.val) := by
    apply low.comp Subtype.val
    rintro _ rfl
    exact .inl rfl
  obtain ⟨w,sub,h⟩ := obs.separate H s.val fun x => x.property
  refine ⟨⟨w,closed s w sub⟩,fun t => ⟨fun m => ⟨sub _ m,(h ⟨t,sub _ m⟩).mp m⟩,?_⟩⟩
  exact fun a => (h ⟨t,a.1⟩).mpr a.2

def CodeTable (y : Old V) (s r : Old V) :=
  (∀ t, Mem (part V) t s ↔ L.LECode t y) ∧
  ∀ u v, Graph.Entry (part V) r u v ↔
    Mem (part V) u s ∧ Mem (part V) v s ∧ L.LTCode u v

def Table (y : B) := L.CodeTable (L.code y)

theorem table (closed : R4ReverseRecursion.NoNewSubsets V) (y : B) :
    ∃ s r, L.Table y s r := by
  obtain ⟨t,bd⟩ := L.bound y
  obtain ⟨s,h⟩ := sep H closed (fun x => L.LECode x (L.code y))
    (L.le_def (v := fun _ => L.code y) (.inl rfl) (Term.const _)) t
  have dom (x) : Mem (part V) x s ↔ L.LECode x (L.code y) := by
    rw [h]
    apply and_iff_right_of_imp
    rintro ⟨u,v,rfl,e,k⟩
    exact bd u (L.inj e ▸ k)
  obtain ⟨sq,spec⟩ := TestGraphs.product H.model s s
  let comp := fun t => ∃ u v, Graph.Pair (part V) t u v ∧ L.LTCode u v
  have small : Def V {old} comp := by
    refine exOld H ?_
    intro Y Δ π a u b
    refine exOld H ?_
    intro Z Θ ρ c v d
    have l := c.term b
    have z := (a.trans c).term (show Term {old} (old (V := V)) from .inl rfl)
    exact (pair_old_def (H := H) (z := π ∘ ρ) z l d).and
      ((L.le_def l d).and (eq_old_def l d).neg)
  obtain ⟨r,e⟩ := sep H closed comp small sq
  refine ⟨s,r,dom,fun u v => ?_⟩
  constructor
  · rintro ⟨z,m,p⟩
    obtain ⟨q,i,j,g,l⟩ := (e z).mp m
    obtain ⟨a,ha,b,hb,k⟩ := (spec z).mp q
    obtain ⟨rfl,rfl⟩ := g.injective p
    obtain ⟨rfl,rfl⟩ := k.injective g
    exact ⟨ha,hb,l⟩
  · rintro ⟨hu,hv,k⟩
    obtain ⟨z,p⟩ := Image.pair H.model u v
    exact ⟨z,(e z).mpr ⟨(spec z).mpr ⟨_,hu,_,hv,p⟩,_,_,p,k⟩,p⟩

variable {L} {y : B} {s r : Old V}

theorem Table.mem (T : L.Table y s r) {u : Old V} (m : Mem (part V) u s) :
    ∃ x, L.code x = u ∧ x ≤ y := by
  obtain ⟨i,j,k,l,b⟩ := (T.1 u).mp m
  exact ⟨i,k,L.inj l ▸ b⟩

theorem Table.min (T : L.Table y s r) : SetRank.Min (part V) s r := by
  intro t sub non
  obtain ⟨x,m,a⟩ := L.least t (fun _ h => (T.mem (sub _ h)).imp fun _ l => l.1) non
  refine ⟨_,m,fun z h e => ?_⟩
  obtain ⟨j,rfl,_⟩ := T.mem (sub _ h)
  exact a j h (L.lt_code.mp ((T.2 _ _).mp e).2.2)

theorem Table.pred (T : L.Table y s r) {i u : Old V}
    (v : SetRank.Value (part V) s r i u) (z : Old V) :
    Mem (part V) z u ↔ ∃ j, L.LTCode j i ∧ SetRank.Value (part V) s r j z := by
  rw [SetRank.Value.predecessors H.model T.min v]
  exact exists_congr fun j => ⟨fun ⟨_,e,p⟩ => ⟨((T.2 _ _).mp e).2.2,p⟩,
    fun ⟨l,p⟩ => ⟨p.mem,(T.2 _ _).mpr ⟨p.mem,v.mem,l⟩,p⟩⟩

theorem Table.trans (T : L.Table y s r) {i u : Old V}
    (v : SetRank.Value (part V) s r i u) : Head.Trans (part V) u := by
  intro z hz w hw
  obtain ⟨j,l,p⟩ := (T.pred v _).mp hz
  obtain ⟨k,m,q⟩ := (T.pred p _).mp hw
  obtain ⟨a,rfl,_⟩ := T.mem v.mem
  obtain ⟨b,rfl,_⟩ := T.mem p.mem
  obtain ⟨c,rfl,_⟩ := T.mem q.mem
  exact (T.pred v _).mpr ⟨_,L.lt_code.mpr ((L.lt_code.mp m).trans (L.lt_code.mp l)),q⟩

theorem Table.ordinal (T : L.Table y s r) {i u : Old V}
    (v : SetRank.Value (part V) s r i u) : Head.Ord (part V) u := by
  refine ⟨T.trans v,fun z hz => ?_⟩
  obtain ⟨_,_,p⟩ := (T.pred v _).mp hz
  exact T.trans p

theorem Table.extend (T : L.Table y s r) {y' : B} {s' r' i u : Old V}
    (T' : L.Table y' s' r') (inc : y ≤ y')
    (v : SetRank.Value (part V) s r i u) : SetRank.Value (part V) s' r' i u := by
  have sub : ∀ z, Mem (part V) z s → Mem (part V) z s' := by
    intro z m
    obtain ⟨x,rfl,l⟩ := T.mem m
    exact (T'.1 _).mpr (L.le_code.mpr (l.trans inc))
  obtain ⟨f,g,b⟩ := v
  refine ⟨f,?_,b⟩
  intro x a e
  obtain ⟨m,d,h⟩ := g _ _ e
  have same (j) : (Mem (part V) j s' ∧ Graph.Entry (part V) r' j x) ↔
      (Mem (part V) j s ∧ Graph.Entry (part V) r j x) := by
    rw [T.2,T'.2]
    constructor
    · rintro ⟨hj,_,_,l⟩
      obtain ⟨w,rfl,_⟩ := T'.mem hj
      obtain ⟨v,rfl,k⟩ := T.mem m
      have old := (T.1 _).mpr (L.le_code.mpr ((L.lt_code.mp l).le.trans k))
      exact ⟨old,old,m,l⟩
    rintro ⟨hj,_,_,l⟩
    exact ⟨sub _ hj,sub _ hj,sub _ m,l⟩
  refine ⟨sub _ m,fun j hj p => ?_,fun z => ?_⟩
  · exact d _ ((same j).mp ⟨hj,p⟩).1 ((same j).mp ⟨hj,p⟩).2
  rw [h]
  exact exists_congr fun j => by rw [← and_assoc,← and_assoc,same]

variable (L)

def Score (x : Old V) (z : O H) := ∃ s r, L.CodeTable x s r ∧
  SetRank.Value (part V) s r x (obj H z)

def Price (x : B) (z : O H) := ∃ s r, L.Table x s r ∧
  SetRank.Value (part V) s r (L.code x) (obj H z)

theorem price (closed : R4ReverseRecursion.NoNewSubsets V) (x : B) : ∃ z, L.Price x z := by
  obtain ⟨s,r,T⟩ := L.table closed x
  obtain ⟨v,p⟩ := SetRank.total H.model T.min ((T.1 _).mpr (L.le_code.mpr le_rfl))
  exact ⟨asOrd H v (T.ordinal p),s,r,T,p⟩

def rank (closed : R4ReverseRecursion.NoNewSubsets V) (x : B) := (L.price closed x).choose

theorem rank_strict (closed : R4ReverseRecursion.NoNewSubsets V) : StrictMono (L.rank closed) := by
  intro x y e
  obtain ⟨s,r,T,p⟩ := (L.price closed x).choose_spec
  obtain ⟨s',r',U,q⟩ := (L.price closed y).choose_spec
  exact (U.pred q _).mpr ⟨_,L.lt_code.mpr e,T.extend U e.le p⟩

theorem table_def {b : X → Old V} {s r : X → Old V} (e : Term Γ (fun t => (b t).val))
    (a : Term Γ (fun t => (s t).val)) (d : Term Γ (fun t => (r t).val)) :
    Def V Γ (fun t => L.CodeTable (b t) (s t) (r t)) := by
  apply Def.and
  · refine allOld H ?_
    intro Y Δ π m u k
    exact (mem_old_def k (m.term a)).iff (L.le_def k (m.term e))
  refine allOld H ?_
  intro Y Δ π m u k
  refine allOld H ?_
  intro Z Θ ρ c v l
  let j := m.trans c
  exact (entry_old_def (H := H) (j.term d) (c.term k) l).iff
    ((mem_old_def (c.term k) (j.term a)).and ((mem_old_def l (j.term a)).and
      ((L.le_def (c.term k) l).and (eq_old_def (c.term k) l).neg)))

theorem score_def {b : X → Old V} {z : X → O H}
    (e : Term Γ (fun t => (b t).val)) (w : Term Γ (fun t => mark (z t))) :
    Def V Γ (fun t => L.Score (b t) (z t)) := by
    refine exOld H ?_
    intro Y Δ π m s a
    refine exOld H ?_
    intro Z Θ ρ c r d
    let j := m.trans c
    exact (L.table_def (b := b ∘ π ∘ ρ) (j.term e) (c.term a) d).and
      (value_def (H := H) (y := obj H ∘ z ∘ π ∘ ρ) (c.term a) d (j.term e) (j.term w))

theorem price_iff (closed : R4ReverseRecursion.NoNewSubsets V) (b : B) (z : O H) :
    L.Price b z ↔ L.rank closed b = z := by
  constructor
  · rintro ⟨s,r,T,q⟩
    obtain ⟨s',r',T',v⟩ := (L.price closed b).choose_spec
    exact obj_inj H (SetRank.unique H.model T.min (T'.extend T le_rfl v) q)
  intro h
  rw [← h]
  exact (L.price closed _).choose_spec

theorem rank_def (closed : R4ReverseRecursion.NoNewSubsets V) {b : X → B} {z : X → O H}
    (e : Term Γ (fun t => (L.code (b t)).val)) (w : Term Γ (fun t => mark (z t))) :
    Def V Γ (fun t => L.rank closed (b t) = z t) :=
  (L.score_def e w).congr fun t => L.price_iff closed (b t) (z t)

theorem rank_eval (closed : R4ReverseRecursion.NoNewSubsets V) {b : X → B}
    (e : Eval V Γ old (fun t => L.code (b t))) : Eval V Γ mark (fun t => L.rank closed (b t)) := by
  refine Def.congr (P := fun z : X × O H => L.Score (L.code (b z.1)) z.2) ?_
    (fun z => L.price_iff closed _ _)
  refine (e.fst mark).bind (olds H) (S := fun z => L.Score z.2 z.1.2) ?_
  exact L.score_def (Term.snd _ _) ((Term.snd Γ mark).fst old)

end LocalOrder
end
end R5WClock
