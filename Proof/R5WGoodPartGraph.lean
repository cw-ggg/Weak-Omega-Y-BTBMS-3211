import R5WGoodPartWord
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WGoodPart
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges R5WChart Classical
open HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : Nat} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder C] [LinearOrder B]
  {P : R5WKeys.Parts H A B} {F : Alphabet A C} {Y : Rows H}
  {x y : X → Old V} {i j k : X → Num V}
  (a : Audit R D P F Y) (b : Letters P F) (e : Fin (n+1))

/-- The graph has no elements other than pairs with numerical first coordinate. -/
def Exact (w : Num V → WithBot C) (g : Old V) :=
  Graph.Clean (part V) g (NatPlus.wObj H) ∧ ∀ i y, At H g i y ↔ Letter b (w i) y

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem ext_graph {w : Num V → WithBot C} {g h : Old V} (p : Exact b w g) (q : Exact b w h) : g = h := by
  have sub {s t} (l : Exact b w s) (r : Exact b w t) (z) (m : Mem (part V) z s) : Mem (part V) z t := by
    obtain ⟨j,y,mj,u⟩ := l.1 z m
    obtain ⟨i,rfl⟩ := NatPlus.numbers H j mj
    obtain ⟨v,mv,e⟩ := (r.2 i y).mpr ((l.2 i y).mp ⟨z,m,u⟩)
    exact Image.pair_unique H.model e u ▸ mv
  exact Image.ext H.model fun z => ⟨sub p q z,sub q p z⟩

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem ext_word {w u : Num V → WithBot C} {g : Old V} (p : Exact b w g) (q : Exact b u g) : w = u :=
  funext fun i => letter_ext b fun y => (p.2 i y).symm.trans (q.2 i y)

theorem fullGraph (z : Y.Occ) : ∃ g, Exact b (a.tails z e) g := by
  let w := a.tails z e
  let r := z.val.1
  let k := z.val.2
  let d := n-e.val
  have p := writes_small a b d r k
  have t : Bare.Endpoint.Inside.Def (part V) {id} (fun x => ∃ y, Writes a b d r k x y) :=
    Bare.Endpoint.Inside.Def.ex p (NatPlus.wObj H)
  obtain ⟨l,h⟩ := t.separate H.model (NatPlus.wObj H)
  have fn (x) (m : Mem (part V) x l) : ∃ y, ∀ u, Writes a b d r k x u ↔ u = y := by
    obtain ⟨_,y,i,rfl,v,g,rfl⟩ := (h x).mp m
    refine ⟨b.code v,fun u => ⟨?_,?_⟩⟩
    · rintro ⟨j,eq,s,f,rfl⟩
      obtain rfl : j = i := OldInduction.old_inj H eq
      rw [WithBot.coe_eq_coe.mp (f.symm.trans g)]
    rintro rfl;exact ⟨i,rfl,v,g,rfl⟩
  obtain ⟨g,f,q⟩ := graph H.model l p fn
  refine ⟨g,?_,fun i y => (q _ _).trans ?_⟩
  · intro u m
    obtain ⟨i,y,k',p'⟩ := f.1 u m
    exact ⟨_,_,((h _).mp k').1,p'⟩
  constructor
  · rintro ⟨_,j,eq,v⟩
    obtain rfl : j = i := OldInduction.old_inj H eq
    exact v
  intro v
  exact ⟨(h _).mpr ⟨NatPlus.mem H i,y,i,rfl,v⟩,i,rfl,v⟩

def code (z : Y.Occ) := (fullGraph a b e z).choose

theorem exact_code (z : Y.Occ) : Exact b (a.tails z e) (code a b e z) := (fullGraph a b e z).choose_spec

theorem code_eq (z w : Y.Occ) : code a b e z = code a b e w ↔ a.tails z e = a.tails w e := by
  have p := exact_code a b e z
  have q := exact_code a b e w
  exact ⟨fun h => ext_word b p (h.symm ▸ q),fun h => ext_graph b p (h.symm ▸ q)⟩

theorem code_def {v : X → Old V} (t : Term H Γ (old ∘ x)) (l : Term H Γ (nat ∘ i))
    (u : Term H Γ (old ∘ v)) :
    Def H Γ (fun z => Exact b (partAt a (n-e.val) (x z) (i z)) (v z)) := by
  refine Def.and (Safe.allOld H ?_) ?_
  · intro T Δ π m r h
    refine (Def.mem h (m.term u)).imp (Safe.exOld H ?_)
    intro Z Θ ρ g s p
    refine Safe.exOld H ?_
    intro W Ξ σ f y q
    exact (Def.mem (f.term p) (Term.const H (.old (NatPlus.wObj H).property))).and
      (Safe.pair_old_def (z := r ∘ ρ ∘ σ) (x := s ∘ σ) (y := y) ((g.trans f).term h) (f.term p) q)
  let Δ := up (up Γ (nat (V := V))) (old (V := V))
  have p := part_def a b (n-e.val) (Γ := Δ) (x := x ∘ Prod.fst ∘ Prod.fst) (i := i ∘ Prod.fst ∘ Prod.fst)
    (j := fun z => z.1.2) (y := Prod.snd) ((t.fst _).fst _)
    (Eval.number H ((l.fst _).fst _)) (Eval.number H ((Term.snd H _ _).fst _)) (Term.snd H _ _)
  have q : Def H Δ (fun z => At H (v z.1.1) z.1.2 z.2) :=
    Safe.entry_old_def (x := fun z : (X × Num V) × Old V => OldInduction.old H z.1.2)
      (y := Prod.snd) (z := v ∘ Prod.fst ∘ Prod.fst) ((u.fst _).fst _)
        ((Term.snd H _ _).fst _) (Term.snd H _ _)
  exact ((q.iff p).all (olds H)).all (numbers H)

variable {M : Thin.Model true (n+1) V} {Y' : Rows M.toHeadData}
  {P' : R5WKeys.Parts M.toHeadData A B} (a' : Audit R D P' F Y') (b' : Letters P' F)

def ActiveTest (Y : Rows H) := Test H (up {old} nat) (fun z => Y.active z.1 z.2)

def LE (u v : Old V) := ∃ x y : Y.Occ, code a b e x = u ∧ code a b e y = v ∧ ¬Diff (a.tails y e) (a.tails x e)

theorem le_test (active : ActiveTest Y') :
    Test M.toHeadData (up {old} old) (fun z => LE a' b' e z.1 z.2) := by
  let H := M.toHeadData
  let T := fun r i g => Y'.active r i ∧ Exact b' (partAt a' (n-e.val) r i) g
  let Q := fun z : Old V × Old V => ∃ r i s j, T r i z.1 ∧ T s j z.2 ∧
    ¬Diff (bareAt a' e s j) (bareAt a' e r i)
  suffices p : Test H (up {old} old) Q by
    refine p.congr ?_
    rintro ⟨u,v⟩
    constructor
    · rintro ⟨r,i,s,j,⟨ar,pr⟩,⟨as',ps⟩,h⟩
      let x : Y'.Occ := ⟨(r,i),ar⟩
      let y : Y'.Occ := ⟨(s,j),as'⟩
      exact ⟨x,y,ext_graph b' (exact_code a' b' e x) pr,ext_graph b' (exact_code a' b' e y) ps,
        mt (compare_word a' e y x).mpr h⟩
    rintro ⟨x,y,rfl,rfl,h⟩
    exact ⟨_,_,_,_,⟨x.property,exact_code a' b' e x⟩,⟨y.property,exact_code a' b' e y⟩,
      mt (compare_word a' e y x).mp h⟩
  have c := (ctx a'.names (objects H)).extend (objects H)
  have t : Var {old} (old (V := V)) := rfl
  refine c.exObj ?_
  intro X Γ c₁ π m r u
  refine c₁.exNum ?_
  intro Z Δ c₂ ρ g i v
  refine c₂.exObj ?_
  intro W Θ c₃ σ h s w
  refine c₃.exNum ?_
  intro J Ξ _ τ k j l
  have q := h.trans k
  have p := g.trans q
  have x := p.var u
  have y := q.var v
  have z := k.var w
  have d := m.trans p
  have B := lift₂ (x := r ∘ ρ ∘ σ ∘ τ) (y := i ∘ σ ∘ τ) active x y
  have E := lift₂ (x := s ∘ τ) (y := j) active z l
  refine (B.and (.ofDef (code_def a' b' e (x := r ∘ ρ ∘ σ ∘ τ) (i := i ∘ σ ∘ τ)
    (v := Prod.fst ∘ π ∘ ρ ∘ σ ∘ τ) (x.term H) (y.term H) ((d.var (t.fst _)).term H)))).and ?_
  refine (E.and (.ofDef (code_def a' b' e (x := s ∘ τ) (i := j)
    (v := Prod.snd ∘ π ∘ ρ ∘ σ ∘ τ) (z.term H) (l.term H) ((d.var (Var.snd _ _)).term H)))).and ?_
  exact .ofDef (earlier_def a' e (x := s ∘ τ) (y := r ∘ ρ ∘ σ ∘ τ) (z.term H)
    (Eval.number H (a := j) (l.term H)) (x.term H) (Eval.number H (a := i ∘ σ ∘ τ) (y.term H))).neg
end
end R5WGoodPart
