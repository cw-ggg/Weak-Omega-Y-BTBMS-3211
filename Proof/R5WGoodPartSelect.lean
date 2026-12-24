import R5WGoodPartTag
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5WGoodPart
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open BoundedDef HullTriangle R4Forest R5WInternal R5WFreeze R5WChanges R5WChart Classical
open R5WLogic HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U A B C : Type} {V : ℕ → U → U → Prop} {n : Nat} {M : Thin.Model true (n+1) V}

theorem select_rows (enc : C → Old V) (use : C → Prop)
    (names : BareRun.Named M.toHeadData) (p : Ranking M.toHeadData)
    (pr : Test M.toHeadData (up {old} old) (fun z => p.rank z.1 ≤ p.rank z.2))
    (rel : Old V → Old V → Prop)
    (q : Test M.toHeadData (up {old} old) (fun z => rel z.1 z.2))
    (inside : ∀ x g, rel x g → ∃ c, use c ∧ enc c = x)
    (total : ∀ c, use c → ∃ g, rel (enc c) g) :
    ∃ row : C → Old V, (∀ c, use c → rel (enc c) (row c)) ∧
      Test M.toHeadData (up {old} old) (fun z => ∃ c, use c ∧ enc c = z.1 ∧ row c = z.2) := by
  let H := M.toHeadData
  have unique (c) (v : use c) : ∃! g, Opt p (rel (enc c)) g := by
    apply opt_unique p _ (total c v)
    apply q.read.comp (fun y => (enc c,y))
    rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
    · exact .inl rfl
    obtain rfl : j = old := h
    exact Term.const (enc c).val
  let row := fun c => if v : use c then (unique c v).exists.choose else NatPlus.wObj H
  have spec (c) (v : use c) : Opt p (rel (enc c)) (row c) := by
    rw [show row c = _ from dif_pos v]
    exact (unique c v).exists.choose_spec
  refine ⟨row,fun c v => (spec c v).1,?_⟩
  have ctx' := (ctx names (objects H)).extend (objects H)
  have o : Test H (up {old} old) (fun z => Opt p (rel z.1) z.2) := by
    refine q.and (ctx'.allObj ?_)
    intro X Γ _ π m g r
    have t : Var {old} (old (V := V)) := rfl
    exact (lift₂ (x := Prod.fst ∘ π) (y := g) q (m.var (t.fst _)) r).imp
      (lift₂ (x := Prod.snd ∘ π) (y := g) pr (m.var (Var.snd _ _)) r)
  refine o.congr ?_
  rintro ⟨x,y⟩
  constructor
  · intro t
    obtain ⟨c,v,rfl⟩ := inside x y t.1
    exact ⟨c,v,rfl,(unique c v).unique (spec c v) t⟩
  rintro ⟨c,v,rfl,rfl⟩
  exact spec c v

variable [LinearOrder A] [LinearOrder B] [LinearOrder C]
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {D : R5WCode.Decoder n} {P : R5WKeys.Parts M.toHeadData A B}
  {F : Alphabet A C} {Y : Rows M.toHeadData} (a : R5WPrices.Audit R D P F Y)
  (b : Letters P F) (e : Fin (n+1))

def Offered (expose : Old V → Num V → Num V → Old V → Prop) (x g : Old V) :=
  ∃ r i j, Y.active r i ∧ Letter b (partAt a (n-e.val) r i j) x ∧ expose r i j g

def RowTest (expose : Old V → Num V → Num V → Old V → Prop) :=
  Test M.toHeadData (up (up (up {old} nat) nat) old) (fun z => expose z.1.1.1 z.1.1.2 z.1.2 z.2)

theorem offered_test (active : ActiveTest Y) {expose : Old V → Num V → Num V → Old V → Prop}
    (q : RowTest (M := M) expose) :
    Test M.toHeadData (up {old} old) (fun z => Offered a b e expose z.1 z.2) := by
  let H := M.toHeadData
  have c := (ctx a.names (objects H)).extend (objects H)
  have t : Var {old} (old (V := V)) := rfl
  refine c.exObj ?_
  intro X Γ c₁ π m r u
  refine c₁.exNum ?_
  intro Z Δ c₂ ρ w i v
  refine c₂.exNum ?_
  intro W Θ _ σ h j l
  let x := r ∘ ρ ∘ σ
  let y := i ∘ σ
  let z := π ∘ ρ ∘ σ
  have p := w.trans h
  have d := m.trans p
  refine (lift₂ (x := x) (y := y) active (p.var u) (h.var v)).and ?_
  refine (Test.ofDef (part_def a b (n-e.val) (x := x) (i := y) (j := j) (y := Prod.fst ∘ z)
    ((p.var u).term H) (Bare.Endpoint.Local.Eval.number H ((h.var v).term H))
    (Bare.Endpoint.Local.Eval.number H (l.term H)) ((d.var (t.fst _)).term H))).and ?_
  apply Test.comp q (fun s => (((x s,y s),j s),(z s).2))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩⟩,rfl⟩)
  · exact d.var (Var.snd _ _)
  · exact l
  · exact h.var v
  obtain rfl : j = old := hj
  exact p.var u
end
end R5WGoodPart
