import R5WRegisterStamp

/-! Build the raw domain from the closed source and the one-mother
extension test. A kept positive name enrolls exactly its own entries. -/
set_option autoImplicit false
namespace R5WRegister
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {A : Raw (Tests V)} {n : ℕ}
open R5WLogic
noncomputable section

structure Origin (H : HeadData V) where
  seed : Old V → Prop
  child : O H → Old V → Old V → Prop
  seeds : Def V {old} seed
  children : Def V (up (up {mark} old) old) (fun z => child z.1.1 z.1.2 z.2)

namespace Origin
variable (O : Origin H)

def source (a : HeadClock.O H) (r : Old V) :=
  (a = zero H ∧ O.seed r) ∨ (zero H < a ∧ ∃ y, Issued H a y ∧
    Graph.OnDomain (part V) y (NatPlus.wObj H) ∧ ∃ i, At H y i r)

def stock (x : Old V) := ∃ a r, O.source a r ∧ O.child a r x

theorem source_def {a : X → HeadClock.O H} {r : X → Old V}
    (t : Term Γ (mark ∘ a)) (w : Term Γ (old ∘ r)) :
    Def V Γ (fun z => O.source (a z) (r z)) := by
  refine ((eq_mark (x := a) (y := fun _ => zero H) t (Term.const _)).and
    (O.seeds.comp r (by rintro _ rfl; exact w))).or
      ((lt_mark (x := fun _ => zero H) (y := a) (Term.const _) t).and (exOld H ?_))
  intro Y Δ π m y q
  refine (issued_def (a := a ∘ π) (g := y) (m.term t) q).and
    ((HullCatalog.on_def H (x := y) (y := fun _ => NatPlus.wObj H) q (Term.const _)).and ?_)
  exact (at_def H (g := y ∘ Prod.fst) (j := Prod.snd) (r := r ∘ π ∘ Prod.fst)
    (q.fst nat) (Term.snd _ _) ((m.term w).fst nat)).ex (numbers H)

theorem stock_def : Def V {old} O.stock := by
  refine exOrd ?_
  intro Y Δ π m a t
  refine exOld H ?_
  intro Z Θ ρ n r w
  refine (O.source_def (a := a ∘ ρ) (r := r) (n.term t) w).and ?_
  apply O.children.comp (fun z => ((a (ρ z),r z),π (ρ z)))
  rintro _ (rfl|⟨⟨_,rfl|⟨⟨j,hj⟩,rfl⟩⟩,rfl⟩)
  · exact (m.trans n).term (.inl rfl)
  · exact w
  obtain rfl : j = mark := hj
  exact n.term t

def raw (name : E → Old V → Label H) (key : E → Old V → K) (size : E → Old V → S)
    (e : E) : Fibre H K S := ⟨O.stock,name e,key e,size e⟩

theorem data {name : E → Old V → Label H} {key : E → Old V → K} (size : E → Old V → S)
    (label : Eval V (up {C.code} old) mark (fun z => tag (name z.1 z.2)))
    (less : Def V (up (up {C.code} old) old) (fun z => key z.1.1 z.1.2 < key z.1.1 z.2)) :
    TableData C (O.raw name key size) := by
  refine ⟨?_,label,less⟩
  apply O.stock_def.comp Prod.snd
  rintro _ rfl
  exact Term.snd _ _

variable (P : Setup C H n K S) {g : U}

def request (g : U) (a : HeadClock.O H) (r : Old V) :=
  O.source a r ∧ (a = zero H ∨ P.kept (view V g) a P.first)

theorem ad {a : HeadClock.O H} (k : P.kept (view V g) a P.first) (v : P.run g)
    (y : Old V) (ticket : Issued H a y) (dom : Graph.OnDomain (part V) y (NatPlus.wObj H))
    (i : Num V) (r : Old V) (hit : At H y i r) : O.request P g a r :=
  ⟨.inr ⟨((P.request v _ _).mp k).1,y,ticket,dom,i,hit⟩,.inr k⟩

theorem chosen {a : HeadClock.O H} (v : P.run g) (pos : zero H < a) {r : Old V}
    (p : O.request P g a r) : P.mother (view V g) P.first a r := by
  obtain ⟨q,k⟩ := p
  obtain ⟨_,y,t,_,i,h⟩ := q.resolve_left fun x => pos.ne x.1.symm
  obtain ⟨_,_,_,d,w,b,m⟩ := (P.request v _ _).mp (k.resolve_left pos.ne')
  obtain rfl := issued_unique t w
  exact (b.2 i _).mp h ▸ m i

/-- A local membership equality for the actual first table. In particular
`enroll` needs no global promise about eligibility of a whole sequence. -/
theorem pool (stock : (P.raw P.first).member = O.stock)
    (label : ∀ a r x, O.child a r x → (P.raw P.first).name x = ↑a)
    (g : U) (a : HeadClock.O H) (x : Old V) :
    ((P.actual (view V g) P.first).member x ∧ (P.actual (view V g) P.first).name x = ↑a) ↔
      ∃ r, O.request P g a r ∧ O.child a r x := by
  rw [P.bottom_mem,stock]
  change (_ ∧ (P.raw P.first).name x = ↑a) ↔ _
  constructor
  · rintro ⟨⟨⟨b,r,s,c⟩,act⟩,q⟩
    obtain rfl := WithBot.coe_eq_coe.mp ((label _ _ _ c).symm.trans q)
    refine ⟨r,⟨s,?_⟩,c⟩
    rw [q] at act
    rcases act with eq|⟨j,k,h⟩
    · exact .inl (WithBot.coe_eq_coe.mp eq)
    obtain rfl := WithBot.coe_eq_coe.mp h
    exact .inr k
  rintro ⟨r,⟨s,k⟩,c⟩
  have h := label _ _ _ c
  refine ⟨⟨⟨a,r,s,c⟩,?_⟩,h⟩
  rcases k with rfl|l
  · exact .inl h
  exact .inr ⟨a,l,h⟩

/-- Direct enrollment at a retained name, in the shape used by Body.enroll. -/
theorem enroll (stock : (P.raw P.first).member = O.stock)
    (label : ∀ a r x, O.child a r x → (P.raw P.first).name x = ↑a)
    (v : P.run g) {a : HeadClock.O H} (k : P.kept (view V g) a P.first)
    {y : Old V} (ticket : Issued H a y) (dom : Graph.OnDomain (part V) y (NatPlus.wObj H))
    {i : Num V} {r x : Old V} (hit : At H y i r) (c : O.child a r x) :
    (P.actual (view V g) P.first).member x ∧ (P.actual (view V g) P.first).name x = ↑a :=
  (O.pool P stock label g a x).mpr ⟨_,O.ad P k v y ticket dom i r hit,c⟩
end Origin

/-- Extensional uniqueness in the model, including absence of extraneous pairs. -/
theorem Setup.unique (P : Setup C H n K S) {g h : U} (v : P.run g) (cg : Clean V P.grid.d g)
    (w : P.run h) (ch : Clean V P.grid.d h) : g = h := by
  have sub {a b : U} (r : P.run a) (s : P.run b) (c : Clean V P.grid.d a)
      (z : U) (m : Mem V z a) : Mem V z b := by
    obtain ⟨i,l,x,t⟩ := c _ m
    obtain ⟨y,u,q⟩ := (coherent H P.grid.grid.2.2.1 (.inr rfl) (.inr rfl) r s l (.inl l)
      (.inl l) x).mp ⟨z,m,t⟩
    exact (Val.Bounded.pair_unique H q t) ▸ u
  exact Canonical.ext H g h fun z => ⟨sub v w cg z,sub w v ch z⟩

end
end R5WRegister
