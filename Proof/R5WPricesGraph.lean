import R5WPricesGroups

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WPrices
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WChanges R5WChart Classical
open HeadClock R5WRegister R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {n : Nat} {D : R5WCode.Decoder n} [LinearOrder A] [LinearOrder C] [LinearOrder B]
  {P : R5WKeys.Parts H A B} {F : Alphabet A C} {Y : Rows H}
  {x : X → Old V} {i j : X → Num V}
open Formula EdgeCode
open HeadClock.OldDef (renameOld)

abbrev Binary {W : Nat → U → U → Prop} (P : U → U → Prop) :=
  Bare.Endpoint.Inside.Def W (up {id} id) (fun z => P z.1 z.2)

theorem graph {W : Nat → U → U → Prop} (m : Head.Model W) (a : U) {P : U → U → Prop}
    (p : Binary (W := W) P) (fn : ∀ x, Mem W x a → ∃ y, ∀ z, P x z ↔ z = y) :
    ∃ f, Graph.OnDomain W f a ∧ ∀ x y, Graph.Entry W f x y ↔ Mem W x a ∧ P x y := by
  obtain ⟨φ,r,σ,h,t⟩ := p
  have pick (i) : ∃ u, σ i = Prod.fst ∨ σ i = Prod.snd ∨ ∀ x, σ i x = u := by
    rcases h i with (q|⟨⟨j,l⟩,q⟩)|⟨b,v⟩
    · exact ⟨a,.inr (.inl q)⟩
    · obtain rfl : j = id := l;exact ⟨a,.inl q.symm⟩
    exact ⟨b,.inr (.inr v)⟩
  choose d e using pick
  let w := fun i => if σ i = Prod.fst then 0 else if σ i = Prod.snd then 5 else i+6
  let env := fun i => d (i-6)
  obtain ⟨q,n,l,b⟩ := renameOld r w (width φ+7) (by
    intro i v
    have := BoundedDef.free_lt v
    unfold w;split_ifs <;> omega)
  refine Image.graph m q n ?_ env a P ?_ fn
  · intro j g
    obtain ⟨i,_,s⟩ := l _ g
    unfold w at s;split_ifs at s <;> omega
  intro x y
  refine (b _).trans (Iff.trans ?_ (t (x,y)))
  apply Iff.of_eq
  apply congrArg (Sat W φ)
  funext i
  simp only [comp_apply,w]
  split_ifs with h g
  · simp [h]
  · simp [g]
  rw [update_of_ne (by omega),update_of_ne (by omega)]
  simp only [env,Nat.add_sub_cancel]
  exact (((e i).resolve_left h).resolve_left g (x,y)).symm

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem binary {f : Old V → Old V → Prop}
    (p : Def H (up {old} old) (fun z => f z.1 z.2)) : Binary (W := part V) f := by
  obtain ⟨φ,m,e,t,v⟩ := p
  refine (Bare.Endpoint.Inside.matrix (H := H) (Γ := up {id} id) m
    (σ := fun x i => e i x) ?_).congr fun z => v z
  intro i
  rcases t i with (h|⟨⟨j,l⟩,h⟩)|⟨b,s,h⟩
  · exact .inl ⟨Prod.snd,BoundedDef.Term.snd _ _,h⟩
  · obtain rfl : j = old := l
    exact .inl ⟨Prod.fst,BoundedDef.Term.fst (show BoundedDef.Term {id} (id : Old V → _) from .inl rfl) _,h.symm⟩
  simp only [h]
  exact Bare.Endpoint.Inside.Known.const _ s

variable (a : Audit R D P F Y) (b : Letters P F)

def Writes (d : Nat) (r : Old V) (k : Num V) (x y : Old V) :=
  ∃ i, OldInduction.old H i = x ∧ Letter b (partAt a d r k i) y

theorem writes_small (d : Nat) (r : Old V) (k : Num V) : Binary (W := part V) (Writes a b d r k) := by
  refine binary (H := H) (Safe.exN H ?_)
  intro T Δ π w i u
  have o : Term H {old} (old (V := V)) := .inl rfl
  exact (Safe.eq_old_def (x := OldInduction.old H ∘ i) (y := Prod.fst ∘ π) u (w.term (o.fst _))).and
    (part_def a b d (x := fun _ => r) (y := Prod.snd ∘ π) (Term.const H (.old r.property))
      (Eval.constant H k) (Eval.number H (a := i) u) (w.term (Term.snd H _ _)))

theorem graph_exists (d : Nat) (r : Old V) (k : Num V) : ∃ g, GraphAt a b d r k g := by
  have p := writes_small a b d r k
  have t : Bare.Endpoint.Inside.Def (part V) {id} (fun x => ∃ y, Writes a b d r k x y) :=
    Bare.Endpoint.Inside.Def.ex p (NatPlus.wObj H)
  obtain ⟨l,h⟩ := t.separate H.model (NatPlus.wObj H)
  have fn (x) (m : Mem (part V) x l) : ∃ y, ∀ z, Writes a b d r k x z ↔ z = y := by
    obtain ⟨_,y,i,rfl,v,e,rfl⟩ := (h x).mp m
    refine ⟨b.code v,fun z => ⟨?_,?_⟩⟩
    · rintro ⟨j,u,w,f,rfl⟩
      obtain rfl : j = i := OldInduction.old_inj H u
      rw [WithBot.coe_eq_coe.mp (f.symm.trans e)]
    rintro rfl;exact ⟨i,rfl,v,e,rfl⟩
  obtain ⟨g,_,q⟩ := graph H.model l p fn
  refine ⟨g,fun i y => (q _ _).trans ?_⟩
  constructor
  · rintro ⟨_,j,e,w⟩
    obtain rfl : j = i := OldInduction.old_inj H e
    exact w
  intro w
  exact ⟨(h _).mpr ⟨NatPlus.mem H i,y,i,rfl,w⟩,i,rfl,w⟩

variable {J : Type} [LinearOrder J] {M : R5WClock.LocalOrder H J}

theorem Book.cover_iff (w : Book b M) (x : Y.Occ) (i : Fin (n+1)) :
    (∃ j, w.row j = a.tails x i) ↔ ∃ g, M.LECode g g ∧ GraphAt a b (n-i.val) x.val.1 x.val.2 g := by
  constructor
  · rintro ⟨j,e⟩
    refine ⟨M.code j,M.le_code.mpr le_rfl,fun k y => ?_⟩
    rw [w.atCode,e];rfl
  rintro ⟨_,⟨j,_,rfl,_,_⟩,e⟩
  exact ⟨j,funext fun k => letter_ext b fun y => (w.atCode j k y).symm.trans (e k y)⟩
end
end R5WPrices
