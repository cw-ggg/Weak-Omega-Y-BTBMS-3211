import R5WRead

/-! The only computation needed before old replacement is the construction
of one entry of the body. Rows are built in the head. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5WBodies
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WRead
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {P : Old V → Old V → Old V → Prop}

structure Cell (V : ℕ → U → U → Prop) (P : Old V → Old V → Old V → Prop) where
  q : Formula
  m : Matrix false q
  fr : ∀ i, q.free false i → i = 0 ∨ i = 5 ∨ 6 ≤ i
  env : ℕ → Old V
  read : ∀ σ : ℕ → Old V, (∀ i, 7 ≤ i → σ i = env i) →
    (q.Real (part V) (fun _ => True) σ (fun _ _ => False) ↔ P (σ 6) (σ 0) (σ 5))

def Written (P : Old V → Old V → Old V → Prop) (r g : Old V) :=
  ∀ z, Mem (part V) z g ↔ ∃ i x, Graph.Pair (part V) z i x ∧ P r i x

theorem written_unique (H : HeadData V) {r g h : Old V}
    (p : Written P r g) (q : Written P r h) : g = h :=
  Image.ext H.model fun z => (p z).trans (q z).symm

theorem Cell.form (t : Cell V P) : Nonempty (R5WRead.Rule V (Written P)) := by
  let w := Formula.ex 6 (.and (.eq 6 0) (.ex 0 (.ex 5 (.and (Graph.pair 3 0 5) t.q))))
  let q := Formula.all 3 (Graph.both (bel 3 5) w)
  have mw : Matrix false w := .exists' _ rfl (.both (.eq _ _) (.exists' _ rfl
    (.exists' _ rfl (.both (Pure.pair_matrix _ _ _) t.m))))
  have m : Matrix false q := .neg (.exists' _ rfl (.neg (.both
    (.neg (.both (.mem _ _) (.neg mw))) (.neg (.both mw (.neg (.mem _ _)))))))
  have f (i) (h : q.free false i) : i = 0 ∨ i = 5 ∨ 7 ≤ i := by
    have a := t.fr i
    have b := Pure.pair_slots 3 0 5 i
    simp only [q,w,Formula.all,Graph.both,Formula.imp,free,bel,forall_const] at h
    grind only
  refine ⟨q,m,f,t.env,?_⟩
  intro σ he
  simp (disch := decide) only [q,w,real_all,Graph.both_real,Real,bel,Graph.pair_real,
    update_self,update_of_ne,exists_eq_left]
  apply forall_congr'
  intro z
  apply iff_congr Iff.rfl
  apply exists_congr
  intro i
  apply exists_congr
  intro x
  apply and_congr Iff.rfl
  rw [t.read _ (by intro k l; simp (disch := omega) only [update_of_ne,he k l])]
  simp

theorem Cell.build (t : Cell V P) {r : Old V} {n : Num V} {kid : Num V → Old V}
    (read : ∀ i x, P r i x ↔ ∃ j, Mem (part V) (OldInduction.old H j) (OldInduction.old H n) ∧
      i = OldInduction.old H j ∧ x = kid j) :
    ∃ g, Written P r g ∧ Graph.OnDomain (part V) g (OldInduction.old H n) ∧
      ∀ j, Mem (part V) (OldInduction.old H j) (OldInduction.old H n) → At H g j (kid j) := by
  let σ := update t.env 6 r
  have valid i x (a : P r i x) : Mem (part V) i (OldInduction.old H n) := by
    obtain ⟨_,l,rfl,_⟩ := (read _ _).mp a; exact l
  have fn (i) (a : Mem (part V) i (OldInduction.old H n)) : ∃ y, ∀ z, P r i z ↔ z = y := by
    let j : Num V := ⟨i.val,OldInduction.down H _ _ a⟩
    refine ⟨kid j,fun z => ⟨?_,fun e => (read _ _).mpr ⟨j,a,rfl,e⟩⟩⟩
    intro e
    obtain ⟨k,_,eq,b⟩ := (read _ _).mp e
    exact b.trans (congrArg kid (show k = j from Subtype.ext (congrArg (fun u : Old V => u.val) eq.symm)))
  obtain ⟨g,d,s⟩ := Image.graph H.model t.q t.m t.fr σ _ (P r) (by
    intro i x
    rw [t.read _ (by intro k l; simp (disch := omega) only [σ,update_of_ne])]
    simp [σ]) fn
  refine ⟨g,?_,d,fun j l => (s _ _).mpr ⟨l,(read _ _).mpr ⟨j,l,rfl,rfl⟩⟩⟩
  intro z
  constructor
  · intro hz
    obtain ⟨i,x,_,p⟩ := d.1 _ hz
    exact ⟨i,x,p,((s _ _).mp ⟨z,hz,p⟩).2⟩
  rintro ⟨i,x,p,u⟩
  obtain ⟨w,hw,e⟩ := (s _ _).mpr ⟨valid i x u,u⟩
  exact (Image.pair_unique H.model e p) ▸ hw
end R5WBodies
