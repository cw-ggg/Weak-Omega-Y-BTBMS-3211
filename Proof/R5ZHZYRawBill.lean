import R5ZHZYRawNames
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5ZHZYCore
open OneY.PairPTO.ACA Second Bare.Endpoint R5WDescent R5WChoose R5WFreeze
open R5HighFuse (Tables Vec)
open R5ZHZYScan R5WGoodPart R5WPrices R5WClock R5ZHZYScan.Times
noncomputable section
variable {U Y G : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {s : Y → Vec V n} {T : Y → Tables V 1 1} {k b : ℕ} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {d : Num V → Num V} {u : Num V → Old V} {X : Input H R d u (k+1) b}
  {D : Clock X} {τ : Y → Trial X D} {x y : Y → Old V} {i : Y → Num V}


open R5ZHZYCover.Price
open R5ZHZYLayout (high_count)

theorem high (X : Input H R d u (k+1) b) (j : Fin (k+1)) (w : Y → X.Y.Occ)
    (a : Var s (fun z => (w z).val.1)) (l : Var s (fun z => OldInduction.old H (w z).val.2)) :
    Free H s T (fun z => (shapes X.audit X.quota (w z)).high.length = j.val) := by
  have r := R5WKeys.apply_test R X.names Raw.PR.id.succ (Local.Eval.number H
    (a:=fun z => (w z).val.2) (term l))
  have t := R5WPrices.offset_def R R5ZHZYCover.decoder X.names X.audit.test 0 (x:=fun z => (w z).val.1) (term a) r
  exact (simple (Local.Eval.num_eq t (Local.Eval.constant H (R5WRegister.num H j.val)))).congr
    fun z => (high_count X.audit X.quota (w z) _).symm

variable (p : Priced X)
include p in
theorem atPrice (h : Late τ) (j : Fin (k+1)) (w : Y → X.Y.Occ) {q : Y → O H}
    (a : Var s (fun z => (w z).val.1)) (l : Var s (fun z => OldInduction.old H (w z).val.2))
    (b : Var s (obj H ∘ q)) :
    Free H s (Trial.S ∘ τ) (fun z => X.code (w z) = toLex (.inl (toLex (j,q z)))) := by
  apply ((high X j w a l).and (p.price h w a l b)).congr
  intro z
  unfold Input.code R5ZHZYCover.Price.index Shape.code
  split <;> rename_i e
  · rw [toLex.injective.eq_iff,Sum.inl.injEq,toLex.injective.eq_iff,Prod.mk.injEq,Fin.ext_iff]
  exact iff_of_false (fun t => e (t.1.trans_lt j.isLt)) (by simp)

def Bill (D : Clock X) (r : Old V) (i : Num V) (l : Bool) (y : Old V) :=
  ∃ a : X.Y.active r i, let e := paid X.code ⟨(r,i),a⟩ l
                        before X.code 0 e ∧ D.name e = y

theorem bill_iff (d : PaidNames D) (w : X.Y.Occ) (l : Bool) (z : Old V) :
    Bill D w.val.1 w.val.2 l z ↔ ∃ j q, X.code w = toLex (.inl (toLex (j,q))) ∧ paidName j q l = z := by
  constructor
  · rintro ⟨_,a,t⟩
    change before X.code 0 (paid X.code w l) at a
    change D.name (paid X.code w l) = z at t
    obtain ⟨p,e⟩ := toLex.surjective (X.code w)
    cases p with
    | inl p =>
      obtain ⟨⟨j,q⟩,rfl⟩ := toLex.surjective p
      exact ⟨j,q,e.symm,(d _ _ _ e.symm l).symm.trans t⟩
    | inr i =>
      simp only [before,paid,← e,R5ZHZYScan.bill,ofLex_toLex] at a
      exact (Nat.not_lt_zero _ a).elim
  rintro ⟨j,q,e,rfl⟩
  refine ⟨w.property,?_,d _ _ _ e l⟩
  change before X.code 0 (paid X.code w l)
  simp only [before,paid,e,R5ZHZYScan.bill,ofLex_toLex]

def Sales (D : Clock X) := ∀ {Y : Type} {n : ℕ} {s : Y → Vec V n} {τ : Y → Trial X D}
    {x y : Y → Old V} {i : Y → Num V}, Late τ → ∀ l : Bool, Var s x →
    Var s (OldInduction.old H ∘ i) → Var s y →
    Free H s (Trial.S ∘ τ) (fun z => Bill D (x z) (i z) l (y z))

include p in
theorem sales (d : PaidNames D) : Sales D := by
  intro Y n s τ x y i h l a t v
  have r := active h a t
  let Z := {z // X.Y.active (x z) (i z)}
  let w : Z → X.Y.Occ := fun z => ⟨(x z.val,i z.val),z.property⟩
  let u : Z → Vec V n := s ∘ Subtype.val
  have lift {x : Y → Old V} (g : Var s x) : Var u (x ∘ Subtype.val) := by
    obtain ⟨k,e⟩ := g;exact ⟨k,fun z => e z.val⟩
  suffices q : Free H u (Trial.S ∘ τ ∘ Subtype.val) (fun z => Bill D (x z.val) (i z.val) l (y z.val)) by
    exact (r.guard (Q:=fun z => Bill D (x z) (i z) l (y z)) q).congr fun _ =>
      and_iff_right_of_imp fun ⟨g,_⟩ => g
  apply Free.congr _ (fun z => (bill_iff d (w z) l (y z.val)).symm)
  refine Free.any (lift v) ?_
  intro j
  refine Free.over (Rep.ords H) (Free.and ?_ (pay_def j l (a:=Prod.snd) (Var.last u _) ((lift v).lift _)))
  have m : Late (τ ∘ Subtype.val ∘ (Prod.fst : Z × O H → Z)) := fun z => h z.1.val
  exact atPrice p m j (w ∘ Prod.fst) (q:=Prod.snd) ((lift a).lift _) ((lift t).lift _) (Var.last u _)
end
end R5ZHZYRaw
