import R5ZHZYRawCursor
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5ZHZYCore
open OneY.PairPTO.ACA Second Bare.Endpoint R5WDescent R5WChoose R5WFreeze
open R5HighFuse (Tables Vec)
open R5ZHZYScan R5WRegister
open R5WChart (Longer)
open R5WClock R5ZHZYScan.Times
noncomputable section
variable {U Y G : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {s : Y → Vec V n} {T : Y → Tables V 1 1} {k b : ℕ} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {d : Num V → Num V} {u : Num V → Old V} {X : Input H R d u (k+1) b}
  {D : Clock X} {τ : Y → Trial X D} {x y : Y → Old V} {i : Y → Num V}



open Canonical (numOrder)

theorem below (h : BareNames D) (g : Sales D) (a : Var s (fun t => D.name (τ t).e)) (v : Var s x)
    (t : Var s (OldInduction.old H ∘ i)) : Free H s (Trial.S ∘ τ)
    (fun z => smallLt H (i z) (X.cursor (τ z).e (x z))) := by
  have r : Free H s (Trial.S ∘ τ) (fun z => smallLt H (i z) (X.Y.clear (x z))) := by
    apply compile (Safe.below (Safe.clear_read R X.names)) (fun z => (x z,i z))
    rintro _ (rfl|⟨⟨f,e⟩,rfl⟩)
    · exact ⟨_,value t,fun _ => rfl⟩
    obtain rfl : f = Local.old := e
    exact ⟨_,value v,fun _ => rfl⟩
  exact ((r.and (pre (value a) (bareName h t)).neg).or (duePaid g a v t)).congr fun _ => (spent ..).symm

theorem cursorRead (h : BareNames D) (g : Sales D) (a : Var s (fun t => D.name (τ t).e)) (v : Var s x) :
    Value H s (Trial.S ∘ τ) (cursor X (Trial.e ∘ τ) x) := by
  let o := OldInduction.old H
  let Z := ((Y × Old V) × Num V) × Num V
  let t : Z → Trial X D := fun z => τ z.1.1.1
  have q := Var.last (push s) o
  have r := Var.last (extend (push s) o) o
  have u := below (τ:=t) (x:=fun z : Z => x z.1.1.1) (i:=Prod.snd) h g
    ((a.up.lift o).lift o) ((v.up.lift o).lift o) r
  let f := fun z => X.cursor (τ z).e (x z)
  have c : Free H (push s) (Trial.S ∘ τ ∘ Prod.fst) (fun z => ∃ j,
      o j = z.2 ∧ ∀ i, smallLt H i (f z.1) ↔ smallLt H i j) := by
    refine Free.over (Rep.numbers H) (Free.and (.ofRep (Rep.eq q ((Var.here s).lift o))) ?_)
    exact Free.every (Rep.numbers H) (u.iff (.ofRep (Rep.mem r (q.lift o))))
  apply c.congr
  intro z
  constructor
  · rintro ⟨j,e,l⟩
    have b : f z.1 = j := by
      letI := numOrder H
      exact le_antisymm (le_of_not_gt fun t => ((l _).mp t).false) (le_of_not_gt fun t => ((l _).mpr t).false)
    exact (congrArg o b).trans e
  exact fun e => ⟨_,e,fun _ => Iff.rfl⟩

theorem raw (ev : Local.Eval H {Local.old} mark X.p.code) (h : BareNames D) (g : Sales D) :
    ∃ z, RawData D z :=
  join D ev (earlier D h g) (cursorRead (τ:=Prod.fst) h g ⟨1,fun _ => rfl⟩ (.here _))

theorem actual (ev : Local.Eval H {Local.old} mark X.p.code) (p : Priced X)
    (h : BareNames D) (d : PaidNames D) : ∃ z, RawData D z := raw ev h (sales p d)

theorem empty (ev : Local.Eval H {Local.old} mark X.p.code) (h : BareNames D)
    (no : ∀ _ : X.Y.Occ, False) : ∃ z, RawData D z := by
  refine raw ev h ?_
  intro Y n s τ x y i l b v t w
  refine Free.ofRep ((Rep.eq v v).neg.congr ?_)
  intro z
  exact iff_of_false (not_not.mpr rfl) (fun ⟨a,_⟩ => no ⟨(x z,i z),a⟩)
end
end R5ZHZYRaw
