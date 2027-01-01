import R5ZHZYRawImage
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

theorem bareName (h : BareNames D) (t : Var s (OldInduction.old H ∘ i)) :
    Value H s T (fun z => D.name (bareDue X.code (i z))) := by
  let o := obj H
  let j := fun z => HeadClock.next H (HeadClock.cast H (i z))
  let W := T ∘ (Prod.fst : Y × Old V → Y)
  have m : Free H (push s) W (fun z => Longer H (bump H (i z.1))) := by
    have g : Free H (push s) W (fun z => ∃ q, j z.1 = q ∧ HeadClock.cast H (num H 1) < q) := by
      refine Free.over (Rep.ords H) (Free.and ?_ ?_)
      · exact simple (Safe.next_def (x:=fun z : (Y × Old V) × O H => HeadClock.cast H (i z.1.1))
          (y:=Prod.snd) (term (t.up.lift o)) (term (Var.last _ o)))
      exact atom (B:=Mem (part V)) (constant (o (HeadClock.cast H (num H 1)))) (value (Var.last _ o))
        (Rep.mem (Var.here _).up (.here _))
    exact g.congr fun z => by rw [exists_eq_left',Longer,bump_cast]
  have d : Free H (push s) W (fun z => R5ZHZYCore.address (0 : Fin (k+1)) (stamp (j z.1) true) = z.2) := by
    have g : Free H (push s) W (fun z => ∃ q, j z.1 = q ∧ ∃ r, stamp q true = r ∧
        R5ZHZYCore.address (0 : Fin (k+1)) r = z.2) := by
      refine Free.over (Rep.ords H) (Free.and ?_ (Free.over (Rep.ords H) (Free.and ?_ ?_)))
      · exact simple (Safe.next_def (x:=fun z : (Y × Old V) × O H => HeadClock.cast H (i z.1.1))
          (y:=Prod.snd) (term (t.up.lift o)) (term (Var.last _ o)))
      · exact simple (stamp_def true (a:=fun z : ((Y × Old V) × O H) × O H => z.1.2) (b:=Prod.snd)
          (term ((Var.last _ o).lift o)) (term (Var.last _ o)))
      exact .ofRep (Rep.keyEq H 0 (Var.last _ o) (((Var.here s).lift o).lift o))
    exact g.congr fun z => by simp
  apply ((m.and d).or (m.neg.and (constant (D.name X.startCut)))).congr
  intro z
  dsimp only [bareDue]
  split <;> rename_i g
  · simp only [g,true_and,not_true_eq_false,false_and,or_false,j]
    rw [h _ g true,bump_cast]
  simp only [g,false_and,not_false_eq_true,true_and,false_or]

def DuePaid (D : Clock X) (t : Trial X D) (x : Old V) (i : Num V) :=
  ∃ y, Bill D x i true y ∧ ¬ Pre (D.name t.e) y

theorem duePaid (g : Sales D) (a : Var s (fun t => D.name (τ t).e)) (v : Var s x)
    (t : Var s (OldInduction.old H ∘ i)) : Free H s (Trial.S ∘ τ)
    (fun z => middle X.code < (τ z).e ∧ DuePaid D (τ z) (x z) (i z)) := by
  let Z := {z // middle X.code < (τ z).e}
  have m : Late (τ ∘ Subtype.val ∘ (Prod.fst : Z × Old V → Z)) := fun z => z.1.property
  let u : Z → Vec V n := s ∘ Subtype.val
  have lift {x : Y → Old V} (h : Var s x) : Var u (x ∘ Subtype.val) := by
    obtain ⟨k,e⟩ := h;exact ⟨k,fun z => e z.val⟩
  exact (late (τ:=τ) a).guard (Q:=fun z => DuePaid D (τ z) (x z) (i z))
    (Free.ex ((g (i:=fun z : Z × Old V => i z.1.val) m true (lift v).up (lift t).up (.here _)).and
      (pre (value (lift a).up) (value (.here _))).neg))

theorem spent (t : Trial X D) (x : Old V) (i : Num V) :
    smallLt H i (X.cursor t.e x) ↔
      smallLt H i (X.Y.clear x) ∧ ¬ Pre (D.name t.e) (D.name (bareDue X.code i)) ∨
      middle X.code < t.e ∧ DuePaid D t x i := by
  have b := Times.earlier _ (bare_before X.code i) (by trivial : before X.code 1 (middle X.code))
  have a := X.layout.slot X.rising t.e x i
  have v := X.Y.le x
  let c := X.code
  let B := X.Y
  rw [pre_iff D t.early b,not_lt]
  apply a.trans
  change smallLt H i (B.len x) ∧ due c x i ≤ t.e ↔ smallLt H i (B.clear x) ∧ bareDue c i ≤ t.e ∨ _
  unfold due
  split <;> rename_i w
  · have no : ¬smallLt H i (B.clear x) := by letI := numOrder H;exact w.1.not_gt
    rw [or_iff_right (fun l => no l.1)]
    let e := paid c ⟨(x,i),w⟩ true
    constructor
    · rintro ⟨_,l⟩
      have m : before c 0 e := (show e ≤ t.e from l).eq_or_lt.elim
        (fun f => f.symm ▸ t.early) (fun f => Times.earlier c f (grows _ t.early))
      exact ⟨(low_paid ..).trans_le l,_,⟨w,m,rfl⟩,mt (pre_iff D t.early m).mp l.not_gt⟩
    rintro ⟨_,_,⟨_,h,rfl⟩,p⟩
    exact ⟨w.2,le_of_not_gt (mt (pre_iff D t.early h).mpr p)⟩
  rw [or_iff_left (by rintro ⟨_,_,⟨h,_⟩,_⟩;exact w h)]
  letI := numOrder H
  exact ⟨fun l => ⟨lt_of_not_ge fun e => w ⟨e,l.1⟩,l.2⟩,fun l => ⟨l.1.trans_le v,l.2⟩⟩
end
end R5ZHZYRaw
