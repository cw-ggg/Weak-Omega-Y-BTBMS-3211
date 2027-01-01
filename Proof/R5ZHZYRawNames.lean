import R5ZHZYRawTime
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5ZHZYCore
open OneY.PairPTO.ACA Second Bare.Endpoint R5WDescent R5WChoose
open R5HighFuse (Tables Vec)
open R5ZHZYScan R5ZHZYScan.Times R5WClock
noncomputable section
variable {U Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {s : Y → Vec V n} {T : Y → Tables V 1 1} {k b : ℕ} {x y : Y → Old V}

def Pre (x y : Old V) := ∃ a b c d, Graph.Pair (part V) x a b ∧ Graph.Pair (part V) y c d ∧
  (Mem (part V) a c ∨ a = c ∧ Mem (part V) b d)

theorem pre (v : Value H s T x) (w : Value H s T y) : Free H s T (fun t => Pre (x t) (y t)) := by
  apply atom (B:=Pre) v w
  let r := push (push s)
  have a := (Var.here r).up.up.up
  have b := (Var.here (push r)).up.up
  have c := (Var.here (push (push r))).up
  have d := Var.here (push (push (push r)))
  exact Rep.ex (Rep.ex (Rep.ex (Rep.ex ((Rep.pair (Var.here s).up.up.up.up.up a b).and
    ((Rep.pair (Var.here (push s)).up.up.up.up c d).and
      ((Rep.mem a c).or ((Rep.eq a c).and (Rep.mem b d))))))))

abbrev stamp (q : O H) (l : Bool) := HeadClock.next H (side q l)
abbrev gap (H : HeadData V) := stamp (HeadClock.omega H) false
abbrev paidName (i : Fin (k+1)) (q : O H) (l : Bool) :=
  R5ZHZYCore.address i (HeadClock.add H (gap H) (stamp q l))

open Local R5WFreeze.Safe in
theorem stamp_def (l : Bool) {Γ : Set (Y → U)} {a b : Y → O H}
    (t : Term H Γ (mark ∘ a)) (v : Term H Γ (mark ∘ b)) :
    Def H Γ (fun z => stamp (a z) l = b z) := by
  have d : Def H Γ (fun z => ∃ q, side (a z) l = q ∧ HeadClock.next H q = b z) := by
    refine exOrd ?_
    intro Z Δ π m q w
    exact (side_def l (m.term t) w).and (next_def w (m.term v))
  exact d.congr fun _ => by rw [exists_eq_left']

theorem pay_def (j : Fin (k+1)) (l : Bool) {a : Y → O H}
    (t : Var s (obj H ∘ a)) (v : Var s y) : Free H s T (fun z => paidName j (a z) l = y z) := by
  let Z := (Y × O H) × O H
  have q := Var.last s (obj H)
  have u := Var.last (extend s (obj H)) (obj H)
  have p : Free H s T (fun z => ∃ i, stamp (a z) l = i ∧ ∃ w,
      HeadClock.add H (gap H) i = w ∧ R5ZHZYCore.address j w = y z) := by
    refine Free.over (Rep.ords H) (Free.and ?_ (Free.over (Rep.ords H) (Free.and ?_ ?_)))
    · exact simple (stamp_def l (a:=a ∘ Prod.fst) (b:=Prod.snd) (term (t.lift _)) (term q))
    · exact simple (add_def (x:=fun _ : Z => gap H) (y:=fun z => z.1.2) (z:=Prod.snd)
        (Local.Term.const H (.old (obj H (gap H)).property)) (term (q.lift _)) (term u))
    exact .ofRep (Rep.keyEq H j.val u ((v.lift _).lift _))
  exact p.congr fun _ => by simp only [exists_eq_left']

variable [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  {d : Num V → Num V} {u : Num V → Old V} {X : Input H R d u (k+1) b} (D : Clock X)

def BareNames (D : Clock X) := ∀ i h l, D.name (bare X.code i h l) =
  R5ZHZYCore.address (0 : Fin (k+1)) (stamp (HeadClock.cast H i) l)

def PaidNames (D : Clock X) := ∀ w : X.Y.Occ, ∀ j q, X.code w = toLex (.inl (toLex (j,q))) →
  ∀ l, D.name (paid X.code w l) = paidName j q l

theorem pre_iff {e f : X.E} (a : before X.code 0 e) (b : before X.code 0 f) :
    Pre (D.name e) (D.name f) ↔ e < f := by
  have h : Pre (D.name e) (D.name f) ↔ R5ZHZYTrace.atTime (D.block e) (D.tick e) <
      R5ZHZYTrace.atTime (D.block f) (D.tick f) := by
    simp only [Pre,Schedule.name,R5ZHZYCore.address,key,← NameCode.pair_eq (H:=H),
      Prod.Lex.lt_iff,R5ZHZYTrace.atTime,ofLex_toLex]
    constructor
    · rintro ⟨_,_,_,_,p,q,r⟩
      obtain ⟨rfl,rfl⟩ := NameCode.pair_inj p
      obtain ⟨rfl,rfl⟩ := NameCode.pair_inj q
      exact r.imp (fun g => Fin.lt_def.mpr ((digit_strict H).lt_iff_lt.mp g))
        (fun g => ⟨Fin.ext ((digit_strict H).injective (obj_inj H g.1)),g.2⟩)
    exact fun r => ⟨_,_,_,_,rfl,rfl,r.imp (fun g => digit_strict H (Fin.lt_def.mp g))
      (fun g => ⟨by rw [g.1],g.2⟩)⟩
  rw [h]
  refine ⟨fun t => ?_,D.lt _ _ a b⟩
  rcases lt_trichotomy e f with l|rfl|l
  · exact l
  · exact t.false.elim
  exact (t.asymm (D.lt _ _ b a l)).elim
end
end R5ZHZYRaw
