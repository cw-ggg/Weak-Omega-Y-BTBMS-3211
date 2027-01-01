import R5ZHZYRawBill
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZHZYRaw
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle R5ZHZYCore
open OneY.PairPTO.ACA Second Bare.Endpoint R5WDescent R5WChoose R5WFreeze
open R5HighFuse (Tables Vec)
open R5ZHZYScan R5WChart R5WRegister R5WClock R5ZHZYScan.Times
noncomputable section
variable {U Y G : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {s : Y → Vec V n} {T : Y → Tables V 1 1} {k b : ℕ} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {d : Num V → Num V} {u : Num V → Old V} {X : Input H R d u (k+1) b}
  {D : Clock X} {τ : Y → Trial X D} {x y : Y → Old V} {i : Y → Num V}



theorem late (v : Var s (fun t => D.name (τ t).e)) :
    Free H s (Trial.S ∘ τ) (fun z => middle X.code < (τ z).e) :=
  (pre (constant (D.name (middle X.code))) (value v)).congr fun z =>
    pre_iff D (by trivial) (τ z).early

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem earlyStamp (H : HeadData V) (j : Fin (k+1)) (l : Bool)
    (t : Var s (OldInduction.old H ∘ i)) (v : Var s x) :
    Free H s T (fun z => R5ZHZYCore.address j (stamp (HeadClock.cast H (i z)) l) = x z) := by
  have q : Free H s T (fun z => ∃ u, stamp (HeadClock.cast H (i z)) l = u ∧ R5ZHZYCore.address j u = x z) := by
    refine Free.over (Rep.ords H) (Free.and ?_ (.ofRep (Rep.keyEq H j.val (Var.last _ _) (v.lift _))))
    exact simple (stamp_def l (a:=fun z : Y × O H => HeadClock.cast H (i z.1)) (b:=Prod.snd)
      (term (t.lift _)) (term (Var.last _ _)))
  exact q.congr fun _ => by rw [exists_eq_left']

variable (D)
def FrontImage (D : Clock X) (x : Old V) := ∃ e, e ≤ middle X.code ∧ D.name e = x

theorem frontImage (h : BareNames D) (v : Var s x) : Free H s T (fun t => FrontImage D (x t)) := by
  let o := OldInduction.old H
  have t := Var.last s o
  have m : Free H (extend s o) (T ∘ Prod.fst) (fun z => Longer H z.2) :=
    atom (B:=Mem (part V)) (constant (o (num H 1))) (value t) (Rep.mem (Var.here _).up (.here _))
  have test (e : X.E) : Free H s T (fun u => D.name e = x u) :=
    atom (B:=Eq) (constant _) (value v) (Rep.eq (Var.here _).up (.here _))
  have a : Free H s T (fun z => ∃ i, Longer H i ∧ ∃ l,
      R5ZHZYCore.address (0 : Fin (k+1)) (stamp (HeadClock.cast H i) l) = x z) := by
    refine Free.over (Rep.numbers H) (m.and (Free.any t ?_))
    exact fun l => earlyStamp H _ l (i:=Prod.snd) t (v.lift _)
  apply ((test X.startCut).or (a.or (test (middle X.code)))).congr
  intro z
  constructor
  · rintro (f|⟨i,g,l,f⟩|f)
    · exact ⟨_,(fm _).le,f⟩
    · exact ⟨_,(high_bare _ i g l).le,(h i g l).trans f⟩
    exact ⟨_,le_rfl,f⟩
  rintro ⟨e,g,f⟩
  rcases cases_cut _ e with rfl|⟨i,w,l,rfl⟩|rfl|⟨u,l,rfl⟩|rfl
  · exact .inl f
  · exact .inr (.inl ⟨i,w,l,(h i w l).symm.trans f⟩)
  · exact .inr (.inr f)
  · exact (g.not_gt (low_paid ..)).elim
  exact (g.not_gt (ml _)).elim

def BackImage (D : Clock X) (x : Old V) := ∃ r i l, Bill D r i l x

theorem backImage (g : Sales D) (h : Late τ) (v : Var s x) :
    Free H s (Trial.S ∘ τ) (fun t => BackImage D (x t)) := by
  let Z := (Y × Old V) × Num V
  have m : Late (τ ∘ Prod.fst ∘ (Prod.fst : Z → _)) := fun z => h z.1.1
  refine Free.ex (Free.over (Rep.numbers H) (Free.any (Var.last _ _) ?_))
  exact fun l => g (i:=Prod.snd) m l ((Var.here s).lift _) (Var.last _ _) (v.up.lift _)

theorem earlier (a : BareNames D) (g : Sales D) : Earlier D := by
  let Y := Trial X D × Old V
  let s := push (now D)
  let t : Y → Trial X D := Prod.fst
  let T := Trial.S ∘ t
  have v := Var.here (now D)
  have w : Var s (fun z => D.name (t z).e) := ⟨1,fun _ => rfl⟩
  have l := late (τ:=t) w
  let Z := {z : Y // middle X.code < (t z).e}
  have b := l.guard (Q:=fun z => BackImage D z.2) (backImage D g
    (τ:=t ∘ (Subtype.val : Z → Y)) (fun z => z.property) ⟨0,fun _ => rfl⟩)
  apply ((pre (T:=T) (H:=H) (value v) (value w)).and ((frontImage D a v).or b)).congr
  intro z
  have k := z.1.early
  constructor
  · rintro ⟨p,⟨e,m,f⟩|⟨_,r,i,l,o,h,f⟩⟩
    · have b : before X.code 0 e := m.eq_or_lt.elim (fun e => e.symm ▸ (by trivial : before X.code 0 (middle X.code)))
        (fun l => Times.earlier _ l (by trivial))
      exact ⟨e,(pre_iff D b k).mp (f.symm ▸ p),f⟩
    exact ⟨_,(pre_iff D h k).mp (f.symm ▸ p),f⟩
  rintro ⟨e,h,f⟩
  have q := Times.earlier _ h (grows _ k)
  refine ⟨f ▸ (pre_iff D q k).mpr h,?_⟩
  rcases le_or_gt e (middle X.code) with l|l
  · exact .inl ⟨e,l,f⟩
  refine .inr ⟨l.trans h,?_⟩
  rcases cases_cut _ e with rfl|⟨i,w,j,rfl⟩|rfl|⟨u,j,rfl⟩|rfl
  · exact (l.asymm (fm _)).elim
  · exact (l.asymm (high_bare ..)).elim
  · exact l.false.elim
  · exact ⟨_,_,j,u.property,q,f⟩
  exact (Nat.not_lt_zero _ q).elim
end
end R5ZHZYRaw
