import R5WReadGraph

/-! A decreasing sequence of internally finite weakly decreasing rows.
The records in equal positions need not coincide when their keys agree. -/
set_option autoImplicit false
namespace R5WRead
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open BoundedDef HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U B : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {A : Raw (Tests V)}

structure Rows (H : HeadData V) (B : Type) where
  row : Num V → Old V
  rows : Admissible H row
  len : Num V → Num V
  child : Num V → Num V → Old V
  dom : ∀ n, Graph.OnDomain (part V) (row n) (OldInduction.old H (len n))
  cell : letI := numOrder H
    ∀ n j, j < len n → At H (row n) j (child n j)
  key : Old V → B
  same : Old V
  eq : letI := numOrder H
    ∀ n m j, j < len n → j < len m →
      (Graph.Entry (part V) same (child n j) (child m j) ↔ key (child n j) = key (child m j))

namespace Rows
variable (R : Rows H B)

def val (n j : Num V) := R.key (R.child n j)

def Match (n m j : Num V) : Prop :=
  letI := numOrder H
  j < R.len n ∧ j < R.len m ∧ R.val n j = R.val m j

def Changes (n j : Num V) : Prop :=
  letI := numOrder H
  ∃ m, n < m ∧ ¬R.Match n m j

theorem match_iff {g : Old V} (p : Represents H g R.row) (n m j : Num V) :
    (∃ r s x y, At H g n r ∧ At H g m s ∧ At H r j x ∧ At H s j y ∧
      Graph.Entry (part V) R.same x y) ↔ R.Match n m j := by
  letI := numOrder H
  constructor
  · rintro ⟨r,s,x,y,a,b,c,d,e⟩
    obtain rfl := (p.2 _ _).mp a
    obtain rfl := (p.2 _ _).mp b
    have u : j < R.len n := (R.dom n).domain c
    have v : j < R.len m := (R.dom m).domain d
    obtain rfl := (R.dom n).single (R.cell n j u) c
    obtain rfl := (R.dom m).single (R.cell m j v) d
    exact ⟨u,v,(R.eq _ _ _ u v).mp e⟩
  rintro ⟨u,v,e⟩
  exact ⟨_,_,_,_,(p.2 _ _).mpr rfl,(p.2 _ _).mpr rfl,R.cell n j u,R.cell m j v,
    (R.eq _ _ _ u v).mpr e⟩

theorem changesTest : Nonempty (Test H R.Changes) := by
  letI := numOrder H
  obtain ⟨g,p⟩ := R.rows
  let q := bounded 9 6 (.and (bel 0 9) (.neg (.ex 10 (.ex 11 (.ex 12 (.ex 13
    (.and (Graph.entry 7 0 10) (.and (Graph.entry 7 9 11) (.and (Graph.entry 10 5 12)
      (.and (Graph.entry 11 5 13) (Graph.entry 8 12 13)))))))))))
  have m : Matrix false q := .bd _ _ (by decide) (.both (.mem _ _) (.neg
    (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl
      (.both (Pure.entry_matrix _ _ _) (.both (Pure.entry_matrix _ _ _)
        (.both (Pure.entry_matrix _ _ _) (.both (Pure.entry_matrix _ _ _)
          (Pure.entry_matrix _ _ _)))))))))))
  have fr (i) (a : q.free false i) : i = 0 ∨ i = 5 ∨ 6 ≤ i := by
    have a1 := Pure.entry_slots 7 0 10 i
    have a2 := Pure.entry_slots 7 9 11 i
    have a3 := Pure.entry_slots 10 5 12 i
    have a4 := Pure.entry_slots 11 5 13 i
    have a5 := Pure.entry_slots 8 12 13 i
    simp only [q,bounded,bel,free,forall_const] at a
    grind only
  refine ⟨q,m,fr,update (update (fun _ => NatPlus.wObj H) 7 g) 8 R.same,by simp,?_⟩
  intro σ h n j a b
  have w : σ 6 = NatPlus.wObj H := by simpa using h 6 (by decide)
  have e : σ 7 = g := by simpa using h 7 (by decide)
  have t : σ 8 = R.same := by simpa using h 8 (by decide)
  simp (disch := decide) only [q,bounded,bel,Real,Graph.entry_real,update_self,update_of_ne,w,e,t,a,b]
  constructor
  · rintro ⟨u,l,lt,no⟩
    obtain ⟨k,rfl⟩ := NatPlus.numbers H _ l
    exact ⟨k,lt,fun eq => no ((R.match_iff p n k j).mpr eq)⟩
  rintro ⟨k,lt,no⟩
  exact ⟨_,NatPlus.mem H k,lt,fun eq => no ((R.match_iff p n k j).mp eq)⟩

theorem project {j : Num V → Num V} (gj : NumGraph V j)
    (legal : letI := numOrder H; ∀ n, j n < R.len n) :
    Admissible H (fun n => R.child n (j n)) := by
  obtain ⟨g,p⟩ := R.rows
  obtain ⟨u,t⟩ := gj
  let q := Formula.ex 9 (bounded 10 6 (.and (Graph.entry 7 0 9)
    (.and (Graph.entry 8 0 10) (Graph.entry 9 10 5))))
  have m : Matrix false q := .exists' _ rfl (.bd _ _ (by decide) (.both (Pure.entry_matrix _ _ _)
    (.both (Pure.entry_matrix _ _ _) (Pure.entry_matrix _ _ _))))
  have fr (i) (a : q.free false i) : i = 0 ∨ i = 5 ∨ 6 ≤ i := by
    have a1 := Pure.entry_slots 7 0 9 i
    have a2 := Pure.entry_slots 8 0 10 i
    have a3 := Pure.entry_slots 9 10 5 i
    simp only [q,bounded,bel,free,forall_const] at a
    grind only
  let σ := update (update (fun _ => NatPlus.wObj H) 7 g) 8 u
  let Q := fun x y => q.Real (part V) (fun _ => True)
    (update (update σ 0 x) 5 y) (fun _ _ => False)
  have eq (n y) : Q (OldInduction.old H n) y ↔ R.child n (j n) = y := by
    simp (disch := decide) only [Q,q,σ,bounded,bel,Real,Graph.entry_real,update_self,update_of_ne]
    constructor
    · rintro ⟨r,k,mk,a,b,c⟩
      obtain rfl := (p.2 n _).mp a
      obtain ⟨i,rfl⟩ := NatPlus.numbers H _ mk
      obtain rfl := (t n i).mp ((Image.entry_part H _ _ _).mp b)
      exact (R.dom n).single (R.cell n _ (legal n)) c
    rintro rfl
    exact ⟨_,_,NatPlus.mem H (j n),(p.2 n _).mpr rfl,
      (Image.entry_part H u (OldInduction.old H n) (OldInduction.old H (j n))).mpr
        ((t n _).mpr rfl),R.cell n _ (legal n)⟩
  have fn (x) (mx : Mem (part V) x (NatPlus.wObj H)) : ∃ y, ∀ z, Q x z ↔ z = y := by
    obtain ⟨n,rfl⟩ := NatPlus.numbers H _ mx
    exact ⟨_,fun z => (eq n z).trans eq_comm⟩
  obtain ⟨v,dom,e⟩ := Image.graph H.model q m fr σ _ Q (fun _ _ => Iff.rfl) fn
  exact ⟨v,dom,fun n y => (e _ _).trans ((and_iff_right (NatPlus.mem H n)).trans (eq n y))⟩

def Jump (j : Num V → Num V) (n m : Num V) : Prop :=
  letI := numOrder H
  n < m ∧ ¬R.Match n m (j n)

theorem jumpTest {j : Num V → Num V} (gj : NumGraph V j) : Nonempty (Test H (R.Jump j)) := by
  letI := numOrder H
  obtain ⟨g,p⟩ := R.rows
  obtain ⟨u,t⟩ := gj
  let q := Formula.and (bel 0 5) (bounded 10 6 (.and (Graph.entry 9 0 10)
    (.neg (.ex 11 (.ex 12 (.ex 13 (.ex 14
      (.and (Graph.entry 7 0 11) (.and (Graph.entry 7 5 12) (.and (Graph.entry 11 10 13)
        (.and (Graph.entry 12 10 14) (Graph.entry 8 13 14))))))))))))
  have m : Matrix false q := .both (.mem _ _) (.bd _ _ (by decide) (.both (Pure.entry_matrix _ _ _)
    (.neg (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl (.exists' _ rfl
      (.both (Pure.entry_matrix _ _ _) (.both (Pure.entry_matrix _ _ _)
        (.both (Pure.entry_matrix _ _ _) (.both (Pure.entry_matrix _ _ _)
          (Pure.entry_matrix _ _ _))))))))))))
  have fr (i) (a : q.free false i) : i = 0 ∨ i = 5 ∨ 6 ≤ i := by
    have a0 := Pure.entry_slots 9 0 10 i
    have a1 := Pure.entry_slots 7 0 11 i
    have a2 := Pure.entry_slots 7 5 12 i
    have a3 := Pure.entry_slots 11 10 13 i
    have a4 := Pure.entry_slots 12 10 14 i
    have a5 := Pure.entry_slots 8 13 14 i
    simp only [q,bounded,bel,free,forall_const] at a
    grind only
  refine ⟨q,m,fr,update (update (update (fun _ => NatPlus.wObj H) 7 g) 8 R.same) 9 u,by simp,?_⟩
  intro σ h n k a b
  have w : σ 6 = NatPlus.wObj H := by simpa using h 6 (by decide)
  have e : σ 7 = g := by simpa using h 7 (by decide)
  have s : σ 8 = R.same := by simpa using h 8 (by decide)
  have l : σ 9 = u := by simpa using h 9 (by decide)
  simp (disch := decide) only [q,bounded,bel,Real,Graph.entry_real,update_self,update_of_ne,w,e,s,l,a,b]
  constructor
  · rintro ⟨lt,y,my,hy,no⟩
    obtain ⟨i,rfl⟩ := NatPlus.numbers H _ my
    obtain rfl := (t n i).mp ((Image.entry_part H _ _ _).mp hy)
    exact ⟨lt,fun eq => no ((R.match_iff p n k (j n)).mpr eq)⟩
  rintro ⟨lt,no⟩
  exact ⟨lt,_,NatPlus.mem H (j n),
    (Image.entry_part H u (OldInduction.old H n) (OldInduction.old H (j n))).mpr ((t n _).mpr rfl),
    fun eq => no ((R.match_iff p n k (j n)).mp eq)⟩

variable [LinearOrder B]

/-- The shorter word wins when the longer word continues at the first difference. -/
def Earlier (m n : Num V) : Prop :=
  letI := numOrder H
  ∃ i, i < R.len n ∧ (∀ k, k < i → R.Match n m k) ∧
    (i < R.len m → R.val m i < R.val n i)

def Weak : Prop :=
  letI := numOrder H
  ∀ n i j, i ≤ j → j < R.len n → R.val n j ≤ R.val n i

/-- Every row contributes an actual child. The least unstable coordinate
moves weakly right. A later row cannot end there because it too must fall. -/
theorem pivots (h : letI := numOrder H; KeyDecode.Numbers A)
    (weak : R.Weak) :
    letI := numOrder H
    (∀ n m, n < m → R.Earlier m n) →
    ∃ j f, NumGraph V j ∧ NumGraph V f ∧ (∀ n, j n < R.len n) ∧
      Antitone (fun n => R.val n (j n)) ∧
      ∀ n, n < f n ∧ R.val (f n) (j (f n)) < R.val n (j n) := by
  letI := numOrder H
  intro desc
  obtain ⟨T⟩ := R.changesTest
  obtain ⟨j,gj,s⟩ := T.seek fun n => ⟨R.len n,A.S n,h.step n,fun p => lt_irrefl _ p.1⟩
  have fixed (n m) (l : n < m) (k) (e : k < j n) : R.Match n m k :=
    Classical.byContradiction fun ne => (s n).2 k e ⟨m,l,ne⟩
  have mono : Monotone j := by
    intro n m l
    rcases l.eq_or_lt with rfl|lt
    · exact le_rfl
    apply le_of_not_gt
    intro bad
    obtain ⟨t,r,no⟩ := (s m).1
    obtain ⟨_,a,b⟩ := fixed n m lt _ bad
    obtain ⟨_,c,d⟩ := fixed n t (lt.trans r) _ bad
    exact no ⟨a,c,b.symm.trans d⟩
  have diff (n m) (l : n < m) : ∃ i, j n ≤ i ∧ i < R.len n ∧
      (∀ k, k < i → R.Match n m k) ∧ (i < R.len m → R.val m i < R.val n i) := by
    obtain ⟨i,u,v,b⟩ := desc n m l
    refine ⟨i,le_of_not_gt fun e => ?_,u,v,b⟩
    obtain ⟨_,a,t⟩ := fixed n m l _ e
    exact (b a).ne t.symm
  have legal (n) : j n < R.len n := by
    obtain ⟨_,l,u,_⟩ := diff n _ (h.step n)
    exact l.trans_lt u
  have pair (n m) (l : n < m) : R.val m (j m) < R.val n (j n) ∨
      R.Match n m (j n) ∧ R.val m (j m) ≤ R.val n (j n) := by
    obtain ⟨i,u,_,v,b⟩ := diff n m l
    have w := weak m _ _ (mono l.le) (legal m)
    rcases u.eq_or_lt with eq|lt
    · rw [← eq] at b
      exact .inl (w.trans_lt (b ((mono l.le).trans_lt (legal m))))
    exact .inr ⟨v _ lt,w.trans_eq (v _ lt).2.2.symm⟩
  obtain ⟨J⟩ := R.jumpTest gj
  obtain ⟨f,gf,jump⟩ := J.seek fun n => (s n).1
  refine ⟨j,f,gj,gf,legal,?_,?_⟩
  · intro n m le
    rcases le.eq_or_lt with rfl|l
    · exact le_rfl
    exact (pair n m l).elim le_of_lt And.right
  intro n
  obtain ⟨l,ne⟩ := (jump n).1
  exact ⟨l,(pair n _ l).resolve_right fun b => ne b.1⟩

/-- The output is an old graph of actual entries of the input rows. -/
theorem extract (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    (weak : R.Weak) :
    letI := numOrder H
    (∀ n m, n < m → R.Earlier m n) →
    ∃ v, Admissible H v ∧ StrictAnti (R.key ∘ v) ∧
      ∀ k, ∃ n j, j < R.len n ∧ R.child n j = v k := by
  letI := numOrder H
  intro desc
  obtain ⟨j,f,gj,gf,legal,anti,drop⟩ := R.pivots h weak desc
  obtain ⟨b,⟨u,t⟩,_,step⟩ := iterateGraph names h gf
  have compute : Calc H {nat} b :=
    (Def.entry (Term.const u.val) ((show Term {nat} (nat (V := V)) from .inl rfl).fst nat)
      (Term.snd _ _)).congr fun z => (t _ _).trans eq_comm
  have inc : StrictMono b := strictThrough names h (R := fun i k => b i < b k)
    (fun i => Eval.num_lt (H := H) (Eval.constant H (b i)) compute)
    (fun i => by rw [step]; exact (drop _).1) (fun _ _ _ => lt_trans)
  refine ⟨_,R5WLogic.precomp H t (R.project gj legal),?_,fun k => ⟨b k,_,legal _,rfl⟩⟩
  intro i k l
  have le : A.S i ≤ k := le_of_not_gt fun c => l.not_ge ((h.lt_succ _ _).mp c)
  have a := anti (inc.monotone le)
  rw [step] at a
  exact a.trans_lt (drop _).2

#print axioms pivots
#print axioms extract
end Rows
end R5WRead
