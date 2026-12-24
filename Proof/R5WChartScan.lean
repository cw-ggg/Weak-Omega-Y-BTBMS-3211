import R5WChartCuts

/-! Construct the internal cursor from the time of each physical prefix.
Only slots strictly below the length have a required address. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace R5WChart
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WDescent R5WModelReview OneY.PairPTO.ACA
noncomputable section
variable {U X Y K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {P : Source H n X} {D : Five H (n+2)} {A : Raw (Tests V)}
  {Γ : Set (Y → U)}

structure Scan (P : Source H n X) (D : Five H (n+2)) where
  len : Old V → Num V
  due : Old V → Num V → Event P
  gate : letI := numOrder H; ∀ r i, i < len r → Gate P (due r i)
  strict : letI := numOrder H; ∀ r i j, i < j → j < len r → due r i < due r j
  graph : letI := numOrder H
    Def V (up (up {old} nat) (events P D).code)
      (fun z => z.1.2 < len z.1.1 ∧ due z.1.1 z.1.2 = z.2)

namespace Scan
variable (B : Scan P D)

def spent (e : Event P) (r : Old V) (i : Num V) :=
  letI := numOrder H
  i < B.len r ∧ B.due r i ≤ e

theorem test {e : Y → Event P} {r : Y → Old V} {i : Y → Num V}
    (a : Term Γ (fun z => (events P D).code (e z))) (b : Term Γ (fun z => old (r z)))
    (c : Term Γ (fun z => nat (i z))) : Def V Γ (fun z => B.spent (e z) (r z) (i z)) := by
  letI := numOrder H
  let C := events P D
  have g : Def V (up Γ C.code) (fun z => i z.1 < B.len (r z.1) ∧ B.due (r z.1) (i z.1) = z.2) := by
    apply B.graph.comp (fun z : Y × Event P => ((r z.1,i z.1),z.2))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨f,hf⟩,rfl⟩⟩,rfl⟩)
    · exact Term.snd _ _
    · exact c.fst _
    obtain rfl : f = old := hf
    exact b.fst _
  have l : Def V (up Γ C.code) (fun z => z.2 ≤ e z.1) :=
    (Def.mem (a.fst C.code) (Term.snd _ _)).neg.congr fun z =>
      (not_congr (stamped P D (e z.1) z.2)).trans not_lt
  exact ((g.and l).ex C.cover).congr fun _ => ⟨fun ⟨_,⟨m,e⟩,h⟩ => ⟨m,e.le.trans h⟩,
    fun h => ⟨_,⟨h.1,rfl⟩,h.2⟩⟩

theorem locate (e : Event P) (r : Old V) :
    letI := numOrder H
    ∃ k, ∀ i, i < k ↔ B.spent e r i := by
  letI := numOrder H
  have t : Def V {nat} (fun i => B.spent e r i) :=
    B.test (e := fun _ => e) (r := fun _ => r) (i := id) (Term.const _) (Term.const _) (.inl rfl)
  obtain ⟨k,no,m⟩ := leastNum H t.neg ⟨B.len r,fun l => l.1.false⟩
  refine ⟨k,fun i => ⟨fun l => not_not.mp (m _ l),?_⟩⟩
  intro h
  apply lt_of_not_ge
  intro ge
  rcases ge.eq_or_lt with rfl|l
  · exact no h
  exact no ⟨l.trans h.1,(B.strict _ _ _ l h.1).le.trans h.2⟩

def cut (e : Event P) (r : Old V) := (B.locate e r).choose

theorem slot (e : Event P) (r : Old V) (i : Num V) :
    letI := numOrder H
    i < B.cut e r ↔ i < B.len r ∧ B.due r i ≤ e := (B.locate e r).choose_spec i

theorem read : Calc H (up {(events P D).code} old) (fun z => B.cut z.1 z.2) := by
  letI := numOrder H
  let C := events P D
  let Δ := up (up {C.code} (old (V := V))) (nat (V := V))
  have t : Term {C.code} C.code := .inl rfl
  have test : Def V (up Δ nat) (fun z => B.spent z.1.1.1 z.1.1.2 z.2) :=
    B.test (Γ := up Δ (nat (V := V))) (e := fun z => z.1.1.1) (r := fun z => z.1.1.2) (i := Prod.snd)
      (((t.fst _).fst _).fst _) (((Term.snd _ _).fst _).fst _) (Term.snd _ _)
  have lt : Def V (up Δ nat) (fun z => z.2 < z.1.2) := Def.mem (Term.snd _ _) ((Term.snd _ _).fst _)
  refine ((test.iff lt).all (numbers H)).congr ?_
  rintro ⟨⟨e,r⟩,j⟩
  change (∀ i, B.spent e r i ↔ i < j) ↔ B.cut e r = j
  constructor
  · intro h
    apply le_antisymm
    · exact le_of_not_gt fun l => ((h _).mp ((B.slot e r _).mp l)).false
    exact le_of_not_gt fun l => ((B.slot e r _).mpr ((h _).mpr l)).false
  rintro rfl i
  exact (B.slot e r i).symm

theorem mono (r : Old V) {g t : Event P} (le : g ≤ t) :
    letI := numOrder H; B.cut g r ≤ B.cut t r := by
  letI := numOrder H
  apply le_of_not_gt
  intro h
  obtain ⟨i,a⟩ := (B.slot _ _ _).mp h
  exact ((B.slot t _ _).mpr ⟨i,a.trans le⟩).false

theorem finish (r : Old V) : B.cut (last P) r = B.len r := by
  letI := numOrder H
  exact le_antisymm (le_of_not_gt fun h => ((B.slot _ _ _).mp h).1.false)
    (le_of_not_gt fun h => ((B.slot (last P) r _).mpr ⟨h,top P _⟩).false)

def cursors (T : Event P → Fibre H K S)
    (rest : ∀ g t, g ≤ t → ∀ r, (T t).member r → B.cut g r = B.cut t r →
      (T g).name r = (T t).name r ∧ (T g).key r = (T t).key r) : Cursors H T where
  cut := B.cut
  mono := fun r _ _ l _ => B.mono r l
  hit := by
    letI := numOrder H
    intro t ne many r _ j l
    obtain ⟨h,m⟩ := (B.slot _ _ _).mp l
    exact ⟨_,(B.gate r j h).hit ne many m,(B.slot _ _ _).mpr ⟨h,le_rfl⟩⟩
  read := rest

theorem changed {u e : Event P} (q : Adjacent u e) (r : Old V) (ne : B.cut u r ≠ B.cut e r) :
    letI := numOrder H
    B.cut u r < B.len r ∧ B.due r (B.cut u r) = e ∧ Gate P e ∧
    ∀ i, i < B.cut e r ↔ i ≤ B.cut u r := by
  letI := numOrder H
  have fresh (i) (l : B.cut u r ≤ i) (h : i < B.cut e r) : B.due r i = e := by
    obtain ⟨g,m⟩ := (B.slot _ _ _).mp h
    exact m.eq_or_lt.resolve_right fun v => l.not_gt ((B.slot _ _ _).mpr ⟨g,q.2 _ v⟩)
  have l := (B.mono r q.1.le).lt_of_ne ne
  have below := ((B.slot _ _ _).mp l).1
  have eq := fresh _ le_rfl l
  refine ⟨below,eq,eq ▸ B.gate r _ below,fun i => ⟨fun h => ?_,fun z => z.trans_lt l⟩⟩
  exact le_of_not_gt fun a => (B.strict r _ _ a ((B.slot _ _ _).mp h).1).ne
    (eq.trans (fresh i a.le h).symm)

theorem step (a : letI := numOrder H; KeyDecode.Numbers A) {u e : Event P}
    (q : Adjacent u e) (r : Old V) (ne : B.cut u r ≠ B.cut e r) :
    B.cut e r = A.S (B.cut u r) := by
  letI := numOrder H
  have h (i) := ((B.changed q r ne).2.2.2 i).trans (a.lt_succ _ _).symm
  exact le_antisymm (le_of_not_gt fun l => ((h _).mp l).false)
    (le_of_not_gt fun l => ((h _).mpr l).false)

end Scan
end
end R5WChart
