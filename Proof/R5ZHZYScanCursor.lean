import R5ZHZYScanTime
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZHZYScan.Times
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WDescent R5WModelReview OneY.PairPTO.ACA
open R5ZHZYCover.Price.Shape
open R5WChart (Rows Longer)
noncomputable section
variable {U Y K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {m b : ℕ} {B : Rows H} (c : B.Occ → Block m b (O H)) {Γ : Set (Y → U)}

open Classical in
def bareDue (i : Num V) : Cut c :=
  if h : Longer H (bump H i) then bare c _ h true else first c

theorem bare_before (i : Num V) : bareDue c i < middle c := by
  unfold bareDue
  split
  · exact high_bare ..
  exact fm c

open Classical in
def due (r : Old V) (i : Num V) : Cut c :=
  if a : B.active r i then paid c ⟨(r,i),a⟩ true else bareDue c i

theorem gate (r : Old V) (i : Num V) :
    due c r i = first c ∨ ∃ t, Adjacent t (due c r i) := by
  unfold due bareDue
  split
  · exact .inr ⟨_,paid_pair ..⟩
  split
  · exact .inr ⟨_,bare_pair ..⟩
  exact .inl rfl

structure Layout (c : B.Occ → Block m b (O H)) where
  events : Events V (Cut c)
  stamp : Stamped events
  graph : letI := numOrder H
    Def V (up (up {old} nat) events.code) (fun z => z.1.2 < B.len z.1.1 ∧ due c z.1.1 z.1.2 = z.2)

def Rising := letI := numOrder H
  ∀ x y : B.Occ, x.val.1 = y.val.1 → x.val.2 < y.val.2 → c x < c y

variable {c} (L : Layout c) (q : Rising c)
theorem bare_strict : letI := numOrder H; StrictMono (bareDue c) := by
  letI := numOrder H
  intro i j l
  have lt : HeadClock.cast H (bump H i) < HeadClock.cast H (bump H j) := by
    rw [bump_cast,bump_cast]
    exact R5WClock.next_strict H l
  have pos : Longer H (bump H j) := by
    refine lt_of_le_of_lt ?_ lt
    change HeadClock.cast H (bump H (num H 0)) ≤ _
    rw [bump_cast,bump_cast]
    apply (R5WClock.next_strict H).monotone
    exact le_of_not_gt fun t => (PacketTower.zero H).choose_spec.2 i.val t
  unfold bareDue
  rw [dif_pos pos]
  split
  · exact (bare_lt c _ _ _ _ _ _).mpr (.inl lt)
  exact low_bare ..

include q in
theorem inc : letI := numOrder H
    ∀ r i j, i < j → j < B.len r → due c r i < due c r j := by
  letI := numOrder H
  intro r i j l h
  unfold due
  split <;> rename_i a
  · rw [dif_pos (show B.active r j from ⟨a.1.trans l.le,h⟩)]
    exact (paid_lt c _ _ _ _).mpr (.inl (q _ _ rfl l))
  split
  · exact (bare_before _ _).trans (low_paid ..)
  exact bare_strict l

namespace Layout
def spent (c : B.Occ → Block m b (O H)) (e : Cut c) (r : Old V) (i : Num V) :=
  letI := numOrder H
  i < B.len r ∧ due c r i ≤ e

include L in
theorem test {e : Y → Cut c} {r : Y → Old V} {i : Y → Num V}
    (a : Term Γ (fun z => (L.events).code (e z))) (b : Term Γ (fun z => old (r z)))
    (v : Term Γ (fun z => nat (i z))) : Def V Γ (fun z => spent (B := B) c (e z) (r z) (i z)) := by
  letI := numOrder H
  let C := L.events
  have g : Def V (up Γ C.code) (fun z => i z.1 < B.len (r z.1) ∧ due c (r z.1) (i z.1) = z.2) := by
    apply L.graph.comp (fun z : Y × Cut c => ((r z.1,i z.1),z.2))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨f,hf⟩,rfl⟩⟩,rfl⟩)
    · exact Term.snd _ _
    · exact v.fst _
    obtain rfl : f = old := hf
    exact b.fst _
  have l : Def V (up Γ C.code) (fun z => z.2 ≤ e z.1) :=
    (Def.mem (a.fst C.code) (Term.snd _ _)).neg.congr fun z =>
      (not_congr (L.stamp (e z.1) z.2)).trans not_lt
  exact ((g.and l).ex C.cover).congr fun _ => ⟨fun ⟨_,⟨m,e⟩,h⟩ => ⟨m,e.le.trans h⟩,
    fun h => ⟨_,⟨h.1,rfl⟩,h.2⟩⟩

include q L in
theorem locate (e : Cut c) (r : Old V) :
    letI := numOrder H
    ∃ k, ∀ i, i < k ↔ spent (B := B) c e r i := by
  letI := numOrder H
  have t : Def V {nat} (fun i => spent (B := B) c e r i) :=
    L.test (e := fun _ => e) (r := fun _ => r) (i := id) (Term.const _) (Term.const _) (.inl rfl)
  obtain ⟨k,no,m⟩ := leastNum H t.neg ⟨B.len r,fun l => l.1.false⟩
  refine ⟨k,fun i => ⟨fun l => not_not.mp (m _ l),?_⟩⟩
  intro h
  apply lt_of_not_ge
  intro ge
  rcases ge.eq_or_lt with rfl|l
  · exact no h
  exact no ⟨l.trans h.1,(inc q _ _ _ l h.1).le.trans h.2⟩

def cut (e : Cut c) (r : Old V) := (L.locate q e r).choose

theorem slot (e : Cut c) (r : Old V) (i : Num V) :
    letI := numOrder H
    i < L.cut q e r ↔ i < B.len r ∧ due c r i ≤ e := (L.locate q e r).choose_spec i

theorem read : Calc H (up {(L.events).code} old) (fun z => L.cut q z.1 z.2) := by
  letI := numOrder H
  let C := L.events
  let Δ := up (up {C.code} (old (V := V))) (nat (V := V))
  have t : Term {C.code} C.code := .inl rfl
  have test : Def V (up Δ nat) (fun z => spent (B := B) c z.1.1.1 z.1.1.2 z.2) :=
    L.test (Γ := up Δ (nat (V := V))) (e := fun z => z.1.1.1) (r := fun z => z.1.1.2) (i := Prod.snd)
      (((t.fst _).fst _).fst _) (((Term.snd _ _).fst _).fst _) (Term.snd _ _)
  have lt : Def V (up Δ nat) (fun z => z.2 < z.1.2) := Def.mem (Term.snd _ _) ((Term.snd _ _).fst _)
  refine ((test.iff lt).all (numbers H)).congr ?_
  rintro ⟨⟨e,r⟩,j⟩
  change (∀ i, spent (B := B) c e r i ↔ i < j) ↔ L.cut q e r = j
  constructor
  · intro h
    apply le_antisymm
    · exact le_of_not_gt fun l => ((h _).mp ((L.slot q e r _).mp l)).false
    exact le_of_not_gt fun l => ((L.slot q e r _).mpr ((h _).mpr l)).false
  rintro rfl i
  exact (L.slot q e r i).symm

theorem mono (r : Old V) {g t : Cut c} (le : g ≤ t) :
    letI := numOrder H; L.cut q g r ≤ L.cut q t r := by
  letI := numOrder H
  apply le_of_not_gt
  intro h
  obtain ⟨i,a⟩ := (L.slot q _ _ _).mp h
  exact ((L.slot q t _ _).mpr ⟨i,a.trans le⟩).false

theorem finish (r : Old V) : L.cut q (last c) r = B.len r := by
  letI := numOrder H
  exact le_antisymm (le_of_not_gt fun h => ((L.slot q _ _ _).mp h).1.false)
    (le_of_not_gt fun h => ((L.slot q (last c) r _).mpr ⟨h,top c _⟩).false)

def cursors (T : Cut c → Fibre H K S)
    (rest : ∀ g t, g ≤ t → ∀ r, (T t).member r → L.cut q g r = L.cut q t r →
      (T g).name r = (T t).name r ∧ (T g).key r = (T t).key r) : Cursors H T where
  cut := L.cut q
  mono := fun r _ _ l _ => L.mono q r l
  hit := by
    letI := numOrder H
    intro t ne many r _ j l
    obtain ⟨h,m⟩ := (L.slot q _ _ _).mp l
    have lt := m.lt_of_ne (by
      intro eq
      rcases (eq ▸ gate c r j : t = first c ∨ ∃ u, Adjacent u t) with rfl|⟨u,a⟩
      · obtain ⟨⟨u,l⟩⟩ := ne; exact l.not_ge (bottom c u)
      obtain ⟨v,l,hv⟩ := many u a.1
      exact l.not_ge (a.2 _ hv))
    exact ⟨_,lt,(L.slot q _ _ _).mpr ⟨h,le_rfl⟩⟩
  read := rest

theorem changed {u e : Cut c} (adj : Adjacent u e) (r : Old V) (ne : L.cut q u r ≠ L.cut q e r) :
    letI := numOrder H
    L.cut q u r < B.len r ∧ due c r (L.cut q u r) = e ∧ (∃ t, Adjacent t e) ∧
    ∀ i, i < L.cut q e r ↔ i ≤ L.cut q u r := by
  letI := numOrder H
  have fresh (i) (l : L.cut q u r ≤ i) (h : i < L.cut q e r) : due c r i = e := by
    obtain ⟨g,m⟩ := (L.slot q _ _ _).mp h
    exact m.eq_or_lt.resolve_right fun v => l.not_gt ((L.slot q _ _ _).mpr ⟨g,adj.2 _ v⟩)
  have l := (L.mono q r adj.1.le).lt_of_ne ne
  have below := ((L.slot q _ _ _).mp l).1
  have eq := fresh _ le_rfl l
  refine ⟨below,eq,⟨u,adj⟩,fun i => ⟨fun h => ?_,fun z => z.trans_lt l⟩⟩
  exact le_of_not_gt fun a => (inc q r _ _ a ((L.slot q _ _ _).mp h).1).ne
    (eq.trans (fresh i a.le h).symm)

theorem first_due (i : Num V) : bareDue c i ≤ first c ↔
    (letI := numOrder H; i < num H 1) := by
  letI := numOrder H
  have t : Longer H (bump H i) ↔ ¬ i < num H 1 := by
    unfold Longer
    rw [bump_cast,lt_next_iff,not_lt]
    exact (cast_strict H).le_iff_le
  unfold bareDue
  split <;> rename_i h
  · exact iff_of_false (not_le.mpr (low_bare ..)) (t.mp h)
  exact iff_of_true le_rfl (not_not.mp (mt t.mpr h))

theorem early {e : Cut c} (l : e ≤ middle c) (r : Old V) (i : Num V) :
    letI := numOrder H
    i < L.cut q e r ↔ i < B.clear r ∧ bareDue c i ≤ e := by
  letI := numOrder H
  rw [slot]
  change i < B.len r ∧ due c r i ≤ e ↔ _
  unfold due
  split <;> rename_i h
  · exact iff_of_false (fun m => (m.2.trans l).not_gt (low_paid ..))
      (fun m => h.1.not_gt m.1)
  exact ⟨fun m => ⟨lt_of_not_ge fun a => h ⟨a,m.1⟩,m.2⟩,fun m => ⟨m.1.trans_le (B.le r),m.2⟩⟩

theorem first_cut (r : Old V) : letI := numOrder H
    L.cut q (first c) r = min (B.clear r) (num H 1) := by
  letI := numOrder H
  have h (i) := (L.early q (bottom _ _) r i).trans
    ((and_congr Iff.rfl (first_due _)).trans lt_min_iff.symm)
  exact le_antisymm (le_of_not_gt fun l => ((h _).mp l).false)
    (le_of_not_gt fun l => ((h _).mpr l).false)

theorem middle_cut (r : Old V) : L.cut q (middle c) r = B.clear r := by
  letI := numOrder H
  have h (i) := (L.early q le_rfl r i).trans (and_iff_left (bare_before _ _).le)
  exact le_antisymm (le_of_not_gt fun l => ((h _).mp l).false)
    (le_of_not_gt fun l => ((h _).mpr l).false)

theorem positive (x y : B.Occ) (b : Bool) :
    letI := numOrder H
    x.val.2 < L.cut q (paid c y b) x.val.1 ↔
      c x < c y ∨ c x = c y ∧ b = true := by
  letI := numOrder H
  rw [slot]
  change x.val.2 < B.len x.val.1 ∧ due c x.val.1 x.val.2 ≤ _ ↔ _
  rw [and_iff_right x.property.2,due,dif_pos x.property,← not_lt,paid_lt c y x b true]
  cases b
  · simp only [Bool.false_lt_true,and_true,Bool.false_eq_true,and_false,or_false]
    exact (not_congr le_iff_lt_or_eq.symm).trans not_le
  simp only [lt_self_iff_false,and_false,or_false,and_true]
  exact not_lt.trans le_iff_lt_or_eq

end Layout
end
end R5ZHZYScan.Times
