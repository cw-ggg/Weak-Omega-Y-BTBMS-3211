import R5WChartRows

/-! The i-th slot is paid by prefix length i+1 in the bare pass and
by its own vector in the positive pass. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace R5WChart
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WRegister R5WDescent
noncomputable section
variable {U Y X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {n : ℕ}
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)] {L : ∀ i, R5WClock.LocalOrder H (G i)}
  {Γ : Set (Y → U)} (P : Source H n X) (D : Five H (n+2))
open Classical in
def bareDue (i : Num V) : Event P :=
  if h : Longer H (bump H i) then empty P _ h true else first P

theorem bare_gate (i : Num V) : Gate P (bareDue P i) := by
  unfold bareDue
  split
  · exact .inr (.inl ⟨_,_,rfl⟩)
  exact .inl rfl

theorem bare_before (i : Num V) : bareDue P i < middle P := by
  unfold bareDue
  split <;> apply by_row <;> simp [row,first,middle,empty,single,site]

theorem bare_strict : letI := numOrder H; StrictMono (bareDue P) := by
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
  · exact (empty_lt P _ _ _ _ _ _).mpr (.inl lt)
  exact by_row P (by simp [row,first,empty,single,site])

theorem bare_read {i : Y → Num V} {e : Y → Event P} (a : Term Γ (fun y => nat (i y)))
    (b : Term Γ (fun y => (events P D).code (e y))) : Def V Γ (fun y => bareDue P (i y) = e y) := by
  have v : Eval V Γ mark (fun y => HeadClock.cast H (bump H (i y))) := by
    simp only [bump_cast]
    exact HullTriangle.next_def (x := fun z => HeadClock.cast H (i z.1))
      (a.fst mark) (Term.snd _ _)
  have m : Def V Γ (fun y => Longer H (bump H (i y))) :=
    v.bind (bounded H) (S := fun z => HeadClock.cast H (num H 1) < z.2)
      (Def.mem (Term.const (num H 1).val) (Term.snd _ _))
  have t := stamp_def D 1 true (fun y => R5WClock.bare H n (bump H (i y))) (fun _ => v) b
  have z := Def.eq (V := V) (Term.const ((events P D).code (first P))) b
  apply ((m.and t).or (m.neg.and z)).congr
  intro y
  have eq (x : Address H n) : stamp D x = (events P D).code (e y) ↔ x = (e y).val :=
    (stamp_inj D).eq_iff
  rw [eq]
  unfold bareDue
  split <;> rename_i h
  · rw [or_iff_left (fun a => a.1 h),and_iff_right h]
    exact Subtype.val_injective.eq_iff (a := empty P _ h true) (b := e y)
  rw [or_iff_right (fun a => h a.1),and_iff_right h]
  exact (eq (first P).val).trans Subtype.val_injective.eq_iff

theorem paid_read {x : Y → X} {e : Y → Event P} (a : Term Γ (fun y => P.code (x y)))
    (b : Term Γ (fun y => (events P D).code (e y))) : Def V Γ (fun y => paid P (x y) true = e y) := by
  have t := stamp_def D 3 true (fun y => P.key (x y))
    (fun i => (P.read i).comp x (by rintro _ rfl; exact a)) b
  exact t.congr fun y => (stamp_inj D).eq_iff.trans (Subtype.val_injective.eq_iff (a := paid P (x y) true) (b := e y))

namespace Groups
variable {B : Rows H} (W : Groups B L) (p : ∀ i, R5WLogic.Prices (L i))

open Classical in
def due (r : Old V) (i : Num V) : Event (W.source p) :=
  if a : B.active r i then paid (W.source p) ⟨(r,i),a⟩ true else bareDue (W.source p) i

theorem gate (r : Old V) (i : Num V) : Gate (W.source p) (W.due p r i) := by
  unfold due
  split
  · exact .inr (.inr ⟨_,rfl⟩)
  exact bare_gate _ _

theorem inc : letI := numOrder H
    ∀ r i j, i < j → j < B.len r → W.due p r i < W.due p r j := by
  letI := numOrder H
  intro r i j l h
  unfold due
  split <;> rename_i a
  · rw [dif_pos (show B.active r j from ⟨a.1.trans l.le,h⟩)]
    exact (W.paid_iff p _ _ _ _).mpr (.inl (W.strict _ _ rfl l))
  split
  · exact (bare_before _ _).trans (by_row _ (by simp [row,middle,paid,single,site]))
  exact bare_strict _ l

theorem graph {r : Y → Old V} {i : Y → Num V} {e : Y → Event (W.source p)}
    (a : Term Γ (fun y => old (r y))) (b : Term Γ (fun y => nat (i y)))
    (c : Term Γ (fun y => (events (W.source p) D).code (e y))) :
    letI := numOrder H
    Def V Γ (fun y => i y < B.len (r y) ∧ W.due p (r y) (i y) = e y) := by
  letI := numOrder H
  let Q := W.source p
  have tags : Def V (up Γ Q.code) (fun z => NameCode.pair H (r z.1) (OldInduction.old H (i z.1)) = B.ticket z.2) :=
    Rows.pair_def (Γ := up Γ Q.code) (r := fun z => r z.1) (i := fun z => i z.1) (z := fun z => B.ticket z.2)
      (Term.snd _ _) (a.fst _) (b.fst _)
  have compares := paid_read Q D (Γ := up Γ Q.code) (x := Prod.snd) (e := fun z => e z.1)
    (Term.snd _ _) (c.fst _)
  have below := (Eval.number H (a := i) b).num_lt (B.lengths.comp r (by rintro _ rfl; exact a))
  have bare := bare_read Q D (i := i) (e := e) b c
  have pos := B.active_def (r := r) (i := i) a b
  apply (below.and (((tags.and compares).ex Q.cover).or (pos.neg.and bare))).congr
  intro y
  refine and_congr Iff.rfl ?_
  constructor
  · rintro (⟨⟨⟨s,j⟩,ok⟩,eq,d⟩|⟨no,k⟩)
    · obtain ⟨m,n⟩ := NameCode.pair_inj eq
      change r y = s at m
      obtain rfl : i y = j := OldInduction.old_inj H n
      subst s
      unfold due
      rw [dif_pos ok]
      exact d
    unfold due
    rw [dif_neg no]
    exact k
  unfold due
  split <;> rename_i h
  · exact fun d => .inl ⟨⟨(r y,i y),h⟩,rfl,d⟩
  exact fun d => .inr ⟨h,d⟩

def scan : Scan (W.source p) D where
  len := B.len
  due := W.due p
  gate r i _ := W.gate p r i
  strict := W.inc p
  graph := by
    have t : Term {old} (old (V := V)) := .inl rfl
    exact W.graph D p (Γ := up (up {old (V := V)} (nat (V := V))) (events (W.source p) D).code) (r := fun z => z.1.1) (i := fun z => z.1.2) (e := Prod.snd)
      ((t.fst _).fst _) ((Term.snd _ _).fst _) (Term.snd _ _)

end Groups
end
end R5WChart
