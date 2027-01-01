import R5ZFeeCross
/-! 第二枚判别记录给出首个真支撑。 -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
noncomputable section
variable {A : Table} {q r x i j m : ℕ} {H h g : Addr}

def signal (x q : ℕ) : Symbol := [entry x ground,entry q ground]

theorem cell_above (y : A h i x) : ∃ a ∈ records A x, i ≤ (ofLex a).1 ∧ h ≤ (ofLex a).2 := by
  obtain ⟨j,_,u,m⟩ := last_on (P:=col A x h) ⟨i,Table.lt y,y⟩
  have k : Pays (col A x) h j := ⟨u,fun ⦃_⦄ y => m _ (Table.lt y) y⟩
  obtain ⟨g,s,t⟩ := record_of_paid (A.fits x) k
  exact ⟨entry j g,(has _).mpr s,k.2 y,t⟩

theorem signal_small (k : q ≤ x) (u : ∀ ⦃i h⦄, q ≤ i → A h i (x+1) → h ≤ ground) :
    records A (x+1) < signal x q := by
  have s := sorted A (x+1)
  cases e : records A (x+1) with
  | nil => exact List.Lex.nil
  | cons p L =>
    have t := (has p).mp (by rw [e];exact List.mem_cons_self)
    rcases (Nat.lt_succ_iff.mp (Table.lt t.bit)).lt_or_eq with l|l
    · exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl l))
    have p' : p = entry x ground := by
      have y := le_antisymm (u (k.trans_eq l.symm) t.bit) (ground_le (Table.valid t.bit))
      unfold entry;rw [← l,← y];rfl
    subst p
    apply List.Lex.cons
    cases L with
    | nil => exact List.Lex.nil
    | cons b L =>
      have v := (has b).mp (by rw [e];simp)
      rw [e] at s
      have l := (List.pairwise_cons.mp s).1 _ List.mem_cons_self
      have y := (Prod.Lex.lt_iff.mp l).resolve_right (fun e => e.2.not_ge (ground_le (Table.valid v.bit)))
      have c := v.later y t.bit
      exact List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl (lt_of_not_ge fun h => c.not_ge (u h v.bit))))

theorem signal_open (a : A ground x (x+1)) (k : q < x)
    (u : records A (x+1) < signal x q) (l : q ≤ i) (v : A h i (x+1)) : h ≤ ground := by
  have cap : ∀ ⦃g⦄, A g x (x+1) → g ≤ ground := by
    intro g b
    obtain ⟨p,t,e⟩ := record_above b
    cases y : records A (x+1) with
    | nil => rw [y] at t;contradiction
    | cons r L =>
      have s := sorted A (x+1)
      rw [y] at s t u
      have z : p ≤ r := (List.mem_cons.mp t).elim Eq.le (fun t => ((List.pairwise_cons.mp s).1 _ t).le)
      have c : entry x g ≤ entry x ground := e.trans (z.trans
        ((List.cons_lt_cons_iff.mp u).elim le_of_lt (fun p => p.1.le)))
      exact ((Prod.Lex.le_iff.mp c).resolve_left (lt_irrefl _)).2
  have f : entry x ground ∈ records A (x+1) := (has _).mpr
    ⟨a,cap,fun ⦃_ _⦄ z y => (z.not_ge (Nat.lt_succ_iff.mp (Table.lt y))).elim⟩
  by_contra! z
  obtain ⟨p,t,e,b⟩ := cell_above v
  have u' := (has _).mp t
  have lt : (ofLex p).1 < x := (Nat.lt_succ_iff.mp (Table.lt u'.bit)).lt_or_eq.resolve_right
    (fun h => z.not_ge (b.trans (cap (by exact (h ▸ u'.bit : col A (x+1) (ofLex p).2 x)))))
  have r : entry q ground < p := Prod.Lex.lt_iff.mpr
    ((l.trans e).lt_or_eq.imp_right (fun e => ⟨e,z.trans_le b⟩))
  have g : p < entry x ground := Prod.Lex.lt_iff.mpr (.inl lt)
  apply u.asymm
  apply sorted_lt (a:=p) _ (sorted _ _) _ t
  · intro y v h
    exact (List.mem_cons.mp v).elim (fun e => e.symm ▸ f)
      (fun v => (r.asymm ((List.mem_singleton.mp v) ▸ h)).elim)
  · exact List.pairwise_cons.mpr ⟨fun y t => by obtain rfl := List.mem_singleton.mp t;exact Prod.Lex.lt_iff.mpr (.inl k),by simp⟩
  exact fun e => (List.mem_cons.mp e).elim g.ne (fun t => r.ne' (List.mem_singleton.mp t))

theorem signal_not_eq (k : q < x) : records A (x+1) ≠ signal x q := by
  intro e
  have p := (has (entry x ground)).mp (by rw [e];simp [signal])
  have h := (has (entry q ground)).mp (by rw [e];simp [signal])
  exact (lt_irrefl ground) (h.later k p.bit)
end
end R5Z.Fee
