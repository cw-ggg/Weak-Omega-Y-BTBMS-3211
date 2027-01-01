import R5ZChainArmsFour

/-! 无高行时的封闭类。用直接父上的上限排除所有正次数地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainArms
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open OneY.Normalization (push)
variable {T : Table} {h g u : Addr} {a x n i j t k : ℕ}

structure Ceiling (d : ℕ) (T : Table) : Prop where
  cross : Cross T 4 1
  cap : ∀ ⦃h i j⦄, 4 ≤ i → RecordEdge T h i j → h ≤ bare i d

abbrev Ground := Ceiling 0
variable {d : ℕ}

theorem Ceiling.all (o : Ceiling d T) (m : 4 ≤ i) (b : T h i j) : h ≤ bare i d := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have f : {v | T v i j}.Finite := (T.finite j).subset (fun _ e => ⟨i,e⟩)
    obtain ⟨v,c,z⟩ := Set.Finite.exists_maximalFor id _ f ⟨h,b⟩
    have hi : ∀ ⦃w⦄, T w i j → w ≤ v := fun ⦃w⦄ e => le_of_not_gt (fun p => p.not_ge (z e p.le))
    by_cases l : ∀ ⦃w k⦄, T w k j → v ≤ w → k ≤ i
    · exact (hi b).trans (o.cap m ⟨⟨c,l⟩,hi⟩)
    push Not at l
    obtain ⟨w,k,d,r,y⟩ := l
    exact ih k (Table.lt d) ((Table.branch d y ((hi b).trans r)).mp b)

theorem Ground.zero (o : Ground T) (m : 4 ≤ j) (b : T h i j) :
    h = G ∨ ∃ r, 4 ≤ r ∧ r ≤ i ∧ h = bare r 0 := by
  induction j using Nat.strong_induction_on generalizing i h with
  | h j ih =>
    rcases lt_or_ge i 4 with y|y
    · exact .inl (o.cross y m b).1
    have z := Table.lt b
    have t := loc b
    rcases t.root.eq_or_lt with e|e
    · subst i
      cases h with
      | sky => exact (t.pos rfl).elim
      | tip P r d =>
        rcases t.prefix with rfl|f
        · have a : d ≤ 0 := (bare_mono r).le_iff_le.mp (o.all y b)
          exact .inr ⟨r,y,le_rfl,by rw [Nat.eq_zero_of_le_zero a];rfl⟩
        have a := (Addr.permits_iff (Table.pos f)).mp t.valid.2.2
        rcases ih r z y f with w|⟨_,_,_,w⟩ <;> rw [w] at a <;> exact (Nat.not_lt_zero _ a).elim
    rcases ih i z y (t.source e) with w|⟨r,k,l,w⟩
    · exact .inl w
    exact .inr ⟨r,k,l.trans e.le,w⟩

theorem Ceiling.trim (o : Ceiling d T) (x : ℕ) : Ceiling d (T.take x) := by
  refine ⟨o.cross.take _,?_⟩
  intro h i j l b
  exact o.all l (take_bit.mp b.bit).2

theorem Ceiling.copy (o : Ceiling d T) (q : T.Peak x h a) (l : 4 ≤ a) (n : ℕ) : Ceiling d (term q n) := by
  refine ⟨o.cross.next q l _,?_⟩
  intro g i j m b
  cases origins q b with
  | old _ _ v => exact (shiftMono a _).monotone (o.cap (unmoved l m) v)
  | lower _ p v _ => exact (shiftMono a _).monotone (o.cap (l.trans p.le) v)
  | root _ _ f => exact (shiftMono a _).monotone (f.le.trans (o.all l q.bit))
end R5ZChainArms
