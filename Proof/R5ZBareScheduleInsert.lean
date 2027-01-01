import R5ZBareScheduleOnline
/-! 在线插入给出原按码检查的 Insert。单个严格初段的充分必要条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace R5ZBareSchedule
open OneY.PairPTO R5ZBareClock Ordinal
noncomputable section
attribute [local instance] wo
variable {g i : domain} {k m : ℕ}

def seen (g : domain) (k : ℕ) := {i : domain | i = g ∨ i.val < k ∧ lt i g}

theorem zero (g) : seen g 0 = {g} := by ext i;simp [seen]

theorem grow : seen g k ⊆ seen g (k+1) := by
  intro i h
  exact Or.imp_right (fun a => ⟨Nat.lt_succ_of_lt a.1,a.2⟩) h

theorem insertions (h : typein lt g < clock m) : Nonempty (Insert g (m+2)) := by
  let state := fun k w E p => Chart (seen g k) w E p
  refine ⟨⟨state,⟨fun _ => 1+m,?_⟩,?_,?_,?_⟩⟩
  · unfold state;rw [zero];exact beginChart h
  · intro k w E p t i hi
    exact Chart.below (i:=i) t hi
  · intro k w E p t i j ik hj ij
    have ig : lt i g := hj.elim (fun e => e ▸ ij) (fun p => _root_.trans ij p.2)
    have hi : i ∈ seen g k := .inr ⟨ik,ig⟩
    have l := Chart.increasing t hi hj ij
    exact ⟨l,Chart.safe t |>.2 _ _ l.le (Chart.below (i:=j) t hj)⟩
  intro k w E p t _
  change Chart (seen g k) w E p at t
  by_cases eq : seen g (k+1) = seen g k
  · refine ⟨w,E,p,id,.refl,?_,fun _ _ => rfl⟩
    unfold state;rw [eq];exact t
  obtain ⟨x,hit,fresh⟩ := Set.not_subset.mp (fun a => eq (Set.Subset.antisymm a grow))
  have a : x.val = k ∧ lt x g := by
    rcases hit with e|⟨b,l⟩
    · exact (fresh (.inl e)).elim
    exact ⟨by have : ¬ x.val < k := fun h => fresh (.inr ⟨h,l⟩);omega,l⟩
  have e : seen g (k+1) = insert x (seen g k) := by
    refine Set.Subset.antisymm ?_ (Set.insert_subset hit grow)
    rintro y (p|⟨b,l⟩)
    · exact .inr (.inl p)
    have := a.1
    by_cases r : y.val < k
    · exact .inr (.inr ⟨r,l⟩)
    exact .inl (Subtype.ext (by omega))
  obtain ⟨v,F,q,f,s,vq,old⟩ := t.add fresh (.inl rfl) a.2
  exact ⟨v,F,q,f,s,by unfold state;rw [e];exact vq,old⟩

theorem exact_insert : (∃ m, Nonempty (Insert g m)) ↔ typein lt g < Y := by
  constructor
  · rintro ⟨m,⟨h⟩⟩;exact h.cost.trans_lt (clock_lt _)
  rw [Y,← exact_clock,Ordinal.lt_iSup_iff]
  rintro ⟨m,h⟩
  exact ⟨m+2,insertions h⟩
end
end R5ZBareSchedule
