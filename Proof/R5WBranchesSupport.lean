import R5WBranchesRecord

/-! A direct child of a closed root has either no one-empty reply, or
exactly that root. This remains true for early references in all heights. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WBranches
open R5WCode R5WInternal R5WBlocks R5WHistory R5WPool OneY.PairPTO.ACA Geo
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {x s y b i j z t a k p q : N}

theorem via_le {rel : N → N → Prop} (h : Via R t rel i p) : p ≤ i :=
  h _ ((R.M.K p).le R.M.idFn) le_rfl (fun _ _ _ l _ e => e.trans l.le)

theorem halt (h : ∀ q, ¬OnceEdge R s a q) (path : Via R t (OnceEdge R s) a p) : p = a := by
  by_contra no
  exact path (fun z => z ≠ a) (R.M.idFn.eq (R.M.K a)).neg no
    (fun _ _ _ _ e _ r => h _ (r ▸ e)) rfl

theorem first_eq (h : Parent R x i p) (g : Parent R x i q) : p = q :=
  R.succ_injective (h.2.symm.trans g.2)

theorem empty_iff (a : Arrays R x) (h : y ≤ x) : len R y = R.zero ↔ y = R.zero := by
  constructor
  · intro e
    rcases (a y h).2.2 with t|⟨u,_,_,_,_,g,_⟩
    · exact t
    exact ((show R.zero < R.S (len R u) from (lt_next R).mpr (zero_le R _)).ne (e.symm.trans g)).elim
  rintro rfl
  exact le_antisymm (a _ h).1 (zero_le R _)

def Reply (c p : N) := (R.right (get R c R.zero) = R.zero ∧ Parent R c R.one p) ∨
  (R.right (get R c R.zero) ≠ R.zero ∧ Parent R c R.zero p)

theorem rep_iff : OnceEdge R s t p ↔ Reply R (get R s t) p := Iff.rfl

theorem bare (arr : Arrays R x) (l : y ≤ x) (h : i < len R y)
    (pos : R.zero < len R (get R y i)) :
    len R (R.right (get R (get R y i) R.zero)) = R.zero ↔
      R.right (get R (get R y i) R.zero) = R.zero := by
  have f := ((arr y l).2.1 _ h).le.trans l
  exact empty_iff R arr ((right_le R _).trans (((arr _ f).2.1 _ pos).le.trans f))

theorem none_of_closed (arr : Arrays R x) (l : y ≤ x) (c : Closed R y i) (q : N) :
    ¬Reply R (get R y i) q := by
  obtain ⟨h,u⟩ := c
  have pos : R.zero < R.one := (lt_next R).mpr le_rfl
  rcases u with e|⟨e,v⟩
  · exact fun r => r.elim (fun t => (pos.trans t.2.1).ne e.symm) (fun t => t.2.1.ne e.symm)
  exact fun r => r.elim (fun t => t.2.1.ne e.symm)
    (fun t => t.1 ((bare R arr l h t.2.1).mp v))

theorem direct_reply (arr : Arrays R x) (a : Inspect R x) (s : Readable R x)
    (r : Root R x z) (d : Direct R z j) :
    (Closed R (word R z) j ∧ ∀ q, ¬Reply R (get R (word R z) j) q) ∨
    (¬Closed R (word R z) j ∧ Reply R (get R (word R z) j) (number R (loc R z))) := by
  by_cases c : Closed R (word R z) j
  · exact .inl ⟨c,none_of_closed R arr r.bound c⟩
  refine .inr ⟨c,?_⟩
  by_cases b : R.right (get R (get R (word R z) j) R.zero) = R.zero
  case neg => exact .inr ⟨b,d.2.2⟩
  refine .inl ⟨b,?_⟩
  have pos : R.zero < R.one := (lt_next R).mpr le_rfl
  have next : R.one < len R (get R (word R z) j) := by
    refine ((R5WBlocks.next R).mpr d.2.2.1).lt_of_ne ?_
    intro e
    exact c ⟨d.2.1,.inr ⟨e.symm,(bare R arr r.bound d.2.1 d.2.2.1).mpr b⟩⟩
  obtain ⟨u,ls,len',_,g⟩ := r.listed
  let t := add R (base R z) j
  let m := number R (loc R z)
  have lt : t < len R u := by rw [len']; exact shift_strict R _ d.2.1
  have atT : get R u t = get R (word R z) j := g _ d.2.1
  have tm : m < t := shift_strict R _ d.1
  have f : FirstEdge R u t m := by rw [FirstEdge,atT];exact d.2.2
  obtain ⟨p,w⟩ := a.laws s ls lt (base_le R _ _) (k := R.one) (by rw [atT];exact next)
  have pm : p ≤ m := by
    obtain ⟨q,_,path,e|⟨i,_,idx,h⟩⟩ := w.cut
    · exact (pos.ne' e.1).elim
    obtain rfl : R.zero = i := R.succ_injective idx
    exact (via_le R path).trans_eq (first_eq R h f)
  have e : p = m := by
    refine pm.eq_of_not_lt ?_
    intro early
    obtain ⟨q,_,edge,_⟩ := w.support m tm ⟨m,tm,f,fun _ _ h _ => h⟩ early
    rw [rep_iff,show get R u m = _ from g _ r.closed.1] at edge
    exact none_of_closed R arr r.bound r.closed q edge
  rw [← atT,← show p = number R (loc R z) from e]; exact w.parent
end
end R5WBranches
