import R4SearchGreedy

/-! Rewriting a physical head preserves the original first jumps. -/
set_option autoImplicit false
namespace WeakE.Cover.Search
open WordPrice LetterBridge
open LetterHeight (Row letters physical Good Legal)

variable {X : Segment} {i j u p x c y D : Nat} {s t P Q : Row} {w β v : List Letter} {a : Letter}

theorem readable_prefix (r : Readable x s) (pre : t <+: s) : Readable x t :=
  ⟨fun h m => r.good h (pre.subset m), fun h m => r.parent h (pre.subset m),
    fun z hz => r.read z (hz.trans pre)⟩

theorem first_parent (r : Readable x (P ++ [(y,a)])) (e : physical x P = .nil) : y+1 = x := by
  have read := r.read _ (List.prefix_refl _)
  rw [physical_snoc] at read
  generalize height x a = h, letters (P ++ [(y,a)]) = word at read
  cases read with
  | add _ _ first _ => exact first e

theorem readable_add (r : Readable x s) (py : y < x) (ok : Legal x a)
    (fst : physical x s = .nil → y + 1 = x) : Readable x (s ++ [(y,a)]) := by
  have read : Reads x (physical x (s ++ [(y,a)])) (letters s ++ [a]) := by
    rw [physical_snoc]
    exact .add (r.read _ (List.prefix_refl _)) py fst ok
  obtain ⟨t,eq,_,rt⟩ := decompose read
  have good : Good x (s ++ [(y,a)]) := by
    intro h m
    rcases List.mem_append.mp m with m | m
    · exact r.good _ m
    · obtain rfl := List.mem_singleton.mp m; exact ok
  have en := congrArg TBMS.Native.Column.entries eq
  rw [LetterHeight.entries_physical, LetterHeight.entries_physical] at en
  have pre := prefix_of_entries good rt.good (en ▸ List.prefix_refl _)
  exact readable_prefix rt pre

theorem physical_ne (ne : s ≠ []) : physical x s ≠ .nil := by
  intro e
  have h := congrArg TBMS.Native.Column.entries e
  simp [LetterHeight.entries_physical, TBMS.Native.Column.entries,ne] at h

theorem readable_append (r : Readable x s) (ne : s ≠ []) (ok : Good x t)
    (par : ∀ h ∈ t, h.1 < x) : Readable x (s ++ t) := by
  induction t using List.reverseRecOn with
  | nil => simpa using r
  | append_singleton t h ih =>
    rw [← List.append_assoc]
    exact readable_add (ih (fun z m => ok z (List.mem_append_left _ m))
      (fun z m => par z (List.mem_append_left _ m))) (par h (by simp)) (ok h (by simp))
      (fun e => (physical_ne (by simp [ne]) e).elim)

def writeRow (P : Row) (y : Nat) (v : List Letter) : Row := P ++ v.map (Prod.mk y)

theorem letters_write : letters (writeRow P y v) = letters P ++ v := by
  simp [writeRow,letters,List.map_map,Function.comp_def]

theorem readable_write (r : Readable x (P ++ [(y,a)])) (ne : v ≠ [])
    (ok : ∀ z ∈ v, Valid x z) : Readable x (writeRow P y v) := by
  obtain ⟨b,w,rfl⟩ := List.exists_cons_of_ne_nil ne
  have first := readable_add (readable_prefix r (List.prefix_append P _))
    (show y < x from r.parent (y,a) (by simp)) (show Legal x b from ok b (by simp)) (first_parent r)
  rw [writeRow,List.map_cons,List.append_cons]
  refine readable_append first (by simp) ?_ ?_
  · intro h m
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
    exact ok z (List.mem_cons_of_mem _ hz)
  · intro h m
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    exact r.parent (y,a) (by simp)

def EndsAt (Q : Row) (y : Nat) : Prop := ∃ P a, Q = P ++ [(y,a)]

theorem write_ends (P : Row) (y : Nat) (ne : v ≠ []) : EndsAt (writeRow P y v) y := by
  rcases List.eq_nil_or_concat v with e | ⟨t,a,rfl⟩
  · exact (ne e).elim
  · exact ⟨writeRow P y t,a,by simp [writeRow]⟩

theorem EndsAt.qualifies (h : EndsAt Q y) (le : w ≤ ν (letters Q)) : Qualifies Q y w := by
  obtain ⟨P,a,rfl⟩ := h
  exact ⟨P,a,List.prefix_refl _,by simpa [letters] using le⟩

/-- This witness deliberately keeps the tail in `X`, as required in `Cut.low`. -/
def Low (D : Nat) (X : Segment) (x c : Nat) (β : List Letter) (s : Row) : Prop :=
  ∀ p (q : Key D), Request X x c β p q →
    ∃ j, j < x ∧ Qualifies s j (code q) ∧ (j = p ∨ Reach X q j p)

theorem Low.extend (low : Low D X x c β s) (pre : s <+: t) : Low D X x c β t := by
  intro p q req
  obtain ⟨j,l,h,d⟩ := low p q req
  exact ⟨j,l,qualifies_prefix h pre,d⟩

theorem take_pre (s : Row) (le : i ≤ j) : s.take i <+: s.take j := by
  simpa only [List.take_take,min_eq_left le] using List.take_prefix i (s.take j)

theorem low_first (adj : LocalA X) (rs : Readable x s)
    (e : X.val.columns[x]? = some (physical x s)) (h : First s β i) :
    Low D X x c β (s.take (i+1)) := by
  intro p q req
  obtain ⟨j,hj,tail⟩ := greedy adj rs e (by simp [code]) req.2.2.2.route
  have ji : j ≤ i := by
    apply le_of_not_gt
    intro l
    exact hj.before.not_ge ((req.2.2.1.le.trans h.atHead).trans (take_price_mono s l hj.lt.le))
  exact ⟨_,rs.parent _ (List.getElem_mem hj.lt),qualifies_prefix
    (qualifies_take hj.lt hj.atHead) (take_pre s (Nat.succ_le_succ ji)),tail_reach tail⟩

theorem Low.rewrite (low : Low D X x c β (P ++ [(y,a)])) (pre : P <+: Q)
    (last : EndsAt Q y) (high : ∀ p (q : Key D), Request X x c β p q → code q < ν (letters Q)) :
    Low D X x c β Q := by
  intro p q req
  obtain ⟨j,l,h,d⟩ := low p q req
  refine ⟨j,l,?_,d⟩
  obtain ⟨i,hi,par,le⟩ := row_index h
  rcases lt_or_ge i P.length with lt | ge
  · have hw := qualifies_take hi le
    rw [List.take_append_of_le_length lt,List.getElem_append_left lt] at hw
    rw [List.getElem_append_left lt] at par
    rw [← par]
    exact qualifies_prefix hw ((List.take_prefix _ _).trans pre)
  · have eq : i = P.length := by simp at hi; omega
    subst i
    simp only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] at par
    subst j
    exact last.qualifies (high _ _ req).le

#print axioms readable_write
#print axioms low_first
#print axioms Low.rewrite
end WeakE.Cover.Search
