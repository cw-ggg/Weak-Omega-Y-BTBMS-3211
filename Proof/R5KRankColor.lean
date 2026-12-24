import R5KRankReturn
import R4ForestAlign

/-! Grade one and the full body bound at an actual double return. -/
set_option autoImplicit false
namespace R5KRank
open BTBMS BTBMS.Scan BTBMS.Closure R4Forest

def body (a k : Nat) : Forest := .node (pairRow a a ::
  (List.range k).map (fun i => pairRow (a+(1+i)) a))

def ceiling (a k : Nat) : Forest := .node (pairRow a a :: (body (a+1) k).cols)

private theorem translate (a : Nat) (F : Forest) : relKey a (shift 0 a F) = relKey 0 F := by
  rw [shift, relKey_eq_map, treeMap_map, relKey_eq_map]
  have e : relLabel a ∘ shiftVal 0 a = relLabel 0 := by
    funext p
    simp [relLabel,shiftVal]
  rw [e]

theorem body_key (a k : Nat) : relKey a (body a k) = relKey 0 (body 0 k) := by
  rw [← translate a]
  congr 1
  simp only [body, shift, Tree.map, treeMapCols_eq_map, List.map_cons,List.map_map]
  refine congrArg Tree.node (congrArg₂ List.cons ?_ (List.map_congr_left ?_))
  · simp [pairRow,Tree.mapCol,shiftVal,Tree.empty,Tree.map,Tree.mapCols]
  · intro i _
    simp [pairRow,Tree.mapCol,shiftVal,Tree.empty,Tree.map,Tree.mapCols, Nat.add_comm a]

theorem ceiling_key (a k : Nat) : relKey a (ceiling a k) = cap k := by
  rw [cap, ← translate a]
  congr 1
  simp only [ceiling, body, Tree.cols, ladder, shift, Tree.map, treeMapCols_eq_map,
    List.map_cons,List.map_map]
  refine congrArg Tree.node (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_
    (List.map_congr_left ?_)))
  · simp [pairRow,Tree.mapCol,shiftVal,Tree.empty,Tree.map,Tree.mapCols]
  · simp [pairRow,Tree.mapCol,shiftVal,Tree.empty,Tree.map,Tree.mapCols,Nat.add_comm a]
  · intro i _
    simp [pairRow,Tree.mapCol,shiftVal,Tree.empty,Tree.map,Tree.mapCols]
    omega

theorem BareAt.returning {a : Nat} {H J : Forest} {c : ColAddr} {L : Column}
    (b : BareAt a H) (hc : H.colAt c = some L) (back : (a,J) ∈ L) : J = Tree.empty :=
  b c L hc (a,J) back rfl

/-- The complete body, with all heights left in place, rebased at the first child. -/
theorem double_body {a k : Nat} {xs : Column} {cs : List Column}
    (h : relKey a (.node ((pairRow a a ++ xs) :: cs)) ≤ cap k) :
    xs = [] ∧ relKey (a+1) (.node cs) ≤ relKey 0 (body 0 k) := by
  rw [← ceiling_key a, ← not_lt, relKey_lt_iff] at h
  cases xs with
  | cons x xs =>
    exfalso
    apply h
    rw [Forest.lt_iff_cmp, ceiling, Tree.cmp, Tree.cmpCols,
      show pairRow a a = pairRow a a ++ [] from (List.append_nil _).symm]
    simp only [List.append_nil]
    have c := spx_cmpCol_append (pairRow a a) [] (x::xs)
    rw [List.append_nil] at c
    rw [c]; rfl
  | nil =>
    refine ⟨rfl,?_⟩
    rw [← body_key (a+1), ← not_lt, relKey_lt_iff]
    simp only [List.append_nil, ceiling, Forest.lt_iff_cmp, Tree.cmp, Tree.cmpCols,
      Tree.cmpCol_self, Ordering.eq_then] at h
    exact h

/-- For every positive colour, a bare first slot. If a second slot returns to
its owner too, the row ends there and the whole remaining forest obeys the ladder. -/
structure LevelOne (k a : Nat) (H : Forest) : Prop where
  bound : relKey a H ≤ cap k
  returns : BareAt a H
  first : ∃ xs cs, H = .node (((a,Tree.empty) :: xs) :: cs) ∧
    (xs = [] ∨ (∃ q J rest, xs = (q,J) :: rest ∧ q < a) ∨
      (xs = [(a,Tree.empty)] ∧ relKey (a+1) (.node cs) ≤ relKey 0 (body 0 k)))

theorem level_one {E : Forest} {k p : Nat} {e : EntryAddr} {H : Forest}
    (src : InL E) (h : Bounded (cap k) E) (b : Bare E)
    (he : E.entryAt e = some (p,H)) (ne : H ≠ Tree.empty) : LevelOne k (e.col.num 0) H := by
  have back := b.entry he
  have key := h.entry he
  refine ⟨key,back,?_⟩
  have first := branchOK_of_height src.1 src.2.1 src.2.2.1 (e.col.num 0) H e 0
    (heightAt_of_entryAt he) rfl ne
  cases first with
  | @mk _ h₀ rest cs anti _ =>
    have bare : h₀ = Tree.empty := back.returning (c := ⟨[],0⟩)
      (colAt_nil_E2 _ 0) (by simp)
    subst h₀
    refine ⟨rest,cs,rfl,?_⟩
    cases rest with
    | nil => exact .inl rfl
    | cons x xs =>
      obtain ⟨q,J⟩ := x
      rcases anti 0 _ _ rfl rfl with lt | ⟨eq,le⟩
      · exact .inr (.inl ⟨q,J,xs,rfl,lt⟩)
      change q = e.col.num 0 at eq
      subst q
      have emp : J = Tree.empty := spx_le_empty le
      subst J
      obtain ⟨rfl,small⟩ := double_body (xs := xs) (cs := cs) key
      exact .inr (.inr ⟨rfl,small⟩)

/-- The bound is unchanged under a common increasing renaming of all early labels. -/
theorem frozen {C : Type} [LinearOrder C] {p r : C → Nat} (hp : StrictMono p) (hr : StrictMono r)
    {t : Tree (C ⊕ Nat)} {k : Nat} (old : readKey p t ≤ (cap k : WithTop Key)) :
    readKey r t ≤ (cap k : WithTop Key) := by
  let u := (ladder k).map (Sum.inr : Nat → C ⊕ Nat)
  have fixed (s : C → Nat) : readKey s u = (cap k : WithTop Key) := by
    unfold readKey u cap
    rw [treeMap_map, relKey_eq_map]
    have eq : tag s ∘ Sum.inr = relLabel 0 := by funext i; simp [tag, relLabel]
    rw [eq]
  rw [← fixed p, ← not_lt, readKey_lt hp hr, fixed r] at old
  exact le_of_not_gt old

end R5KRank
