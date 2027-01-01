import R5ZHistLocalRank
/-! 以更早同胞的完整闭合内价为首遇处的同胞上限。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem last_parent (k : Last w l p J q H c R) (m : paysFirst (l ++ [(p,K)]) x)
    (u : PhysBT.below (w+1) (move w 1 l ++ (q,H)::c) = true) :
    paysFirst (move w 1 l ++ (q,H)::c) (shiftVal w 1 x) := by
  cases l with
  | cons b l => exact (first_moved w 1).mpr m
  | nil =>
    have h : q = shiftVal w 1 p := by
      cases k with
      | found _ v =>
        have l : w+1 ≤ q := of_decide_eq_true u
        exact (v.resolve_left (fun a => by omega)).1
      | whole e _ _ _ => exact e
    have e : p = x := Option.some.inj m
    exact congrArg some (h.trans (congrArg _ e))

theorem place_price (d : ℕ) (e : Earlier z a) : priceRow (z+d) (move z d a) = priceRow z a :=
  (moved_inner d le_rfl _).trans (moved_old _ le_rfl e)

theorem terminal_sibling (base : Sound A) (lt : w < A.length) (sl : Slots A a) (ear : Earlier A.length a)
    (k : Last w l p J q H c R)
    (f : Finish (A ++ [a]) (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::T)))
    (h : tokens (priceRow (A.length+1+1+P.length) (move w 1 l ++ (q,H)::c)) ≤
      tokens (priceRow (A.length+1) (move w 1 a))) :
    tokens (priceRow (A.length+1+P.length) (l ++ [(p,K)])) ≤ tokens (priceRow A.length a) := by
  let B := a::P
  have len : A.length+1+P.length = A.length+B.length := by simp [B];omega
  have d := gap_insert base (by omega) B
  have slot : Slots (A ++ B) (move A.length B.length a) := by
    intro v m
    rw [move,mapCol_eq_map] at m
    obtain ⟨g,y,rfl⟩ := List.mem_map.mp m
    exact (d.append [a]).seal.mpr (sl _ y)
  have u : Finish (A ++ B) (lastBit [] l p J) (forest ((l ++ [(p,K)])::T)) := by
    have m := remove_pre (B := P) (P := []) (A := A ++ [a]) (by simpa only [List.append_nil] using f)
    simpa [B] using m
  rw [len,← place_price B.length ear,← price_le]
  apply last_first k u _ slot
  rw [price_le (A.length+B.length+1)]
  have k0 := moved_inner 1 lt.le a
  have k1 := moved_inner 1 (show w ≤ A.length+B.length by omega) (move A.length B.length a)
  unfold PhysBT.row at k0 k1
  rw [k1,place_price _ ear,← k0,show A.length+B.length+1=A.length+1+1+P.length by simp [B];omega]
  exact h

theorem project_later (base : Sound A) (lt : w < A.length) (sl : Slots A a) (ear : Earlier A.length a)
    (k : Last w l p J q H c R)
    (f : Finish (A ++ [a]) (lastBit P l p J) (forest (P ++ (l ++ [(p,K)])::T)))
    (tail : T = [] ∨ T = closeLevel ((A ++ [a]).length+P.length) (l ++ [(p,K)]))
    (fr : PhysBT.below (w+1) (move w 1 l ++ (q,H)::c) = true)
    (old : Later (A.length+1) (move w 1 a) (P.map (move w 1) ++ (move w 1 l ++ (q,H)::c)::R)) :
    Later A.length a (P ++ (l ++ [(p,K)])::T) := by
  intro x m U b V e v
  have y := old _ ((first_moved w 1).mpr m)
  rcases locate e with ⟨W,rfl,_⟩|⟨rfl,rfl,_⟩|⟨W,_,g⟩
  · have z := y (U.map (move w 1)) _ _
      (by rw [List.map_append,List.map_cons,List.append_assoc,List.cons_append]) ((first_moved w 1).mpr v)
    rw [List.length_map,show A.length+1+1+U.length=A.length+1+U.length+1 by omega] at z
    exact (price_shift_le (by omega) lt.le 1 _ _).mp z
  · apply terminal_sibling base lt sl ear k f
    have z := y (U.map (move w 1)) _ _ rfl (last_parent k v fr)
    rw [List.length_map] at z;exact z
  rcases tail with rfl|rfl
  · simp at g
  have y0 := first_lt ear m
  have d : (closeLevel ((A ++ [a]).length+P.length) (l ++ [(p,K)]))[W.length]? = some b := by
    rw [g,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  obtain ⟨_,p0⟩ := chain_step d
  have eq := Option.some.inj (v.symm.trans (next_first p0))
  simp only [List.length_append,List.length_singleton] at eq;omega

end R5Z.HistLocal
