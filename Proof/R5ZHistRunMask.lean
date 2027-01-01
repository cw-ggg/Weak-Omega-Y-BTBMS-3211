import R5ZHistRunSender
/-! 只核直接向宿主付款的首段及转入宿主的一次余串比较。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {w p x z i : ℕ} {A P B U R T : Stack} {a b c : Column} {F G H V : Forest} {s : List Key}

theorem inner_rows (ord : Rows z G) (v : Place z G (P ++ a::R) c H) (m : (p,F) ∈ a) :
    Rows (z+P.length+1) F := by
  intro B c K f
  have k := ord _ _ _ (revisit m f v)
  rw [show z+(P ++ [a] ++ B).length = z+P.length+1+B.length by simp;omega] at k
  exact k

/-- 每次入槽时取宿主作为新的基准。对孤立的双裸、低段的首裸允许等号。 -/
def Interior (z : ℕ) (G : Forest) := ∀ P a H, Place z G P a H → ∀ p F, (p,F) ∈ a →
    Switch (z+P.length) (z+P.length+1) F ∧ Direct (z+P.length) (z+P.length+1) F two

def Limits (z : ℕ) (G : Forest) := ∀ P a H, Place z G P a H → ∀ p F, (p,F) ∈ a →
    Limit (z+P.length) (z+P.length+1) F two

def Light (x z : ℕ) (c : Column) := ∀ i, PhysBT.parent (priceRow z c) i = some x →
    due (priceRow z c) i ≤ two

theorem light_move (u : Light x z c) (l : w ≤ x) (k : w ≤ z) :
    Light (x+1) (z+1) (move w 1 c) := by
  intro i m
  have h := moved_inner 1 k c
  unfold PhysBT.row at h
  rw [h,moved_parent] at m
  obtain ⟨q,t,e⟩ := Option.map_eq_some_iff.mp m
  have eq : q = x := (ker_shiftVal_strictMono w 1).injective
    (e.trans (by rw [shiftVal,if_pos l]))
  subst q
  rw [h,moved_due,← fees_two w 1,← not_lt,fees_lt];exact (u _ t).not_gt

theorem tied_light (ch : Limits z G) (v : Place z G B c H)
    (t : Tied w z B U c H) (e : B = P ++ a::R) (ne : U[P.length]? ≠ some (move w 1 a)) :
    Light (z+P.length) (z+B.length) c ∧ ∀ i (l : i < R.length), Light (z+P.length) (z+P.length+1+i) (R[i]'l) := by
  obtain ⟨p,F,m,k⟩ := t _ _ _ e ne
  rw [e] at v
  obtain ⟨_,u⟩ := before_place v
  have y := ch _ _ _ u _ _ m
  constructor
  · rw [e,show z+(P ++ a::R).length = z+P.length+1+R.length by simp;omega]
    exact y _ _ _ k
  intro i l
  have g := List.getElem?_eq_getElem l
  obtain ⟨K,h⟩ := before_place (split_get g ▸ k : Place _ _ (R.take i ++ R[i]::R.drop (i+1)) _ _)
  have f := y _ _ _ h
  rw [List.length_take,min_eq_left l.le] at f
  exact f

theorem shield_light (ch : Limits z G) (v : Place z G B c H)
    (t : Tied w z B U c H) (l : w ≤ z) (sz : A.length = z+1) :
    Shield (A ++ B.map (move w 1)) (A ++ U) (move w 1 c) i := by
  intro x r ne high
  have le : A.length ≤ x := by
    by_contra! bad
    exact ne (by rw [List.getElem?_append_left bad,List.getElem?_append_left bad])
  rw [List.length_append,List.length_map] at r
  let a := B[x-A.length]'(by omega)
  have g : B[x-A.length]? = some a := List.getElem?_eq_getElem (by omega)
  let P := B.take (x-A.length)
  let R := B.drop (x-A.length+1)
  have n : P.length = x-A.length := List.length_take.trans (min_eq_left (by omega))
  have e : B = P ++ a::R := split_get g
  rw [List.getElem?_append_right le,List.getElem?_append_right le,List.getElem?_map,g,Option.map_some] at ne
  obtain ⟨hc,all⟩ := tied_light ch v t e (by rw [n];exact Ne.symm ne)
  have eq : x = z+P.length+1 := by omega
  constructor
  · have y := light_move hc (by omega : w ≤ z+P.length) (by omega)
    rw [← eq,show z+B.length+1=(A ++ B.map (move w 1)).length by simp;omega] at y
    exact fun g => high.not_ge (y _ g)
  intro p b k sent
  rw [List.length_append,List.length_map] at k
  obtain ⟨j,pay,d⟩ := send_witness (cutQuery_noninc _ _) sent
  have h : p-x-1 < R.length := by have := congrArg List.length e;simp at this;omega
  have y := light_move (all _ h) (by omega : w ≤ z+P.length) (by omega)
  rw [← eq,show x+(p-x-1)+1=p by omega] at y
  have same : PhysBT.read (A ++ B.map (move w 1)) p = priceRow p (move w 1 R[p-x-1]) := by
    have f : B[p-A.length]? = some R[p-x-1] := by
      rw [← show x-A.length+1+(p-x-1)=p-A.length by omega,← List.getElem?_drop]
      exact List.getElem?_eq_getElem h
    rw [PhysBT.read,List.getElem?_append_right (by omega),List.getElem?_map,f];rfl
  rw [same] at pay d
  exact high.not_ge (d.trans (y j pay))

theorem masks_of_limits (s : List Key) (V : Forest) (ch : Limits (A ++ [b]).length G) : Masks A b s V G := by
  intro B U c F J i v _ _ t _
  exact shield_light ch v t (by simp) (A := receive A b s) (by simp [receive])

theorem nested_place (u : Place z G P a H) (m : (p,F) ∈ a) (v : Place (z+P.length+1) F B c V) :
    Place z G (P ++ [a] ++ B) c V := by
  obtain ⟨t,i,q⟩ := u
  induction q with
  | @here z G i a g =>
    have r := split_get g
    cases G with
    | node T =>
      have h := inside (T.drop (i+1)) m v
      have e : forest ((Tree.node T).cols.take i ++ a::T.drop (i+1)) = Tree.node T := congrArg forest r.symm
      rw [e] at h;exact h
  | @down z i j n G b r t T a H g f q ih =>
    have len : (G.cols.take (i+1)).length = i+1 := List.length_take.trans (min_eq_left (List.getElem?_eq_some_iff.mp g).1)
    rw [List.length_append,len,← Nat.add_assoc] at v
    obtain ⟨t,k,e⟩ := ih m v
    rw [List.append_assoc,List.append_assoc];rw [List.append_assoc] at e
    exact ⟨_,_,.down g f e⟩

theorem interior_limits (ord : Rows z G) (ch : Interior z G) : Limits z G := by
  intro P a H pos p F m
  obtain ⟨sw,d⟩ := ch _ _ _ pos _ _ m
  apply limit _ sw d
  intro B c K f
  have k := ord _ _ _ (nested_place pos m f)
  rw [show z+(P ++ [a] ++ B).length=z+P.length+1+B.length by simp;omega] at k
  exact k

theorem masked (s : List Key) (V : Forest) (ord : Rows (A ++ [b]).length G)
    (ch : Interior (A ++ [b]).length G) : Masks A b s V G :=
  masks_of_limits s V (interior_limits ord ch)

end R5Z.HistRun
