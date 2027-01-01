import R5ZHistoryEntry
/-! 从 §6.1 的宿主条件取得高额隔离。无需假设实际询问避开某组栈位。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w z i : ℕ} {A B P R T U : Stack} {a b c : Column} {s Q : List Key} {L : Log}
    {D H F V G J : Forest}

theorem before_place (v : Place z F (P ++ a::R) c H) : ∃ K, Place z F P a K := by
  obtain ⟨t,j,y⟩ := v
  generalize e : P ++ a::R = X at y
  induction y generalizing P R with
  | @here z F i c g =>
    have d := split_get g
    rw [← e,List.append_assoc,List.cons_append] at d
    cases F with
    | node T =>
      change T = _ at d
      rw [d];exact ⟨_,here _ _ _ _⟩
  | @down z i j n F u r t T c H g f d ih =>
    let W := F.cols.take i
    let Y := F.cols.drop (i+1)
    have e' : W ++ u::T = P ++ a::R := by
      rw [e,List.take_add_one,g,Option.toList_some,List.append_assoc];rfl
    have h : F = forest (W ++ u::Y) := by
      cases F;exact congrArg forest (split_get g)
    have l : W.length = i := List.length_take.trans (min_eq_left (List.getElem?_eq_some_iff.mp g).1.le)
    rw [h]
    rcases locate e' with ⟨L,q,_⟩|⟨rfl,rfl,rfl⟩|⟨L,rfl,rfl⟩
    · rw [q,List.append_assoc,List.cons_append];exact ⟨_,here _ _ _ _⟩
    · exact ⟨_,here _ _ _ _⟩
    obtain ⟨v,D⟩ := r
    obtain ⟨K,k⟩ := ih (P := L) (R := R) rfl
    rw [← Nat.add_assoc,← l] at k
    exact ⟨_,inside Y (List.mem_of_getElem? f) k⟩

theorem shape_move (h : HostShape x a) (l : w ≤ x) : HostShape (x+1) (move w 1 a) := by
  intro j t
  rw [move,mapCol_eq_map,List.getElem?_map] at t
  obtain ⟨u,k,r⟩ := Option.map_eq_some_iff.mp t
  obtain ⟨b,g,rfl⟩ := Option.map_eq_some_iff.mp k
  have eq : b.1 = x := (ker_shiftVal_strictMono w 1).injective
    (r.trans (show shiftVal w 1 x = x+1 by rw [shiftVal,if_pos l]).symm)
  have a' := h j (by rw [g];exact congrArg some eq)
  rw [move,mapCol_eq_map,← List.map_take]
  rcases a' with e|e <;> rw [e] <;> simp [shiftVal,l,Tree.empty,Tree.map,Tree.mapCols]

def Graded (z : ℕ) (G : Forest) := ∀ P a K, Place z G P a K → Shaped (z+P.length) a

theorem tied_shape (h : Graded z G) (m : Place z G B c H) (t : Tied w z B U c H)
    (v : B = P ++ a::R) (k : U[P.length]? ≠ some (move w 1 a)) :
    (∀ b ∈ R, HostShape (z+P.length) b) ∧ HostShape (z+P.length) c := by
  obtain ⟨p,F,f,y,j,d⟩ := t _ _ _ v k
  obtain ⟨_,g⟩ := List.mem_iff_getElem?.mp f
  obtain ⟨_,b⟩ := before_place (v ▸ m : Place z G (P ++ a::R) c H)
  exact h _ _ _ b _ _ _ _ _ _ _ _ g d

theorem hidden_shape (h : Graded z G) (m : Place z G B c H) (t : Tied w z B U c H)
    (l : w ≤ z) (sz : A.length = z+1) (x : ℕ) (v : x < (A ++ B.map (move w 1)).length)
    (k : (A ++ B.map (move w 1))[x]? ≠ (A ++ U)[x]?) :
    HostShape x (move w 1 c) ∧ ∀ p, x < p → p < (A ++ B.map (move w 1)).length →
      HostShape x ((A ++ B.map (move w 1))[p]?.getD []) := by
  have le : A.length ≤ x := by
    by_contra! bad
    exact k (by rw [List.getElem?_append_left bad,List.getElem?_append_left bad])
  rw [List.length_append,List.length_map] at v
  let a := B[x-A.length]'(by omega)
  have g : B[x-A.length]? = some a := List.getElem?_eq_getElem (by omega)
  let P := B.take (x-A.length)
  let R := B.drop (x-A.length+1)
  have n : P.length = x-A.length := List.length_take.trans (min_eq_left (by omega))
  have f : B = P ++ a::R := split_get g
  rw [List.getElem?_append_right le,List.getElem?_append_right le,List.getElem?_map,g,Option.map_some] at k
  obtain ⟨all,hc⟩ := tied_shape h m t f (by rw [n];exact Ne.symm k)
  have eq : x = z+P.length+1 := by omega
  constructor
  · rw [eq];exact shape_move hc (by omega)
  intro p r q
  rw [List.length_append,List.length_map] at q
  rw [List.getElem?_append_right (le.trans r.le),List.getElem?_map,
    List.getElem?_eq_getElem (by omega : p-A.length < B.length),Option.map_some,Option.getD_some]
  have u : B[p-A.length] ∈ R := by
    apply List.mem_of_getElem? (i := p-x-1)
    rw [List.getElem?_drop,show x-A.length+1+(p-x-1) = p-A.length by omega]
    exact List.getElem?_eq_getElem _
  have y := shape_move (all _ u) (by omega : w ≤ z+P.length)
  rw [← eq] at y;exact y

theorem graded_masks (V : Forest) (s : List Key) (h : Graded (A ++ [b]).length G) : Masks A b s V G := by
  intro B U c F J i v _ _ t _
  exact shield_shape (hidden_shape h v t (by simp) (A := receive A b s) (by simp [receive])) _

end R5Z.History
