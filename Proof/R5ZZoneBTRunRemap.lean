import R5ZZoneBTRunKid

/-! 从真实接入点拉回低孩子重号及同胞限制。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5WReselectReview (Cut)
variable {p r b : ℕ} {d : Forest} {a : Column} {bs ts : List Column} {s : Stack} {x y : Cut}

theorem kid_fix (h : Admission x y d) (z : Context d s (pair p::(bs ++ ts)))
    (hi : ∀ a ∈ bs, stays (p+1) a = true) {g : ℕ → ℕ}
    (fix : ∀ i, Above (s.length+1) i → g i = i) : Tree.map g (.node bs) = .node bs := by
  by_cases ne : bs ++ ts = []
  · obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp ne;rfl
  obtain ⟨b,o,t,n,e⟩ := pair_site h z ne
  let f := raised b ∘ g ∘ (· - b)
  have id : ∀ i, Above (o.num 0) i → f i = i := by
    rintro i (rfl|l)
    · simp [f,fix _ (.inl rfl),raised,shiftVal]
    rw [n] at l
    simp only [f,Function.comp_apply,fix _ (.inr (by omega) : Above (s.length+1) (i-b)),raised,shiftVal]
    split <;> omega
  rw [moved,List.map_append] at e
  have high : ∀ a ∈ moved b bs, stays (raised b p + 1) a = true := by
    intro a m
    obtain ⟨c,u,rfl⟩ := List.mem_map.mp m
    have v := hi _ u
    cases c with
    | nil => contradiction
    | cons e t => exact decide_eq_true ((raised_mono b) (show p < e.1 from of_decide_eq_true v))
  have w := at_pair y.val.property t e high id
  have a : Tree.node (moved b bs) = shift 1 b (.node bs) := by rw [ker_shift_node]
  change Tree.map f (.node (moved b bs)) = .node (moved b bs) at w
  rw [a,shift,treeMap_map] at w
  have k : f ∘ shiftVal 1 b = raised b ∘ g := by
    funext i;simp only [f,Function.comp_apply];congr 2;unfold shiftVal;split <;> omega
  apply shift_inj b
  rw [shift,treeMap_map,shift];rw [k] at w;exact w

theorem kid_back (h : Admission x y d) (z : Context d s (pair p::(bs ++ ts)))
    (hi : ∀ a ∈ bs, stays (p+1) a = true) :
    (shift 1 (s.length+1-1) (.node (unkid (s.length+1) bs).cols.tail)).cols = bs := by
  let r := s.length+1
  let g := fun i : ℕ => if r ≤ i then i+1-r else i
  change (shift 1 (r-1) (Tree.map g (.node bs))).cols = bs
  rw [shift,treeMap_map,kid_fix h z hi];rfl
  rintro i (rfl|l) <;> simp only [Function.comp_apply,g,r,shiftVal] <;> split_ifs <;> omega

theorem kid_next (h : Admission x y d) (z : Context d s (pair p::(bs ++ a::ts)))
    (l : first a = some p) : a = bare p ∨ a = pair p := by
  obtain ⟨b,o,t,_,e⟩ := pair_site h z (by simp)
  rw [moved,List.map_append,List.map_cons] at e
  have m : first (movedCol b a) = some (raised b p) := by
    cases a with
    | nil => contradiction
    | cons e es => obtain rfl := Option.some.inj l;rfl
  have k : (·-b) ∘ raised b = id := by
    funext i;simp only [Function.comp_apply,id_eq,raised,shiftVal];split <;> omega
  have inv : Function.Injective (movedCol b) := by
    intro u v a
    have y := congrArg (Tree.mapCol (·-b)) a
    rwa [movedCol,treeMapCol_map,treeMapCol_map,k,treeMapCol_id,treeMapCol_id] at y
  rcases next_pair y.val.property t e m with g|g
  · exact .inl (inv g)
  exact .inr (inv g)
end R5ZZoneBTRun
