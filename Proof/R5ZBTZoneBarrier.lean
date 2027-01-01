import R5ZBTZoneMount

/-! 片内非空查询遇单裸必停。其余直接父与严格宿主均在 2 或其后。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTZone
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT
open R5Series.Figure.Gate (fill)
variable {F : Forest} {m : Mark} {n p : ℕ} {c : Column} {cs : List Column} {q : List Key}

def Safe (v : Visible) := ∀ i : ℕ, ∀ q : List Key, q ≠ [] → ∀ p, respond i v q = some p → 2 ≤ p

def Closed (c : Column) := ∀ e ∈ c, 2 ≤ e.1

def Inside (c : Column) := ∃ a : Column, c = Tree.mapCol (shiftVal 0 2) a

theorem closed (u : Inside c) : Closed c := by
  obtain ⟨a,rfl⟩ := u
  rw [treeMapCol_eq_map]
  intro e m;obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
  simp [shiftVal]

theorem safe_of_closed (h : Closed c) {o : Option ℕ} (l : ∀ p, o = some p → 2 ≤ p) : Safe (c,o) := by
  intro i q _ p t
  unfold respond at t;dsimp only at t
  generalize pos (priceRow i c) q = k at t
  cases e : c[k]? with
  | none => rw [e] at t;exact l p t
  | some a =>
    rw [e] at t
    obtain rfl := Option.some.inj (show some a.1 = some p from t)
    exact h _ (List.mem_of_getElem? e)

theorem barrier : Safe (whole (bare 1)) := by
  intro i q ne p t
  obtain ⟨a,q,rfl⟩ := List.exists_cons_of_ne_nil ne
  have bot : (Tree.empty : Key) ≤ a := by
    cases a with
    | node xs => cases xs with
      | nil => exact le_rfl
      | cons => exact le_of_lt (by rfl)
  have z : pos (priceRow i (bare 1)) (a::q) = 1 := by
    change cursor [Tree.empty] (a::q) = 1
    rcases bot.eq_or_lt with rfl|h <;> simp [cursor, *]
  change respond i (whole (bare 1)) (a::q) = some p at t
  rw [respond,whole] at t;dsimp only at t;rw [z] at t;contradiction

theorem safe_whole (u : Inside c ∨ c = bare 1) : Safe (whole c) := by
  rcases u with u|rfl
  · exact safe_of_closed (closed u) (fun _ h => nomatch h)
  exact barrier

theorem safe_active {es t : Column} {G : Forest} (u : Inside c ∨ c = bare 1)
    (f : c = es ++ (p,G) :: t) (ne : G ≠ Tree.empty) :
    Safe (active es p) ∧ ∀ a ∈ G.cols, Inside a := by
  have e : (p,G) ∈ c := by rw [f];simp
  rcases u with ⟨a,rfl⟩|rfl
  · have b := closed (c:=Tree.mapCol (shiftVal 0 2) a) ⟨a,rfl⟩
    refine ⟨safe_of_closed (fun _ m => b _ (by rw [f];exact List.mem_append_left _ m))
      (fun i h => (Option.some.inj h) ▸ (show 2 ≤ p from b _ e)),?_⟩
    rw [treeMapCol_eq_map] at e
    obtain ⟨⟨r,H⟩,_,k⟩ := List.mem_map.mp e
    have y : Tree.map (shiftVal 0 2) H = G := (Prod.mk.inj k).2
    rw [← y];cases H;rw [Tree.map,Tree.cols,treeMapCols_eq_map]
    intro v m;obtain ⟨a,_,rfl⟩ := List.mem_map.mp m;exact ⟨_,rfl⟩
  exact (ne (Prod.mk.inj (List.mem_singleton.mp e)).2).elim

def Whole (m : Mark) (F : Forest) := ∃ bs cs, F.cols = bs ++ bare 1 :: cs ∧
  m = ⟨bs.map whole,bare 1,.node cs⟩

theorem visit_safe (h : m ∈ visits n F) (u : ∀ c ∈ F.cols, Inside c ∨ c = bare 1) :
    (∀ v ∈ m.before, Safe v) ∧ (Closed m.current ∨ Whole m F) := by
  induction n generalizing m F with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨bs,c,cs,e,w⟩ := visit_iff.mp h
    have left : ∀ v ∈ bs.map whole, Safe v := List.forall_mem_map.mpr fun _ t =>
      safe_whole (u _ (by rw [e];exact List.mem_append_left _ t))
    have k := u c (by rw [e];simp)
    rcases w with ⟨es,p,G,t,b,f,v,rfl⟩|⟨_,rfl⟩
    · obtain ⟨a,s⟩ := safe_active k f (visit_nonempty v)
      obtain ⟨r,d⟩ := ih v (fun _ y => .inl (s _ y))
      refine ⟨?_,.inl (d.resolve_right ?_)⟩
      · intro t m
        rcases List.mem_append.mp m with l|l
        · rcases List.mem_append.mp l with z|z
          · exact left _ z
          rwa [List.mem_singleton.mp z]
        exact r _ l
      rintro ⟨x,y,u,_⟩
      have m := closed (s (bare 1) (by rw [u];simp)) (1,.empty) (.head _)
      exact (show ¬2 ≤ 1 by decide) m
    refine ⟨left,?_⟩
    rcases k with x|rfl
    · exact .inl (closed x)
    exact .inr ⟨_,_,e,rfl⟩

theorem no_walk {v : Visible} {s : Stack} (t : ∀ a ∈ s, Safe a) (ne : q ≠ [])
    (w : Walk 1 (v :: s) q p) : p < 2 := by
  generalize e : v :: s = xs at w
  induction w with
  | done => decide
  | @next i p a u y _ ih =>
    cases i with
    | zero => decide
    | succ i =>
      rw [← e,List.getElem?_cons_succ] at u
      exact (ih.not_ge (t a (List.mem_of_getElem? u) _ _ ne _ y)).elim

theorem paid_root (h : m ∈ visits n F) (u : ∀ c ∈ F.cols, Inside c ∨ c = bare 1)
    (w : (m.extend [whole doubleRoot]).pays = true) : Whole m F := by
  obtain ⟨s,k⟩ := visit_safe h u
  apply k.resolve_left
  intro l
  obtain ⟨e,b,t⟩ := (pays_iff _).mp w
  have m' : e ∈ m.current := List.mem_of_mem_getLast? b
  apply (l _ m').not_gt
  apply no_walk s _ t
  let r := keys (priceRow ((m.extend [whole doubleRoot]).before.length+1) m.current)
  have pos : 0 < r.length := by simp [r,keys,priceRow,List.length_pos_iff,List.ne_nil_of_mem m']
  change nu r ≠ []
  obtain ⟨ds,z,k⟩ := (List.eq_nil_or_concat r).resolve_left (List.length_pos_iff.mp pos)
  rw [k,List.concat_eq_append,nu,List.foldl_append];simp

theorem mount_protected (F : Forest) :
    ∀ c ∈ (shift 0 2 F).cols.map (fill 1), Inside c ∨ c = bare 1 := by
  intro c m
  obtain ⟨a,t,rfl⟩ := List.mem_map.mp m
  rw [fill];split
  · exact .inr rfl
  cases F;rw [ker_shift_node,Tree.cols] at t
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp t;exact .inl ⟨_,rfl⟩
end R5ZBTZone
