import R5ZBTMount

/-! 同一水平层的真正最低后继。内价须已处理，普通弱尾和不公用位置不调用此步。 -/
set_option autoImplicit false
namespace R5Z.BT
open BTBMS Scan

def floorLast (p : ℕ) (a : ℕ × Key) : ℕ × Key :=
  if positivePure a.2 then (a.1, floorFee (degree a.2 - 1) p) else a

def shortRest (p : ℕ) (r : Row Key) := r.modify (r.length - 1) (floorLast p)

theorem short_length (p : ℕ) (r : Row Key) : (shortRest p r).length = r.length := by
  simp [shortRest]

/-- 这里 h 是原生真实价。宿主提升以后，末纯的最低替代价仍可按新宿主读回。 -/
theorem floor_relative (p d : ℕ) : ∃ H, floorFee d p = relKey (p+1) H := by
  let pair : Column := [(p+1,Tree.empty),(p+1,Tree.empty)]
  let last : Column := [(p+1,Tree.empty),(p,Tree.empty)]
  refine ⟨Tree.node (List.replicate d pair ++ [last]),?_⟩
  have eq : ∀ k, Tree.mapCols (fun i => if i < p+1 then (false,i) else (true,i-(p+1)))
      (List.replicate k pair ++ [last]) = (floorFee k p).cols := by
    intro k
    induction k with
    | zero =>
      simp [floorFee,Tree.cols,Tree.mapCols,Tree.mapCol,Tree.map,last,Tree.empty]
    | succ k ih =>
      simp only [List.replicate_succ,List.cons_append,Tree.mapCols,ih]
      simp [pair,Tree.mapCol,Tree.map,Tree.mapCols,Tree.empty,duo,floorFee,Tree.cols,List.replicate_succ]
  rw [relKey,Tree.map,eq]
  rfl

theorem short_source {p : ℕ} {r : Row Key} {h : Key} (m : h ∈ keys (shortRest p r)) :
    h ∈ keys r ∨ ∃ d, h = floorFee d p := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ha
  unfold shortRest at hi ⊢
  rw [List.getElem_modify]
  have mem : i < r.length := by simpa only [List.length_modify] using hi
  have u : r[i].2 ∈ keys r := List.mem_map.mpr ⟨r[i],List.getElem_mem mem,rfl⟩
  split
  · rw [floorLast]
    split
    · exact Or.inr ⟨_,rfl⟩
    · exact Or.inl u
  · exact Or.inl u

def minRow (p : ℕ) (c : Column) (i : ℕ) : Row Key :=
  let z := priceRow p c
  bill p (due z i) ++ shortRest p (rest z (due z i))

def minColumn (p : ℕ) (c : Column) (i : ℕ) := rebuild (p+1) (minRow p c i)

theorem min_source (p : ℕ) (c : Column) {i : ℕ} (m : mark (priceRow p c) = some i)
    {h : Key} (mem : h ∈ keys (minRow p c i)) :
    h ∈ keys (priceRow p c) ∨ ∃ d, h = floorFee d p := by
  have sub := copied_slots (priceRow p c) p (i+1) (mark_spec m).1
  rw [reply,keys_append] at sub
  simp only [minRow,keys_append,List.mem_append] at mem
  rcases mem with a | a
  · exact Or.inl (sub.subset (List.mem_append.mpr (.inl a)))
  · exact (short_source a).imp_left fun u => sub.subset (List.mem_append.mpr (.inr u))

theorem min_relative (p : ℕ) (c : Column) {i : ℕ} (m : mark (priceRow p c) = some i) :
    priceRow (p+1) (minColumn p c i) = minRow p c i := by
  apply remount (le_refl _)
  intro k hk
  rcases min_source p c m hk with a | ⟨d,rfl⟩
  · obtain ⟨H,rfl⟩ := earlyKeys p c k a
    exact ⟨_, (key_remount (Nat.le_succ p) H).symm⟩
  · exact floor_relative p d

/-- 当前列未读的真实槽数。开放列取零。 -/
def debt (r : Row Key) : ℕ :=
  match mark r with
  | none => 0
  | some i => (rest r (due r i)).length

def nextMin (p : ℕ) (c : Column) : Option Column :=
  let r := priceRow p c
  match mark r with
  | none => none
  | some i => if (rest r (due r i)).isEmpty then none else some (minColumn p c i)

theorem debt_bound (p : ℕ) (c : Column) : debt (priceRow p c) ≤ c.length - 1 := by
  unfold debt
  split
  · exact Nat.zero_le _
  · rename_i i h
    rw [due_rest h,List.length_drop,priceRow,List.length_map]
    omega

theorem debt_min {p : ℕ} {c d : Column} (step : nextMin p c = some d) :
    debt (priceRow (p+1) d) < debt (priceRow p c) := by
  simp only [nextMin] at step
  cases h : mark (priceRow p c) with
  | none => rw [h] at step; contradiction
  | some i =>
    simp only [h] at step
    split at step
    · contradiction
    · rename_i ne
      cases step
      rw [min_relative p c h,debt,debt,h]
      simp only
      split
      · simpa [List.length_pos_iff] using ne
      · rename_i j a
        exact next_rest_shorter h (due_early c) (short_length p _) a

/-- 有限步计算同层最低链。 -/
def fill (n : ℕ) : ℕ → Column → List Column :=
  (List.replicate n ()).foldr (fun _ rec p c =>
    match nextMin p c with
    | none => []
    | some d => d :: rec (p+1) d) (fun _ _ => [])

def closeLevel (p : ℕ) (c : Column) := fill (debt (priceRow p c)) p c

theorem fill_succ (n p : ℕ) (c : Column) : fill (n+1) p c =
    match nextMin p c with
    | none => []
    | some d => d :: fill n (p+1) d := by
  rw [fill,List.replicate_succ,List.foldr_cons]
  rfl

theorem fill_length (n p : ℕ) (c : Column) : (fill n p c).length ≤ n := by
  induction n generalizing p c with
  | zero => exact le_rfl
  | succ n ih =>
    rw [fill_succ]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _ _)

theorem close_bound (p : ℕ) (c : Column) : (closeLevel p c).length ≤ c.length - 1 :=
  (fill_length _ _ _).trans (debt_bound _ _)

/-- 足够多的步数给出同一份结果。 -/
theorem fill_stable (n p : ℕ) (c : Column) (h : debt (priceRow p c) ≤ n) :
    fill (n+1) p c = fill n p c := by
  induction n generalizing p c with
  | zero =>
    rw [fill_succ]
    cases e : nextMin p c with
    | none => rfl
    | some d => have := debt_min e; omega
  | succ n ih =>
    rw [fill_succ,fill_succ n]
    cases e : nextMin p c with
    | none => rfl
    | some d => simp only [ih _ d (show debt (priceRow (p+1) d) ≤ n by have := debt_min e; omega)]

theorem fill_eq (p : ℕ) (c : Column) {n : ℕ} (h : debt (priceRow p c) ≤ n) :
    fill n p c = closeLevel p c := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih => exact (fill_stable n p c h).trans ih

theorem close_eq (p : ℕ) (c : Column) : closeLevel p c =
    match nextMin p c with
    | none => []
    | some d => d :: closeLevel (p+1) d := by
  rw [← fill_eq p c (Nat.le_succ _),fill_succ]
  cases e : nextMin p c with
  | none => rfl
  | some d => simp only [fill_eq (p+1) d (debt_min e).le]


def two : List Key := [Tree.empty,Tree.empty]

private theorem empty_of_le {h : Key} (l : h ≤ Tree.empty) : h = Tree.empty := by
  cases h with
  | node c =>
    cases c with
    | nil => rfl
    | cons a c => exact absurd (show (Tree.empty : Key) < Tree.node (a :: c) from rfl) (not_lt.mpr l)

theorem fine_above (p : ℕ) (s : List Key) (hs : Noninc s) (e : fine p s = true) : two < s := by
  by_contra! le
  have zero : Early p s := by
    cases s with
    | nil => intro h m; contradiction
    | cons a t =>
      have z : a = Tree.empty := by
        exact empty_of_le (le.lt_or_eq.elim (fun u =>
          (List.cons_lt_cons_iff.mp u).elim le_of_lt (fun l => l.1.le)) (fun u => (List.cons.inj u).1.le))
      intro h m
      refine ⟨Tree.empty,?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact z
      · exact empty_of_le (((List.pairwise_cons.mp hs).1 _ m).trans z.le)
  rw [no_fine zero] at e
  contradiction

theorem due_above {r : Row Key} {i : ℕ} (m : mark r = some i) : two < due r i := by
  obtain ⟨l,h⟩ := mark_spec m
  rw [unpaid,List.getElem?_eq_getElem l] at h
  exact fine_above r[i].1 _ (cutQuery_noninc _ _) h

/-- 新列的公用性由旧根传入。末价改写不改变这次严格查询。 -/
theorem next_public {p : ℕ} {c d : Column} (step : nextMin p c = some d) :
    g (priceRow (p+1) d) two = some p := by
  simp only [nextMin] at step
  cases h : mark (priceRow p c) with
  | none => rw [h] at step; contradiction
  | some i =>
    simp only [h] at step
    split at step
    · contradiction
    · cases step
      rw [min_relative p c h,g,rest,List.head?_drop]
      apply bill_at
      let s := due (priceRow p c) i
      let r := shortRest p (rest (priceRow p c) s)
      have b := due_above h
      have hs : Noninc s := cutQuery_noninc _ _
      have ht : Noninc two := by simp [two,Noninc]
      have q : amount (bill p s) = s := by rw [amount,keys_bill,nu_of_noninc hs]
      have u := pos_amount (bill p s) r
      rw [q] at u
      have hi := hit_amount (bill p s) r
      rw [q] at hi
      by_contra! n
      have le : pos (bill p s ++ r) s ≤ pos (bill p s ++ r) two := by
        rw [u,bill,List.length_map]
        exact n
      have l := (cutQuery_mono _ le).trans (cursor_spec _ _ ht).1
      rw [show cutQuery (keys (bill p s ++ r)) (pos (bill p s ++ r) s) = s from hi] at l
      exact b.not_ge l


/-- 连续补链的一列要么抄用原价，要么是某次新造的两裸末根。 -/
theorem next_source {p : ℕ} {c d : Column} (step : nextMin p c = some d)
    {k : Key} (m : k ∈ keys (priceRow (p+1) d)) :
    k ∈ keys (priceRow p c) ∨ ∃ j, k = floorFee j p := by
  simp only [nextMin] at step
  cases h : mark (priceRow p c) with
  | none => rw [h] at step; contradiction
  | some i =>
    simp only [h] at step
    split at step
    · contradiction
    · cases step
      rw [min_relative p c h] at m
      exact min_source p c h m

theorem chain_source {p : ℕ} {c d : Column} {i : ℕ}
    (step : (closeLevel p c)[i]? = some d) {k : Key} (m : k ∈ keys (priceRow (p+(i+1)) d)) :
    k ∈ keys (priceRow p c) ∨ ∃ q j, p ≤ q ∧ q ≤ p+i ∧ k = floorFee j q := by
  induction i generalizing p c with
  | zero =>
    rw [close_eq] at step
    cases e : nextMin p c with
    | none => rw [e] at step; contradiction
    | some a =>
      simp only [e,List.getElem?_cons_zero,Option.some.injEq] at step
      subst a
      exact (next_source e m).imp_right fun ⟨j,b⟩ => ⟨p,j,le_rfl,le_rfl,b⟩
  | succ i ih =>
    rw [close_eq] at step
    cases e : nextMin p c with
    | none => rw [e] at step; contradiction
    | some a =>
      simp only [e,List.getElem?_cons_succ] at step
      rw [show p + (i+1+1) = p+1 + (i+1) by omega] at m
      rcases ih step m with b | ⟨q,j,l,u,v⟩
      · exact (next_source e b).imp_right fun ⟨j,w⟩ => ⟨p,j,le_rfl,by omega,w⟩
      · exact Or.inr ⟨q,j,by omega,by omega,v⟩

/-- 逐层复制还原到实际附高，给出可复用的改号量 i+1。 -/
theorem chain_height {p : ℕ} {c d : Column} {i r : ℕ} {H : Forest}
    (step : (closeLevel p c)[i]? = some d) (mem : (r,H) ∈ d) :
    (∃ u F, (u,F) ∈ c ∧ H = shift p (i+1) F) ∨
    (∃ q j, p ≤ q ∧ q ≤ p+i ∧ relKey (p+(i+1)) H = floorFee j q) := by
  have m : relKey (p+(i+1)) H ∈ keys (priceRow (p+(i+1)) d) := by
    simp [keys,priceRow]
    exact ⟨r,H,mem,rfl⟩
  apply (chain_source step m).imp_left
  intro h
  simp [keys,priceRow] at h
  obtain ⟨u,F,b,eq⟩ := h
  refine ⟨u,F,b,?_⟩
  have a := congrArg (mount (p+(i+1))) eq
  rw [mount_relative,show mount (p+(i+1)) (relKey (p+(i+1)) H) = H from
    (mount_relative _ 0 H).trans (shift_zero _ H)] at a
  exact a.symm

end R5Z.BT
