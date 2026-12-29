import R5WColorsBound

/-! 普通两游标扫描的顶字余数。两行的键都不要求单调。 -/
set_option autoImplicit false
namespace R5HighCheck
open BTBMS BTBMS.Scan BTBMS.Closure R5WColors

theorem scan (D : Key) (xs ys : List Key) (hx : ∀ x ∈ xs, x ≤ D) (hy : ∀ y ∈ ys, y ≤ D) :
    (xs.drop (scanCount xs ys)).count D = xs.count D - ys.count D := by
  match xs,ys with
  | [],_ => simp
  | _::_,[] => rw [scanCount]; simp
  | x::xs,y::ys =>
    rw [List.forall_mem_cons] at hx hy
    rw [scanCount,← Key.compare_eq_keyCmp]
    cases c : compare x y with
    | lt =>
      have e := ((compare_lt_iff_lt.mp c).trans_le hy.1).ne
      simp only [List.drop_succ_cons,scan D xs (y::ys) hx.2 (List.forall_mem_cons.mpr hy)]
      simp [List.count_cons,e]
    | eq =>
      obtain rfl := compare_eq_iff_eq.mp c
      simp only [List.drop_succ_cons,scan D xs ys hx.2 hy.2,List.count_cons]
      omega
    | gt =>
      have e := ((compare_gt_iff_gt.mp c).trans_le hx.1).ne
      rw [scan D (x::xs) ys (List.forall_mem_cons.mpr hx) hy.2]
      simp [List.count_cons,e]
termination_by xs.length + ys.length

def keys (b : ℕ) (c : Column) := c.map fun x => relKey b x.2

def tops (k b : ℕ) (c : Column) := (keys b c).count (cap k)

def Row (k m b : ℕ) (c : Column) := (∀ x ∈ c, relKey b x.2 ≤ cap k) ∧ tops k b c ≤ m

def Good (k m b : ℕ) (F : Forest) := spxAll (Row k m) b F

def Whole (k m b : ℕ) (c : Column) := Row k m b c ∧ ∀ x ∈ c, Good k m (b+1) x.2

variable {k m b r t : ℕ} {c d : Column}

theorem tops_append : tops k b (c ++ d) = tops k b c + tops k b d := by
  simp [tops,keys]

theorem Row.le_keys (h : Row k m b c) : ∀ x ∈ keys b c, x ≤ cap k := by
  simpa only [keys,List.forall_mem_map] using h.1

theorem remaining (hc : Row k m r c) (hd : Row k m t d) :
    tops k r (c.drop (scanCount (keys r c) (keys t d))) = tops k r c - tops k t d := by
  unfold tops
  rw [← scan _ _ _ hc.le_keys hd.le_keys]
  simp only [keys,List.map_drop]

theorem Whole.sub {u : Column} (h : Whole k m b c) (s : u.Sublist c) : Whole k m b u :=
  ⟨⟨fun x hx => h.1.1 x (s.subset hx),((s.map _).count_le _).trans h.1.2⟩,
   fun x hx => h.2 x (s.subset hx)⟩

theorem Whole.join (h : Whole k m b c) (g : Whole k m b d)
    (l : tops k b c + tops k b d ≤ m) : Whole k m b (c ++ d) := by
  refine ⟨⟨List.forall_mem_append.mpr ⟨h.1.1,g.1.1⟩,by rwa [tops_append]⟩,
    List.forall_mem_append.mpr ⟨h.2,g.2⟩⟩

theorem Row.lower {q : ℕ} {X Y : Forest} (le : Y ≤ X) (h : Row k m b (c ++ [(q,X)])) :
    Row k m b (c ++ [(q,Y)]) ∧ tops k b (c ++ [(q,Y)]) ≤ tops k b (c ++ [(q,X)]) := by
  obtain ⟨a,l⟩ := h
  rw [List.forall_mem_append,List.forall_mem_singleton] at a
  have e : relKey b Y ≤ relKey b X := le_of_not_gt fun u => le.not_gt ((relKey_lt_iff _ _ _).mp u)
  have f : relKey b X ≤ cap k := a.2
  have u : tops k b (c ++ [(q,Y)]) ≤ tops k b (c ++ [(q,X)]) := by
    rw [tops_append,tops_append]
    by_cases hy : relKey b Y = cap k
    · have hx := le_antisymm f (hy ▸ e : cap k ≤ relKey b X)
      simp [tops,keys,hy,hx]
    · simp [tops,keys,hy]
  exact ⟨⟨List.forall_mem_append.mpr ⟨a.1,List.forall_mem_singleton.mpr (e.trans f)⟩,u.trans l⟩,u⟩

end R5HighCheck
