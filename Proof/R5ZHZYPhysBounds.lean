import R5ZHZYPhysStep

/-! 去掉相对键与递归计数器，按列中实际附高陈述原检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZHZYPhys
open BTBMS BTBMS.Scan BTBMS.Closure
variable {m b j : ℕ} {xs ys : List Key} {C : Column} {E : Forest}

theorem Fits.after (h : Fits m b (xs ++ ys)) :
    xs.count cap ≤ m ∧ Fits (m - xs.count cap) b ys := by
  induction xs generalizing m with
  | nil => simpa using h
  | cons x xs ih =>
    cases m with
    | zero =>
      rw [zero] at h
      have e : cap ∉ x::xs := fun hc => bare_lt.ne' (h.2 cap (List.mem_append_left _ hc))
      rw [List.count_eq_zero_of_not_mem e,Nat.sub_zero,zero]
      exact ⟨le_rfl,le_trans (by simp;omega) h.1,fun y hy => h.2 y (List.mem_append_right _ hy)⟩
    | succ m =>
      rw [List.cons_append] at h
      rcases h.head.lt_or_eq with l|rfl
      · rw [List.count_cons_of_ne l.ne];exact ih ((low l).mp h)
      rw [List.count_cons_self,Nat.succ_sub_succ_eq_sub,Nat.add_le_add_iff_right]
      exact ih (full.mp h)

theorem Fits.of_count (hh : ∀ z ∈ xs, z ≤ cap) (hc : xs.count cap ≤ m)
    (ht : ∀ s t, xs = s ++ t → s.count cap = m → t.length ≤ b ∧ ∀ z ∈ t, z = .empty) :
    Fits m b xs := by
  induction xs generalizing m with
  | nil => simp [Fits]
  | cons x l ih =>
    cases m with
    | zero => exact zero.mpr (ht [] _ rfl rfl)
    | succ m =>
      have hl : ∀ z ∈ l, z ≤ cap := fun z hz => hh z (List.mem_cons_of_mem _ hz)
      rcases (hh x (by simp)).lt_or_eq with hx|rfl
      · rw [low hx]
        rw [List.count_cons_of_ne hx.ne] at hc
        apply ih hl hc
        intro s t e c
        exact ht (x::s) t (by rw [e];rfl) (by rw [List.count_cons_of_ne hx.ne,c])
      rw [full]
      rw [List.count_cons_self,Nat.add_le_add_iff_right] at hc
      apply ih hl hc
      intro s t e c
      exact ht (cap::s) t (by rw [e];rfl) (by rw [List.count_cons_self,c])

def tops (j : ℕ) (C : Column) := (C.map Prod.snd).count (S j)

theorem count (j : ℕ) (C : Column) : (letters j C).count cap = tops j C := by
  rw [← rel_S j,show letters j C = (C.map Prod.snd).map (relKey j) by rw [List.map_map];rfl]
  exact List.count_map_of_injective _ _ (relKey_injective j) _

def Bounds (m b j : ℕ) (C : Column) :=
  (∀ x ∈ C, x.2 ≤ S j) ∧ tops j C ≤ m ∧
  ∀ L R, C = L ++ R → tops j L = m → R.length ≤ b ∧ ∀ x ∈ R, x.2 = .empty

theorem bounds : Fits m b (letters j C) ↔ Bounds m b j C := by
  constructor
  · intro h
    refine ⟨height h,?_,?_⟩
    · rw [←count];exact (Fits.after (xs:=letters j C) (ys:=[]) (by simpa using h :
        Fits m b (letters j C ++ []))).1
    rintro L R rfl hn
    rw [show letters j (L ++ R) = letters j L ++ letters j R from List.map_append] at h
    have ht := h.after.2
    rw [count,hn,Nat.sub_self,Fits.zero] at ht
    exact ⟨by simpa [letters] using ht.1,fun x hx => relKey_eq_empty.mp
      (ht.2 (relKey j x.2) (List.mem_map.mpr ⟨x,hx,rfl⟩))⟩
  rintro ⟨hh,hc,ht⟩
  apply Fits.of_count _ (by rw [count];exact hc)
  · intro s t e n
    obtain ⟨L,R,rfl,hs,hr⟩ := List.map_eq_append_iff.mp e
    subst s t
    change (letters j L).count cap = m at n
    rw [count] at n
    obtain ⟨len,bare⟩ := ht L R rfl n
    refine ⟨by simpa using len,fun z hz => ?_⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact relKey_eq_empty.mpr (bare x hx)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
  rw [←rel_S j]
  exact not_lt.mp fun l => (hh x hx).not_gt ((relKey_lt_iff j _ _).mp l)

theorem P.read (p : P m b E) {c : ColAddr} (hc : E.colAt c = some C) : Bounds m b (c.num 0) C :=
  bounds.mp (p.2 _ _ hc)

theorem paper : P m b E ↔ First E ∧ ∀ c C, E.colAt c = some C → Bounds m b (c.num 0) C := by
  exact ⟨fun h => ⟨h.1,fun _ _ hc => h.read hc⟩,fun h => ⟨h.1,fun c C hc => bounds.mpr (h.2 c C hc)⟩⟩
end R5ZHZYPhys
