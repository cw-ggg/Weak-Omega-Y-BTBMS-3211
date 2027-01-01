import R5ZPublic
/-! (10.6) 的原生部分。最高行 H 的付款父在 q 以前，落点后间隙各行严格小于 H。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {H g : Addr} {q r z i j t d f m : ℕ}

def Ceiling (A : Table) (q r : ℕ) (H : Addr) :=
  ∀ ⦃i g⦄, q ≤ i → A g i r → g < H

theorem ceiling_of_paid (b : OY.Pays (col A r) H m) (l : m < q) : Ceiling A q r H := by
  intro i g s e
  exact ((OY.pays_iff (A.fits _)).mp b).2 (l.trans_le s) e

theorem early_map (b : A H m r) (l : m < q) : H.map (push q d) = H := by
  have u := (Table.loc b).root
  apply map_left (Table.valid b)
  rw [Addr.size_eq (Table.pos b)];omega

theorem Ceiling.pass (c : Ceiling A q r H) (b : A H m r) (l : m < q)
    (qr : q ≤ r) (s : A.Slide A q d (r+1)) (a : Ceiling A q (q+d) H) :
    Ceiling A q (r+d) H := by
  intro i g u y
  rcases lt_or_ge i (q+d) with p|p
  · exact a u (s.across u p qr le_rfl y)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (by omega : d ≤ i)
  have t := Table.lt y
  have x : q ≤ k := by omega
  have eq : push q d k = k+d := push_right x
  have e : A g (push q d k) (push q d r) := by rw [eq,push_right qr]; exact y
  obtain ⟨_,h,v,w⟩ := s.back (Nat.lt_succ_self _) (by omega : k < r) (.last s.strict k) e
  exact w.trans_lt ((Addr.strict s.strict (c x v)).trans_eq (early_map b l))

/-- 达到指定门槛时，收到的所有较晚格恰为付款父旧列的相同位置。 -/
theorem Ceiling.freeze (c : Ceiling A q r H) (e : A g r f)
    (l : H.tip r 0 ≤ g) (u : q ≤ i) (v : i < r) (h : Addr) : A h i f ↔ A h i r := by
  have low : ∀ ⦃a k⦄, q ≤ a → A k a r → A k a f := by
    intro a k t b
    have z := Table.lt b
    have p := (Table.loc b).root
    have w : k.size ≤ r := by rw [Addr.size_eq (Table.pos b)];omega
    exact (Table.branch e z ((Addr.lt_tip (Table.valid b) w (c t b) 0).le.trans l)).mpr b
  refine ⟨fun y => ?_,low u⟩
  by_contra b
  obtain ⟨a,k,w,_,e,n⟩ := Table.order e v y b
  exact n (low (u.trans w.le) e)

/-- 直至首败列（含该列）的预报，保留完整原表的真实右文。
    `strict` 指严格不等时恰到达 X。在它以前原生列完全一致。 -/
structure Forecast (A B : Table) (q d j : ℕ) : Prop where
  matchAll : A.Slide B q d (j+1)
  pre : Same B A (j+d)
  strict : Short B (j+d) A (j+d) (j+d)

theorem First.forecast (w : First A q d j) : ∃ B, Forecast A B q d j := by
  obtain ⟨B,t,e,b⟩ := w.over.failed
  exact ⟨B,t,e,b⟩

namespace Forecast
variable (w : Forecast A B q d j)
include w

theorem through (z : f ≤ j) : Dom (col B (f+d)) (col A (f+d)) (f+d) := by
  rcases z.eq_or_lt with rfl|x
  · exact w.strict.1
  exact (w.pre.match_col (by omega : f+d < j+d) _).dom

theorem payment (z : f ≤ j) (u : q ≤ r) (h : A g r f) :
    ∃ i k, r+d ≤ i ∧ A k i (f+d) := by
  have b := w.matchAll.carry (Nat.lt_succ_of_le z) h
  have y := Table.lt h
  rw [push_right u,push_right (u.trans y.le)] at b
  by_cases v : A (g.map (push q d)) (r+d) (f+d)
  · exact ⟨_,_,le_rfl,v⟩
  obtain ⟨i,k,l,_,p,_⟩ := w.through z (by omega : r+d < f+d) b v
  exact ⟨i,k,l.le,p⟩

theorem next (z : r < j) (u : q ≤ r) (h : A g r (r+1)) :
    A (g.map (push q d)) (r+d) (r+1+d) := by
  have b := w.matchAll.carry (Nat.succ_le_succ z) h
  rw [push_right u,push_right (u.trans (Nat.le_succ _))] at b
  by_contra n
  obtain ⟨_,_,l,t,_⟩ := w.through (by omega : r+1 ≤ j) (by omega : r+d < r+1+d) b n
  omega

theorem old (z : r < j) : A.Slide A q d (r+1) :=
  (w.matchAll.restrict (by omega : r+1 ≤ j+1)).target w.pre
    (fun _ k => by unfold push; split <;> omega)

/-- 同一位早父的实际付款在不晚于首败前一列时精确对应。 -/
theorem early_paid (z : r < j) (u : q ≤ r) (b : OY.Pays (col A r) H m)
    (l : m < q) (a : Ceiling A q (q+d) H) : OY.Pays (col A (r+d)) H m := by
  have s := w.old z
  have f := (ceiling_of_paid b l).pass b.1 l u s a
  refine ⟨(s.late (Nat.lt_succ_self _) u l).mpr b.1,?_⟩
  intro i y
  rcases lt_or_ge i q with t|t
  · exact b.2 ((s.late (Nat.lt_succ_self _) u t).mp y)
  exact (lt_irrefl H (f t y)).elim

theorem early_eq (z : r < j) (u : q ≤ r) (l : i < q) : A g i (r+d) ↔ A g i r :=
  (w.old z).late (Nat.lt_succ_self _) u l

end Forecast
end R5Z.Failure
