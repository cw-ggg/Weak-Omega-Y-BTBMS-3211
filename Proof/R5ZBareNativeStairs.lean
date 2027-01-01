import R5ZBareNativePeak
/-! 移植 R5SeriesStairs 的两次复制归纳。前缀由窗口任意给定，入口改在第 6 列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZBareNative
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series R5Series.Rows
open OneY.Normalization (push)
noncomputable section

structure Setup (B : Table) extends Window B where
  tip : B.Peak 7 (bare 6 1) 6

variable {B : Table}

def S (v : Setup B) (n : ℕ) := term v.tip n

def labels : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | i+2 => 6+i

theorem labels_inc : StrictMono labels := by
  apply strictMono_nat_of_lt_succ
  rintro (_|_|i)
  · decide
  · decide
  change 6+i < 6+(i+1)
  omega

theorem S_width (v : Setup B) (n : ℕ) : (S v n).n = 7+n := by rw [S,term_n,border];omega

theorem S_step (v : Setup B) (n : ℕ) : (S v (n+1)).take (7+n) = S v n := by simpa [S,border] using term_head v.tip n

theorem stairPeak (v : Setup B) (n : ℕ) : (S v (n+1)).Peak (7+n) (Row (6+n)) (6+n) := by
  let p := v.tip
  have q : p.down.Peak 7 (Row 6) 6 := down v.toWindow p
  have ev := ((tiles p (n+1)).block n (Nat.le_succ n)).peak (Single.push (by decide) _) q
  have b : push 6 (n*(7-6)) 7 = 7+n := by rw [push_right (by decide)];omega
  have c : push 6 (n*(7-6)) 6 = 6+n := by rw [push_at];omega
  change (output p (n+1)).Peak _ (Row (push 6 (n*(7-6)) 6)) _ at ev
  rw [b,c] at ev
  exact ev.transport ((take_same _ _).symm (by unfold border;omega))

/-- 末列每条边都能下移到峰根。根列的旧行度数为零，不能再接一层地址。 -/
theorem cover_step {A : Table} {x y m k : ℕ} (s : Lines A x m labels)
    (p : A.Peak y (Row k) x) (u : x+1 = y) (l : k ≤ x) {g : Addr} {j : ℕ}
    (b : A g j y) : (∃ i, i < m ∧ g = Row (labels i)) ∨ (g = Row x ∧ k = x) := by
  have q : g.q ≤ x := (Table.le b).trans (by have := lt b;omega)
  have a := loc (p.lower_path b q)
  rcases a.atCol with t|⟨P,d,rfl,rfl|t⟩
  · exact .inl (s.cover t)
  · have h := (p.high b).1
    have e : k = x := l.antisymm (le_of_not_gt fun z => (Addr.tip_left _ z 0 d).not_ge h)
    subst k
    have z : d = 0 := Nat.eq_zero_of_not_pos fun v => (Addr.tip_right _ _ v).not_ge h
    subst d;exact .inr ⟨rfl,rfl⟩
  obtain ⟨i,_,rfl⟩ := s.cover t
  exact (Nat.not_lt_zero _ a.valid.2.2).elim

theorem S_last (v : Setup B) (n : ℕ) : Lines (S v n) (6+n) (n+2) labels := by
  induction n with
  | zero =>
    have e : Same (S v 0) B 7 := term_pre _ _
    refine ⟨le_rfl,rfl,rfl,fun l _ => labels_inc l,?_,?_⟩
    · intro i u
      apply (e (by decide : 6 < 7)).mpr
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact Table.trans v.root v.stamp.low
      exact v.stamp.high
    intro g j b
    rcases edges v.toWindow ((e (by decide : 6 < 7)).mp b) with rfl|rfl
    · exact ⟨0,by decide,rfl⟩
    exact ⟨1,by decide,rfl⟩
  | succ n ih =>
    have p := stairPeak v n
    have s : Lines (S v (n+1)) (6+n) (n+2) labels := by
      rw [← S_step v n] at ih
      exact ih.same (take_same _ _ (by omega : 6+n < 7+n))
    rw [show 6+(n+1) = 7+n by omega]
    refine ⟨by omega,rfl,rfl,fun l _ => labels_inc l,?_,?_⟩
    · intro i u
      rcases (show i ≤ n+2 by omega).eq_or_lt with rfl|v
      · exact p.bit
      exact Table.trans (s.active v) p.bit (inc (labels_inc v)).le
    intro g j b
    rcases cover_step s p (by omega) le_rfl b with ⟨i,v,rfl⟩|⟨rfl,_⟩
    · exact ⟨i,by omega,rfl⟩
    exact ⟨n+2,by omega,rfl⟩

theorem S_lines (v : Setup B) (n : ℕ) : Lines (S v (n+1)) (7+n) (n+3) labels := by
  rw [show 7+n = 6+(n+1) by omega];exact S_last v (n+1)

theorem S_edge (v : Setup B) (n : ℕ) {i : ℕ} (h : i < n+3) :
    S v (n+1) (Row (labels i)) (6+n) (7+n) :=
  (stairPeak v n).lower_path ((S_lines v n).active h) (labels_inc.monotone (show i ≤ n+2 by omega))

def U (v : Setup B) (n t : ℕ) := term (stairPeak v n) t

theorem U_width (v : Setup B) (n t : ℕ) : (U v n t).n = 7+n+t := by
  rw [U,term_n,border,show 7+n-(6+n) = 1 by omega,mul_one]

theorem U_zero (v : Setup B) (n : ℕ) : U v n 0 = S v n := by rw [U,term_zero,S_step]

theorem U_step (v : Setup B) (n t : ℕ) : (U v n (t+1)).take (7+n+t) = U v n t := by
  have u := term_head (stairPeak v n) t
  rw [border,show 7+n-(6+n) = 1 by omega,mul_one] at u
  exact u

/-- 降一恰好删去最高行，下一峰仍然在同一根上。 -/
theorem stairDown (v : Setup B) (n : ℕ) : (stairPeak v n).down.Peak (7+n) (Row (labels (n+1))) (6+n) := by
  have p := stairPeak v n
  refine ⟨(p.right_iff le_rfl).mpr ⟨S_edge v n (by omega),inc (labels_inc (Nat.lt_succ_self (n+1)))⟩,?_⟩
  intro g i h
  have l := lt h
  refine ⟨?_,fun _ => by omega⟩
  have b := S_last v n
  rw [← S_step v n] at b
  have a := b.same (take_same _ _ (by omega : 6+n < 7+n))
  have z := (S_lines v n).lowerAt (j:=n+2) p (by omega) a
  obtain ⟨j,w,rfl⟩ := z.cover h
  exact inc.monotone (labels_inc.monotone (show j ≤ n+1 by omega))

/-- 复制步长为一，最高行的地址严格早于复制根，因此周期搬移只移动根和末列。 -/
theorem U_peak (v : Setup B) (n t : ℕ) :
    (U v n (t+1)).Peak (7+n+t) (Row (labels (n+1))) (6+n+t) := by
  let p := stairPeak v n
  induction t with
  | zero =>
    have q := stairDown v n
    have w : 7+n < border (7+n) (6+n) 1 := by unfold border;omega
    exact q.transport (fun {_ _} => ((tiles p 1).start (Nat.lt_succ_self _)).symm.trans
      ((take_same _ _).symm w))
  | succ t ih =>
    have s : Slide (U v n (t+1)) (U v n (t+1+1)) (6+n) 1 (7+n+t+1) := by
      have a := periodic p (t+1)
      change Slide (U v n (t+1)) _ _ _ (U v n (t+1)).n at a
      rw [U_width,show 7+n-(6+n) = 1 by omega,← Nat.add_assoc] at a
      exact a
    have ov := s.peak (Single.push (by omega) _) ih
    have l : labels (n+1) < 6+n := labels_inc (Nat.lt_succ_self (n+1))
    rw [map_left (valid ih.bit) (show (Row (labels (n+1))).size ≤ 6+n from Nat.succ_le_of_lt l),
      push_right (by omega : 6+n ≤ 7+n+t),push_right (by omega : 6+n ≤ 6+n+t)] at ov
    exact ov

theorem U_last (v : Setup B) (n t : ℕ) : Lines (U v n t) (6+n+t) (n+2) labels := by
  induction t with
  | zero => rw [U_zero];exact S_last v n
  | succ t ih =>
    have p := U_peak v n t
    rw [← U_step v n t] at ih
    have s := ih.same (take_same _ _ (by omega : 6+n+t < 7+n+t))
    have l : labels (n+1) < 6+n+t := lt_of_lt_of_le
      (show labels (n+1) < 6+n from labels_inc (Nat.lt_succ_self (n+1))) (by omega)
    rw [show 6+n+(t+1) = 7+n+t by omega]
    refine ⟨s.two,s.zero,s.one,s.sorted,?_,?_⟩
    · intro i z
      exact Table.trans (s.active z) p.bit (inc.monotone (labels_inc.monotone (show i ≤ n+1 by omega)))
    intro g j b
    exact (cover_step s p (by omega) l.le b).resolve_right (fun h => l.ne h.2)

theorem U_lines (v : Setup B) (n t : ℕ) : Lines (U v n (t+1)) (7+n+t) (n+2) labels := by
  rw [show 7+n+t = 6+n+(t+1) by omega];exact U_last v n (t+1)

theorem U_edge (v : Setup B) (n t : ℕ) {i : ℕ} (h : i < n+2) :
    U v n (t+1) (Row (labels i)) (6+n+t) (7+n+t) :=
  (U_peak v n t).lower_path ((U_lines v n t).active h)
    ((show labels i < 6+n from labels_inc h).le.trans (Nat.le_add_right _ _))

end
end R5ZBareNative
