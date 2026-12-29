import R5SeriesRows

/-! 末 9 的两层阶梯。第一层每列增加一个零次地址，第二层保持前一列的行数。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OneY.Normalization (push)
noncomputable section

def S (K n : ℕ) := term (nine_peak K) n

def labels : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | i+2 => 4+i

theorem labels_inc : StrictMono labels := by
  apply strictMono_nat_of_lt_succ
  rintro (_|_|i)
  · decide
  · decide
  change 4+i < 4+(i+1)
  omega

theorem S_width (K n : ℕ) : (S K n).n = 5+n := unit_width _ _ _

theorem S_take (K n : ℕ) : (S K n).take 5 = beginAt (K+1) := by
  rw [S,term_cut _ _ le_rfl];exact high_head _

theorem S_step (K n : ℕ) : (S K (n+1)).take (5+n) = S K n := unit_head _ _ _

theorem stairPeak (K n : ℕ) : (S K (n+1)).Peak (5+n) (Row (4+n)) (4+n) := by
  let p := nine_peak K
  have q : p.down.Peak 5 (Row 4) 4 := by rw [nine_down];exact eight_peak K
  have v := ((tiles p (n+1)).block n (Nat.le_succ n)).peak (Single.push (by decide) _) q
  have b : push 4 (n*(5-4)) 5 = 5+n := by rw [push_right (by decide)];omega
  have c : push 4 (n*(5-4)) 4 = 4+n := by rw [push_at];omega
  change (output p (n+1)).Peak _ (Row (push 4 (n*(5-4)) 4)) _ at v
  rw [b,c] at v
  exact v.transport ((take_same _ _).symm (by unfold border;omega))

/-- 末列每条边都能下移到峰根。根列的旧行度数为零，不能再接一层地址。 -/
theorem stairCover {A : Table} {x y m k : ℕ} (s : Lines A x m labels)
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

theorem S_last (K n : ℕ) : Lines (S K n) (4+n) (n+2) labels := by
  induction n with
  | zero =>
    have e : Same (S K 0) (board (nine K)) 5 := term_pre _ _
    refine ⟨le_rfl,rfl,rfl,fun l _ => labels_inc l,?_,?_⟩
    · intro i u
      apply (e (by decide : 4 < 5)).mpr
      apply (high_four_edges _).mpr
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact .inl ⟨rfl,.inl rfl⟩
      exact .inr ⟨rfl,rfl⟩
    intro g j b
    rcases (high_four_edges _).mp ((e (by decide : 4 < 5)).mp b) with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨0,by decide,rfl⟩
    exact ⟨1,by decide,rfl⟩
  | succ n ih =>
    have p := stairPeak K n
    have s : Lines (S K (n+1)) (4+n) (n+2) labels := by
      rw [← S_step K n] at ih
      exact ih.same (take_same _ _ (by omega : 4+n < 5+n))
    rw [show 4+(n+1) = 5+n by omega]
    refine ⟨by omega,rfl,rfl,fun l _ => labels_inc l,?_,?_⟩
    · intro i u
      rcases (show i ≤ n+2 by omega).eq_or_lt with rfl|v
      · exact p.bit
      exact Table.trans (s.active v) p.bit (inc (labels_inc v)).le
    intro g j b
    rcases stairCover s p (by omega) le_rfl b with ⟨i,v,rfl⟩|⟨rfl,_⟩
    · exact ⟨i,by omega,rfl⟩
    exact ⟨n+2,by omega,rfl⟩

theorem S_lines (K n : ℕ) : Lines (S K (n+1)) (5+n) (n+3) labels := by
  rw [show 5+n = 4+(n+1) by omega];exact S_last K (n+1)

theorem S_edge (K n : ℕ) {i : ℕ} (h : i < n+3) :
    S K (n+1) (Row (labels i)) (4+n) (5+n) :=
  (stairPeak K n).lower_path ((S_lines K n).active h) (labels_inc.monotone (show i ≤ n+2 by omega))

def U (K n t : ℕ) := term (stairPeak K n) t

theorem U_width (K n t : ℕ) : (U K n t).n = 5+n+t := by
  rw [U,term_n,border,show 5+n-(4+n) = 1 by omega,mul_one]

theorem U_take (K n t : ℕ) : (U K n t).take 5 = beginAt (K+1) := by
  rw [U,term_cut _ _ (by omega : 5 ≤ 5+n),S_take]

theorem U_zero (K n : ℕ) : U K n 0 = S K n := by rw [U,term_zero,S_step]

theorem U_step (K n t : ℕ) : (U K n (t+1)).take (5+n+t) = U K n t := by
  have u := term_head (stairPeak K n) t
  rw [border,show 5+n-(4+n) = 1 by omega,mul_one] at u
  exact u

/-- 降一恰好删去最高行，下一峰仍然在同一根上。 -/
theorem stairDown (K n : ℕ) : (stairPeak K n).down.Peak (5+n) (Row (labels (n+1))) (4+n) := by
  have p := stairPeak K n
  refine ⟨(p.right_iff le_rfl).mpr ⟨S_edge K n (by omega),inc (labels_inc (Nat.lt_succ_self (n+1)))⟩,?_⟩
  intro g i h
  have l := lt h
  refine ⟨?_,fun _ => by omega⟩
  have b := S_last K n
  rw [← S_step K n] at b
  have a := b.same (take_same _ _ (by omega : 4+n < 5+n))
  have z := (S_lines K n).lowerAt (j:=n+2) p (by omega) a
  obtain ⟨j,w,rfl⟩ := z.cover h
  exact inc.monotone (labels_inc.monotone (show j ≤ n+1 by omega))

/-- 复制步长为一，最高行的地址严格早于复制根，因此周期搬移只移动根和末列。 -/
theorem U_peak (K n t : ℕ) :
    (U K n (t+1)).Peak (5+n+t) (Row (labels (n+1))) (4+n+t) := by
  let p := stairPeak K n
  induction t with
  | zero =>
    have q := stairDown K n
    have v : 5+n < border (5+n) (4+n) 1 := by unfold border;omega
    exact q.transport (fun {_ _} => ((tiles p 1).start (Nat.lt_succ_self _)).symm.trans
      ((take_same _ _).symm v))
  | succ t ih =>
    have s : Slide (U K n (t+1)) (U K n (t+1+1)) (4+n) 1 (5+n+t+1) := by
      have a := periodic p (t+1)
      change Slide (U K n (t+1)) _ _ _ (U K n (t+1)).n at a
      rw [U_width,show 5+n-(4+n) = 1 by omega,← Nat.add_assoc] at a
      exact a
    have v := s.peak (Single.push (by omega) _) ih
    have l : labels (n+1) < 4+n := labels_inc (Nat.lt_succ_self (n+1))
    rw [map_left (valid ih.bit) (show (Row (labels (n+1))).size ≤ 4+n from Nat.succ_le_of_lt l),
      push_right (by omega : 4+n ≤ 5+n+t),push_right (by omega : 4+n ≤ 4+n+t)] at v
    exact v

theorem U_last (K n t : ℕ) : Lines (U K n t) (4+n+t) (n+2) labels := by
  induction t with
  | zero => rw [U_zero];exact S_last K n
  | succ t ih =>
    have p := U_peak K n t
    rw [← U_step K n t] at ih
    have s := ih.same (take_same _ _ (by omega : 4+n+t < 5+n+t))
    have l : labels (n+1) < 4+n+t := lt_of_lt_of_le
      (show labels (n+1) < 4+n from labels_inc (Nat.lt_succ_self (n+1))) (by omega)
    rw [show 4+n+(t+1) = 5+n+t by omega]
    refine ⟨s.two,s.zero,s.one,s.sorted,?_,?_⟩
    · intro i v
      exact Table.trans (s.active v) p.bit (inc.monotone (labels_inc.monotone (show i ≤ n+1 by omega)))
    intro g j b
    exact (stairCover s p (by omega) l.le b).resolve_right (fun h => l.ne h.2)

theorem U_lines (K n t : ℕ) : Lines (U K n (t+1)) (5+n+t) (n+2) labels := by
  rw [show 5+n+t = 4+n+(t+1) by omega];exact U_last K n (t+1)

theorem U_edge (K n t : ℕ) {i : ℕ} (h : i < n+2) :
    U K n (t+1) (Row (labels i)) (4+n+t) (5+n+t) :=
  (U_peak K n t).lower_path ((U_lines K n t).active h)
    ((show labels i < 4+n from labels_inc h).le.trans (Nat.le_add_right _ _))

end
end R5Series.Rows
