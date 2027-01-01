import R5ZFeePublicTrial
/-! 从数字前缀 1,2,4 在原生 code 上恢复公用层最初两条最高要求。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee
open OmegaY.Normalization.Scale Table Failure
open OmegaY.Expansion.Dynamics (Expr)
variable {A B : Table} {h g : Addr} {x m i n : ℕ}

theorem same_max (u : SlotMax A x m g) (v : A.Same B n) (l : x < n) : SlotMax B x m g :=
  ⟨(v l).mp u.bit,fun ⦃_⦄ k => u.high ((v l).mpr k)⟩

theorem ground_peak (p : A.Peak x h 0) (v : p.down.Blank x) : h = ground :=
  le_antisymm (le_of_not_gt fun t => v (p.edge_iff.mpr ⟨Loc.head _ _ _,t⟩)) (ground_le (Table.valid p.bit))

theorem first_code {s : Expr} (r : 0 < len s) (l : len s = 1) :
    SlotMax (code (snoc s r 1)) 1 0 ground := by
  obtain ⟨h,i,p,z⟩ := snoc_down r 0
  have e := p.left
  have a : i = 0 := by omega
  subst i
  have k := ground_peak p (by rw [z];exact snoc_blank r)
  have v : SlotMax (code (snoc s r 1)) (len s) 0 h := ⟨p.bit,fun ⦃_⦄ t => (p.high t).1⟩
  rw [k,l] at v;exact v

theorem second_two (s : SlotMax A 1 0 ground) (p : A.Peak 2 h i) (v : p.down.Blank 2) :
    A.Peak 2 ground 0 := by
  have y := p.left
  have e : i = 0 := by
    by_contra n
    have u : i = 1 := by omega
    subst i;exact v ((p.left_iff (by decide : 0 < 1)).mpr s.bit)
  subst i
  obtain rfl := ground_peak p v;exact p

theorem second_index (o : A.Ordered) (s : SlotMax A 1 0 ground) (p : A.Peak 2 h i)
    (v : p.down ground 0 2) : i = 1 := by
  have t := p.left
  have y : i ≠ 0 := by
    intro e;subst i
    exact (p.edge_iff.mp v).2.not_ge (edge_limit o s p.bit)
  omega

theorem second_three (o : A.Ordered) (s : SlotMax A 1 0 ground) (p : A.Peak 2 h i)
    (v : p.down.Peak 2 ground 0) : A.Peak 2 ground 1 := by
  obtain rfl := second_index o s p v.bit
  have a : h = ground := le_antisymm (le_of_not_gt fun t =>
    (lt_irrefl _ (v.above (p.edge_iff.mpr ⟨Loc.of_bit s.bit,t⟩) (by decide : 0 < 1)))) (ground_le (Table.valid p.bit))
  subst h;exact p

theorem second_four (o : A.Ordered) (s : SlotMax A 1 0 ground) (p : A.Peak 2 h i)
    (v : p.down.Peak 2 ground 1) : Anchors A := by
  have a0 : p.down ground 0 1 := (p.down_same (by decide : 1 < 2)).mpr s.bit
  obtain rfl := second_index o s p (Table.trans a0 v.bit)
  have b := (p.edge_iff.mp v.bit).2
  have t : h ≤ secondRow := le_of_not_gt fun y =>
    first_lt.not_ge (v.high (p.edge_iff.mpr ⟨Loc.head _ _ _,y⟩)).1
  have u : secondRow ≤ h := by
    rcases (Table.loc p.bit).atCol with e|⟨P,n,rfl,w⟩
    · have l := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (Table.lt e))
      rw [l] at e;exact (b.not_ge (s.high e)).elim
    rcases w with rfl|y
    · exact (Nat.eq_zero_or_pos n).elim (fun e => by subst n;exact le_rfl) (fun e => (Addr.tip_right _ _ e).le)
    have l := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (Table.lt y))
    rw [l] at y
    exact (b.not_ge ((Addr.tip_lt _ _ _).le.trans (s.high y))).elim
  obtain rfl := le_antisymm t u
  exact ⟨s,p.bit,fun ⦃_⦄ e => (p.high e).1⟩

theorem three_code {s : Expr} (r : 0 < len s) (l : len s = 2) (s0 : SlotMax (code s) 1 0 ground) :
    Anchors (code (snoc s r 3)) := by
  have a (n : ℕ) : SlotMax (code (snoc s r n)) 1 0 ground := same_max s0 (snoc_pre r n).symm (by omega)
  have z (n : ℕ) : ∃ h i, ∃ p : (code (snoc s r (n+1))).Peak 2 h i, p.down = code (snoc s r n) := by
    rw [← l];exact snoc_down r n
  obtain ⟨g,i,p,e⟩ := z 0
  have b := second_two (a _) p (by rw [e,← l];exact snoc_blank r)
  obtain ⟨h,j,u,f⟩ := z 1
  have c := second_three (code_order _) (a _) u (by rw [f];exact b)
  obtain ⟨_,_,w,m⟩ := z 2
  exact second_four (code_order _) (a _) w (by rw [m];exact c)

theorem relative {s : Expr} (v : s.val.take 3 = [1,2,4]) : Anchors (code s) := by
  let y := OmegaY.Expansion.Dynamics.take s 1
  have e : y.val = [1] := by
    have t := congrArg (List.take 1) v
    rw [List.take_take] at t;exact t
  have l : len y = 1 := by rw [len,e];rfl
  have r : 0 < len y := by omega
  have w : len (snoc y r 1) = 2 := by rw [snoc_len,l]
  have p : 0 < len (snoc y r 1) := by omega
  have a := three_code p w (first_code r l)
  have b : (snoc (snoc y r 1) p 3).val = [1,2,4] ++ [] := by simp [snoc,e]
  have k : s.val = [1,2,4] ++ s.val.drop 3 := by rw [← v,List.take_append_drop]
  exact a.same (code_front b k) (by decide)
end R5Z.Fee
