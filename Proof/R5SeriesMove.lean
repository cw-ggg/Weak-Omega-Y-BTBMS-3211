import R5SeriesCut

/-! 只保留活动段内的边。允许段向前缀引用最低地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {d e x a n m i j k b r : ℕ} {h g : Addr}

abbrev G := bare 0 0

theorem minG (v : A h i j) : G ≤ h := by
  obtain ⟨t,_,z⟩ := (loc v).first
  cases t with
  | zero => exact z
  | succ t => exact (Addr.tip_left _ (Nat.succ_pos t) _ _).le.trans z

theorem slots_range (l : a < x) (u : a ≤ j) (v : j < border x a n) :
    ∃ r k, a ≤ r ∧ r < x ∧ k ≤ n ∧ j = r + k*(x-a) := by
  induction n with
  | zero => simp [border] at v; exact ⟨j,0,u,v,le_rfl,by simp⟩
  | succ n ih =>
    rcases lt_or_ge j (border x a n) with z|z
    · obtain ⟨r,k,b,f,t,y⟩ := ih z
      exact ⟨r,k,b,f,t.trans (Nat.le_succ _),y⟩
    rw [border_succ l] at z
    unfold border at v
    exact ⟨j-(n+1)*(x-a),n+1,by omega,by omega,le_rfl,by omega⟩

theorem inherited (p : A.Peak x h a) (u : d ≤ a) (y : d ≤ j) (t : j < border x a n) :
    ∃ r, d ≤ r ∧ r < x ∧ ∀ {g i}, i < d → (term p n g i j ↔ A g i r) := by
  rcases lt_or_ge j a with f|f
  · exact ⟨j,y,f.trans p.left,fun _ => term_pre p n (f.trans p.left)⟩
  obtain ⟨r,k,l,b,v,rfl⟩ := slots_range p.left f t
  refine ⟨r,u.trans l,b,?_⟩
  intro g i z
  rw [term,take_bit,and_iff_right t,((tiles p n).block k v).late (Nat.lt_succ_of_lt b) l
    (z.trans_le u)]
  exact p.down_same b

/-- 从 d 开始的列向前只能用 G。若 e 为 0 则前缀保持空。 -/
def Cross (A : Table) (d e : ℕ) :=
  ∀ ⦃h i j⦄, i < d → d ≤ j → A h i j → h = G ∧ 0 < e

theorem cross_zero (A : Table) (e : ℕ) : Cross A 0 e := fun ⦃_ _ _⦄ t => (Nat.not_lt_zero _ t).elim

namespace Cross

theorem take (c : Cross A d e) (n : ℕ) : Cross (A.take n) d e :=
  fun ⦃_ _ _⦄ t v q => c t v (take_bit.mp q).2

theorem down (c : Cross A d e) (p : A.Peak x h a) (l : d ≤ a) : Cross p.down d e := by
  intro g i j b v u
  rcases (Nat.le_of_lt_succ (bound u)).eq_or_lt with rfl|t
  · exact c b l ((p.left_iff (b.trans_le l)).mp u)
  exact c b v ((p.down_same t).mp u)

theorem next (c : Cross A d e) (p : A.Peak x h a) (l : d ≤ a) (n : ℕ) : Cross (term p n) d e := by
  intro g i j b v u
  obtain ⟨r,y,_,z⟩ := inherited p l v ((bound u).trans_eq (term_n p n))
  exact c b y ((z b).mp u)

theorem active (c : Cross A d e) (p : A.Peak x h a) (s : d ≤ i) (v : A g i x) : d ≤ a := by
  by_contra! m
  obtain ⟨rfl,_⟩ := c m (s.trans (lt v).le) p.bit
  exact (p.above v (m.trans_le s)).not_ge (minG v)

theorem mapEq (c : Cross A d e) {f t : ℕ → ℕ} (z : 0 < d → 0 < e → f 0 = t 0)
    (l : ∀ i, d ≤ i → f i = t i) (s : d ≤ i) (v : A h i j) : h.map f = h.map t := by
  induction h generalizing i j with
  | sky => rfl
  | tip P q k ih =>
    rcases lt_or_ge q d with u|u
    · obtain ⟨eq,b⟩ := c u (s.trans (lt v).le) (root v)
      rw [eq]
      exact congrArg (fun r => bare r 0) (z (by omega) b)
    rw [Addr.map_tip,Addr.map_tip,l _ u]
    rcases (loc v).prefix with rfl|b
    · rfl
    by_cases low : P.q < d
    · have eq := (c low u b).1
      have s := (valid v).2.2
      rw [eq] at s
      exact (Nat.not_lt_zero k s).elim
    rw [ih (le_of_not_gt low) b]

end Cross

def mv (d e i : ℕ) := if i < d then 0 else i-d+e

theorem at_mv (d e : ℕ) : mv d e d = e := by simp [mv]

theorem mv_inc (s : d ≤ i) : mv d e i < mv d e j ↔ i < j := by unfold mv; split_ifs <;> omega

theorem mv_ge (s : d ≤ i) : e ≤ mv d e i := by unfold mv; split <;> omega

theorem mv_add (s : d ≤ i) (r : ℕ) : mv d e (i+r) = mv d e i + r := by
  unfold mv; split_ifs <;> omega

theorem mv_cancel (s : d ≤ i) : mv e d (mv d e i) = i := by unfold mv; split_ifs <;> omega

theorem mv_push (s : d ≤ i) (l : d ≤ a) (r : ℕ) :
    mv d e (push a r i) = push (mv d e a) r (mv d e i) := by
  unfold mv push; split_ifs <;> omega

theorem common_map (c : Cross A d e) (s : d ≤ i) (v : A h i j) :
    (h.map (mv d e)).map (push e d) = h.map (push d e) := by
  rw [Addr.map_map]
  apply c.mapEq _ _ s v
  · intro l m; simp [mv,push,l,m]
  intro k t
  dsimp [Function.comp]
  rw [push_right (mv_ge t),push_right t]
  unfold mv; split <;> omega

theorem mv_lt (c : Cross A d e) (s : d ≤ i) (v : A h i j) (l : d ≤ a) (u : A g a x) :
    h.map (mv d e) < g.map (mv d e) ↔ h < g := by
  rw [← (shiftMono e d).lt_iff_lt,common_map c s v,common_map c l u,(shiftMono d e).lt_iff_lt]

theorem back_addr (c : Cross A d e) (s : d ≤ i) (v : A h i j) :
    (h.map (mv d e)).map (mv e d) = h := by
  rw [Addr.map_map]
  exact (c.mapEq (t:=id) (by intro l m; simp [mv,l,m]) (fun _ t => mv_cancel t) s v).trans (Addr.map_id _)

end
end R5Series
