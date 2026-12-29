import R5SeriesSixMatch

/-! 高位末添 7、8、9 的物理祖先表。列号从零起算。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
noncomputable section
variable {K t i : ℕ} {g h : Addr}

def seven (K : ℕ) := high K 7 (by omega)
def eight (K : ℕ) := high K 8 (by omega)
def nine (K : ℕ) := high K 9 (by omega)

theorem six_edges (K : ℕ) (l : 2 ≤ i) :
    board (six K) h i 5 ↔ (h = G ∧ (i = 2 ∨ i = 4)) ∨ (h = bare 2 0 ∧ i = 2) := by
  have p := six_peak K
  have base : (six_peak K).down h i 5 ↔ h = G ∧ (i = 2 ∨ i = 4) := by
    rw [six_down];exact five_edges K l
  constructor
  · intro e
    rcases (p.high e).1.eq_or_lt with v|v
    · exact .inr ⟨v,((p.high e).2 v).antisymm l⟩
    exact .inl (base.mp ((p.right_iff l).mpr ⟨e,v⟩))
  rintro (u|⟨rfl,rfl⟩)
  · exact ((p.right_iff l).mp (base.mpr u)).1
  exact p.bit

section Last
variable (z : 1 ≤ t ∧ t ≤ K+9)

/-- 第 4 列的全部入边。尤其排除了从第 3 列来的边。 -/
theorem high_four_edges : board (high K t z) h i 4 ↔
    (h = G ∧ (i = 0 ∨ i = 2)) ∨ (h = bare 2 0 ∧ i = 2) := by
  rw [high_pre z (show 4 < 5 by decide)]
  have m : 1 ≤ K+1 := by omega
  rcases lt_or_ge i 2 with u|u
  · rw [begin_attach K (Nat.zero_le _) u (by decide : 2 ≤ 4) (by rw [begin_n m];decide)]
    simp [u.ne]
  have p := begin_peak m
  have e := begin_seam (h:=h) m u
  rw [p.right_iff u] at e
  constructor
  · intro b
    rcases (p.high b).1.eq_or_lt with v|v
    · exact .inr ⟨v,((p.high b).2 v).antisymm u⟩
    obtain ⟨rfl,rfl⟩ := e.mp ⟨b,v⟩
    exact .inl ⟨rfl,.inr rfl⟩
  rintro (⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩)
  · omega
  · exact (e.mpr ⟨rfl,rfl⟩).1
  exact p.bit

/-- 第 4 列仅继承两个零次地址，不能由它们再生出嵌套地址。 -/
theorem high_four_loc : Loc (board (high K t z)) 4 h ↔
    h = G ∨ h = bare 2 0 ∨ ∃ k, h = bare 4 k := by
  constructor
  · intro v
    rcases v.atCol with b|⟨P,k,rfl,rfl|b⟩
    · exact ((high_four_edges z).mp b).imp And.left (fun u => .inl u.1)
    · exact .inr (.inr ⟨k,rfl⟩)
    have u := v.valid.2.2
    rcases (high_four_edges z).mp b with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact (Nat.not_lt_zero _ u).elim
  rintro (rfl|rfl|⟨k,rfl⟩)
  · exact Loc.of_bit ((high_four_edges z).mpr (.inl ⟨rfl,.inl rfl⟩))
  · exact Loc.of_bit ((high_four_edges z).mpr (.inr ⟨rfl,rfl⟩))
  exact Loc.head _ _ _

/-- 降一后仍有第 2 列的高边和第 4 列的底边，故峰必在第 4 列。 -/
theorem high_four_root (p : (board (high K t z)).Peak 5 g i)
    (b : p.down (bare 2 0) 2 5) (e : p.down G 4 5) : i = 4 := by
  have u := p.left
  have l : 2 ≤ i := le_of_not_gt fun v =>
    ((p.right_iff (show i ≤ 4 by omega)).mp e).2.ne
      ((high_cross z v (by decide : 2 ≤ 5) p.bit).1.symm)
  by_contra ne
  have f : board (high K t z) g i 4 := by
    by_contra y
    obtain ⟨r,h,a,d,c,_⟩ := code_order (high K t z).val (by decide : 4 < 5)
      (show i < 4 by omega) p.bit y
    rcases (high_four_edges z).mp c with ⟨_,w⟩|⟨_,w⟩ <;> omega
  rcases (high_four_edges z).mp f with ⟨rfl,_⟩|⟨rfl,rfl⟩
  · exact lt_irrefl _ ((p.right_iff (show i ≤ 4 by omega)).mp e).2
  exact lt_irrefl _ ((p.right_iff le_rfl).mp b).2

/-- 第 4 列上方的下一峰。已知降一后的峰即可确定新地址的下截集。 -/
theorem high_four_more (p : (board (high K t z)).Peak 5 g i)
    (q : p.down.Peak 5 h 4) (u : bare 2 0 ≤ h) :
    i = 4 ∧ (∃ k, g = bare 4 k) ∧ ∀ n, bare 4 n < g ↔ bare 4 n ≤ h := by
  have b : p.down (bare 2 0) 2 4 := (p.down_same (by decide : 4 < 5)).mpr
    ((high_four_edges z).mpr (.inr ⟨rfl,rfl⟩))
  have e : p.down G 0 4 := (p.down_same (by decide : 4 < 5)).mpr
    ((high_four_edges z).mpr (.inl ⟨rfl,.inl rfl⟩))
  obtain rfl := high_four_root z p (Table.trans b q.bit u)
    (lower q.bit (Loc.of_bit e) (minG q.bit))
  have v := u.trans_lt (p.edge_iff.mp q.bit).2
  refine ⟨rfl,?_,fun n => ⟨fun a => (q.high (p.edge_iff.mpr ⟨Loc.head _ _ _,a⟩)).1,
    fun a => a.trans_lt (p.edge_iff.mp q.bit).2⟩⟩
  exact (((high_four_loc z).mp (loc p.bit)).resolve_left
    ((minG b).trans_lt v).ne').resolve_left v.ne'

theorem high_four_attach (p : (board (high K t z)).Peak 5 g 4) :
    Attached (board (high K t z)) 0 2 := by
  intro h i j a b c d
  rw [high_size] at d
  rcases lt_or_ge j 5 with v|v
  · exact (high_pre z v).trans (begin_attach K a b c
      (v.trans_eq (begin_n (by omega : 1 ≤ K+1)).symm))
  obtain rfl : j = 5 := by omega
  constructor
  · intro e
    have w := (branch p.bit (show i < 4 by omega) (p.high e).1).mp e
    rcases (high_four_edges z).mp w with ⟨rfl,l⟩|⟨_,l⟩
    · exact ⟨rfl,by omega⟩
    omega
  rintro ⟨rfl,rfl⟩
  exact Table.trans ((high_four_edges z).mpr (.inl ⟨rfl,.inl rfl⟩)) p.bit (minG p.bit)

end Last

theorem seven_peak (K : ℕ) : (board (seven K)).Peak 5 (bare 2 0) 4 := by
  obtain ⟨g,i,p,l⟩ := high_lower (K:=K) (s:=6) (by omega) (by omega)
  change _ = board (six K) at l
  have e : p.down G 4 5 := by rw [l];exact (six_edges K (by decide)).mpr (.inl ⟨rfl,.inr rfl⟩)
  have b : p.down (bare 2 0) 2 5 := by rw [l];exact (six_peak K).bit
  obtain rfl := high_four_root _ p b e
  have v := (p.edge_iff.mp e).2
  rcases ((high_four_loc _).mp (loc p.bit)).resolve_left v.ne' with rfl|⟨k,rfl⟩
  · exact p
  have c : p.down (bare 2 0) 4 5 := p.edge_iff.mpr
    ⟨(high_four_loc _).mpr (.inr (.inl rfl)),Addr.tip_left _ (by decide : 2 < 4) _ _⟩
  rw [l] at c
  exact (Nat.not_le_of_lt (by decide : 2 < 4) (((six_peak K).high c).2 rfl)).elim

theorem eight_peak (K : ℕ) : (board (eight K)).Peak 5 (bare 4 0) 4 := by
  obtain ⟨g,i,p,l⟩ := high_lower (K:=K) (s:=7) (by omega) (by omega)
  have q : p.down.Peak 5 (bare 2 0) 4 := by rw [l];exact seven_peak K
  obtain ⟨rfl,⟨k,rfl⟩,v⟩ := high_four_more _ p q le_rfl
  have e : k = 0 := Nat.eq_zero_of_not_pos fun b =>
    (Addr.tip_left _ (by decide : 2 < 4) _ _).not_ge ((v 0).mp (bare_mono _ b))
  subst k;exact p

theorem nine_peak (K : ℕ) : (board (nine K)).Peak 5 (bare 4 1) 4 := by
  obtain ⟨g,i,p,l⟩ := high_lower (K:=K) (s:=8) (by omega) (by omega)
  have q : p.down.Peak 5 (bare 4 0) 4 := by rw [l];exact eight_peak K
  obtain ⟨rfl,⟨k,rfl⟩,v⟩ := high_four_more _ p q (Addr.tip_left _ (by decide : 2 < 4) _ _).le
  have a := (bare_mono _).lt_iff_lt.mp ((v 0).mpr le_rfl)
  have b : ¬ 1 < k := fun b => (bare_mono _ (by decide : 0 < 1)).not_ge ((v 1).mp (bare_mono _ b))
  obtain rfl : k = 1 := by omega
  exact p

theorem seven_down (K : ℕ) : (seven_peak K).down = board (six K) := by
  obtain ⟨g,i,p,v⟩ := high_lower (K:=K) (s:=6) (by omega) (by omega)
  obtain ⟨rfl,rfl⟩ := p.unique (seven_peak K)
  exact v

theorem eight_down (K : ℕ) : (eight_peak K).down = board (seven K) := by
  obtain ⟨g,i,p,v⟩ := high_lower (K:=K) (s:=7) (by omega) (by omega)
  obtain ⟨rfl,rfl⟩ := p.unique (eight_peak K)
  exact v

theorem nine_down (K : ℕ) : (nine_peak K).down = board (eight K) := by
  obtain ⟨g,i,p,v⟩ := high_lower (K:=K) (s:=8) (by omega) (by omega)
  obtain ⟨rfl,rfl⟩ := p.unique (nine_peak K)
  exact v

theorem seven_attach (K : ℕ) : Attached (board (seven K)) 0 2 :=
  high_four_attach _ (seven_peak K)

theorem eight_attach (K : ℕ) : Attached (board (eight K)) 0 2 :=
  high_four_attach _ (eight_peak K)

theorem nine_attach (K : ℕ) : Attached (board (nine K)) 0 2 :=
  high_four_attach _ (nine_peak K)

/-- 降一在根左侧完整保留第 4 列的过去。 -/
theorem high_four_left {z : 1 ≤ t ∧ t ≤ K+9} (p : (board (high K t z)).Peak 5 g 4)
    (l : i < 4) : p.down h i 5 ↔
    (h = G ∧ (i = 0 ∨ i = 2)) ∨ (h = bare 2 0 ∧ i = 2) :=
  (p.left_iff l).trans (high_four_edges z)

/-- 对这三种峰，降一恰好删除一条峰边。 -/
theorem high_four_split {z : 1 ≤ t ∧ t ≤ K+9} (p : (board (high K t z)).Peak 5 g 4)
    (u : bare 2 0 ≤ g) : board (high K t z) h i 5 ↔ p.down h i 5 ∨ (h = g ∧ i = 4) := by
  rcases lt_or_ge i 4 with l|l
  · rw [or_iff_left (fun w => l.ne w.2),p.left_iff l]
    refine ⟨fun b => (branch p.bit l (p.high b).1).mp b,fun b => ?_⟩
    exact Table.trans b p.bit (((begin_peak (by omega : 1 ≤ K+1)).high
      ((high_pre z (by decide : 4 < 5)).mp b)).1.trans u)
  rw [p.right_iff l]
  constructor
  · intro b
    rcases (p.high b).1.eq_or_lt with e|e
    · exact .inr ⟨e,((p.high b).2 e).antisymm l⟩
    exact .inl ⟨b,e⟩
  rintro (⟨b,_⟩|⟨rfl,rfl⟩)
  · exact b
  exact p.bit

theorem seven_edges (K : ℕ) (l : 2 ≤ i) : board (seven K) h i 5 ↔
    (h = G ∨ h = bare 2 0) ∧ (i = 2 ∨ i = 4) := by
  refine (high_four_split (seven_peak K) le_rfl).trans ?_
  change ((seven_peak K).down h i 5 ∨ _) ↔ _
  rw [seven_down,six_edges K l]
  tauto

theorem eight_edges (K : ℕ) (l : 2 ≤ i) : board (eight K) h i 5 ↔
    ((h = G ∨ h = bare 2 0) ∧ (i = 2 ∨ i = 4)) ∨ (h = bare 4 0 ∧ i = 4) := by
  refine (high_four_split (eight_peak K) (Addr.tip_left _ (by decide : 2 < 4) _ _).le).trans ?_
  change ((eight_peak K).down h i 5 ∨ _) ↔ _
  rw [eight_down,seven_edges K l]

theorem nine_edges (K : ℕ) (l : 2 ≤ i) : board (nine K) h i 5 ↔
    ((h = G ∨ h = bare 2 0) ∧ (i = 2 ∨ i = 4)) ∨
      ((h = bare 4 0 ∨ h = bare 4 1) ∧ i = 4) := by
  refine (high_four_split (nine_peak K) (Addr.tip_left _ (by decide : 2 < 4) _ _).le).trans ?_
  change ((nine_peak K).down h i 5 ∨ _) ↔ _
  rw [nine_down,eight_edges K l]
  tauto

/-- 以下三式把降一后的可复制部分限制在根及其右侧。 -/
theorem seven_seam (K : ℕ) (l : 4 ≤ i) : (seven_peak K).down h i 5 ↔ h = G ∧ i = 4 := by
  rw [seven_down,six_edges K (by omega)]
  simp [show i ≠ 2 by omega]

theorem eight_seam (K : ℕ) (l : 4 ≤ i) : (eight_peak K).down h i 5 ↔
    (h = G ∨ h = bare 2 0) ∧ i = 4 := by
  rw [eight_down,seven_edges K (by omega)]
  simp [show i ≠ 2 by omega]

theorem nine_seam (K : ℕ) (l : 4 ≤ i) : (nine_peak K).down h i 5 ↔
    (h = G ∨ h = bare 2 0 ∨ h = bare 4 0) ∧ i = 4 := by
  rw [nine_down,eight_edges K (by omega)]
  simp only [show i ≠ 2 by omega,false_or]
  tauto

end
end R5Series
