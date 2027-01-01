import R5ZOYIssuer

/-! §9.3 直接在拟插入的两段原生词上执行记录判据。 -/
namespace R5Z.OY
open OmegaY.Normalization.Scale
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
variable {A B C : Table} {n m i j a d q : ℕ} {f g : ℕ → ℕ}
  {U : Column} {h H : Addr} {s t : Expr}

theorem Retain.below (r : Retain A B f n) (l : j < n) :
    B.BelowCol (f i) (f j) ↔ A.BelowCol i j := by
  constructor
  · rintro ⟨b,y⟩
    obtain ⟨k,u,z,e,_⟩ := r.only l y
    obtain rfl := r.strict.injective e
    exact ⟨u,z⟩
  rintro ⟨u,z⟩
  exact ⟨_,r.carry l z⟩

theorem Retain.comp (r : Retain A B f n) (u : Retain B C g m)
    (l : ∀ j, j < n → f j < m) : Retain A C (g ∘ f) n := by
  refine ⟨u.strict.comp r.strict,?_,?_⟩
  · intro j b i y w
    rw [← Addr.map_map]
    exact u.carry (l j y) (r.carry y w)
  intro j b i y w
  obtain ⟨k,t,v,rfl,rfl⟩ := u.only (l j y) w
  obtain ⟨p,z,v',rfl,rfl⟩ := r.only y v
  exact ⟨p,z,v',rfl,Addr.map_map _ _ _⟩

/-- 复用判据的否定。`reuse` 只表示同根、同价且 full 的额外核验。 -/
def Need (U : Column) (i : ℕ) (h : Addr) (q : ℕ) (H : Addr) (reuse : Prop) : Prop :=
  i < q ∨ i = q ∧ (h < H ∨ h = H ∧ ¬ More U i ∧ ¬ reuse)

theorem need_iff {w : 0 < len s} {reuse : Prop}
    (t : col (code (snoc s w m)) (len s) = single (code s) q H)
    (p : Loc (code s) q H) (l : q < len s)
    (r : First (col (code (snoc s w n)) (len s)) i h) :
    Need (col (code (snoc s w n)) (len s)) i h q H reuse ↔
      ¬ (m < n ∨ n = m ∧ reuse) := by
  obtain ⟨u,v⟩ := critical_compare t p l r
  have e : ¬ (m < n ∨ n = m ∧ reuse) ↔ n ≤ m ∧ ¬ (m ≤ n ∧ reuse) := by
    by_cases z : reuse <;> simp [z]
  rw [e,u,v]
  constructor
  · rintro (z|⟨rfl,z|⟨rfl,b,k⟩⟩)
    · exact ⟨.inl z,fun t => t.1.elim z.not_gt (fun w => z.ne w.1.symm)⟩
    · exact ⟨.inr ⟨rfl,.inl z⟩,fun t => t.1.elim (lt_irrefl _) (fun w => z.not_ge w.2)⟩
    · exact ⟨.inr ⟨rfl,.inr ⟨rfl,b⟩⟩,fun t => k t.2⟩
  rintro ⟨z|⟨rfl,z|⟨rfl,b⟩⟩,k⟩
  · exact .inl z
  · exact .inr ⟨rfl,.inl z⟩
  exact .inr ⟨rfl,.inr ⟨rfl,b,fun t => k ⟨.inr ⟨rfl,le_rfl⟩,t⟩⟩⟩

/-- 在 `Need` 成立的缝实际插入，承接者的每条旧记录仍指同一旧号。 -/
theorem insert_at_signal {reuse : Prop} (l : a < len s) (w : len t = a+d)
    (pre : (code t).Same (code s) a) (p : Loc (code s) q H) (y : q < a)
    (root : col (code t) a = single (code t) q H)
    (tree : ∀ j, a < j → j < a+d → (code t).BelowCol a j)
    (first : First (col (code s) a) i h) (need : Need (col (code s) a) i h q H reuse) :
    ∃ u : Expr, u.val = t.val ++ s.val.drop a ∧ Retain (code s) (code u) (push a d) (len s) ∧
      (∀ r b, RecAt (col (code u) (a+d)) b r ↔ RecAt (col (code s) a) b r) := by
  have z : single (code t) q H = single (code s) q H :=
    column_eq fun _ _ => and_congr_left fun _ => Table.Foot.same pre y
  have cmp : Dom (col (code s) a) (col (code t) a) a := by
    rw [root,z,dom_single ((code s).fits a) first p y]
    exact need.imp_right fun v => ⟨v.1,v.2.imp_right fun e => ⟨e.1,e.2.1⟩⟩
  obtain ⟨u,v,r⟩ := insert_word ((Nat.zero_le q).trans_lt y) l w pre cmp tree
  refine ⟨u,v,r,?_⟩
  intro j b
  rw [← push_at,r.records l]
  constructor
  · rintro ⟨k,c,t,rfl,rfl⟩
    have e := Table.lt t.bit
    rw [push_left e,map_left (Table.valid t.bit) ((Table.size t.bit).trans e)]
    exact t
  intro t
  have e := Table.lt t.bit
  exact ⟨j,b,t,(push_left e).symm,(map_left (Table.valid t.bit) ((Table.size t.bit).trans e)).symm⟩

end R5Z.OY
