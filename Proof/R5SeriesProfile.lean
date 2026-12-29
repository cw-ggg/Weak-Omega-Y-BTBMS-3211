import R5SeriesLinesMove

/-! 弱侧较小时核对其每一行的直接父，普通侧较小时只要求弱侧的该行可达。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series.Rows
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OneY.Normalization (push)
open Grid (Roll)
open Layer (Points)
open TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
noncomputable section

abbrev Family := ℕ → ℕ × ℕ

def Rel {α : Type*} [LE α] (d : Bool) (x y : α) : Prop := if d then x ≤ y else y ≤ x

structure Mark (δ : Bool) (A : Table) (x n : ℕ) (f : ℕ → ℕ) (m : ℕ) (u : Family) : Prop where
  lines : Lines A x n f
  double : 2 ≤ m
  width : Rel δ n m
  reaches : ∀ {i}, i < n → i < m → A (Row (f i)) (u i).1 x
  nearest : δ = true → ∀ {i k}, i < n → i < m → A (Row (f i)) k x → k ≤ (u i).1

def PointsTo (P : Points) (m : ℕ) (u : Family) := ∀ ⦃i⦄, i < m → P (u i).1 (u i).2

def shift (a d b t : ℕ) (u : Family) : Family := fun i => (push a d (u i).1,bump b t (u i).2)

def join (u v : Family) (j : ℕ) : Family := fun i => if i < j then u i else v i

variable {A B : Table} {e r x n a i j k d m o b t : ℕ} {h g : Addr} {f l : ℕ → ℕ}
  {u v : Family} {δ : Bool} {P : Points}

namespace Mark

theorem same (s : Mark δ A x n f m u) (q : ∀ {h i}, A h i x ↔ B h i x) : Mark δ B x n f m u :=
  ⟨s.lines.same q,s.double,s.width,fun b l => q.mp (s.reaches b l),fun e {_ _} b l v => s.nearest e b l (q.mpr v)⟩

theorem move (q : Mark δ A e n f m u) (s : Roll A B a d) (c : Clean B a d) (g : a < e) (b t : ℕ) :
    Mark δ B (e+d) n (push a d ∘ f) m (shift a d b t u) := by
  have w := bound q.lines.start.1
  refine ⟨q.lines.move s c g,q.double,q.width,?_,?_⟩
  · intro i l h
    have v := s.move.carry w (q.reaches l h)
    rw [push_right g.le] at v;exact v
  intro eq i k h z v
  obtain ⟨r,m,y,p,d'⟩ := s.back g w v
  obtain ⟨i',hi,rfl⟩ := q.lines.cover y
  have x : (Row (f i)).map (push a d) ≤ (Row (f i')).map (push a d) := d'
  have l : i ≤ i' := q.lines.prior h hi (inc.le_iff_le.mp ((Addr.strict s.move.strict).le_iff_le.mp x))
  have a' := q.lines.mono l hi
  have g' := Table.le y
  have edge := Table.lower y ((localize (g:=Row (f i)) y (show f i ≤ r from a'.trans g') (inc.monotone a')).mpr (q.lines.active h))
    (inc.monotone a')
  exact p.cap.trans (s.move.strict.monotone (q.nearest eq h z edge))

theorem reduce (q : Mark δ A x (j+1) f (j+1) u) (p : A.Peak x (Row (f j)) (u j).1)
    (s : Mark δ A (u j).1 n l m v) :
    Mark δ p.down x n l (max j m) (join u v j) := by
  have h := Nat.lt_succ_self j
  obtain ⟨y,eq⟩ := q.lines.init p h s.lines
  refine ⟨q.lines.lowerAt p h s.lines, s.double.trans (le_max_right _ _),?_,?_,?_⟩
  · have d := s.width
    cases δ <;> simp [Rel] at d ⊢ <;> omega
  · intro i b c
    unfold join;split
    · next k => rw [← eq i k,p.lower_iff (inc (q.lines.sorted k h))];exact q.reaches (k.trans h) (k.trans h)
    have e := s.reaches b (by omega)
    exact (p.left_iff (lt e)).mpr e
  intro e i k b c z
  unfold join;split
  · next g => rw [← eq i g,p.lower_iff (inc (q.lines.sorted g h))] at z;exact q.nearest e (g.trans h) (g.trans h) z
  have w : k < (u j).1 := by
    by_contra! y'
    obtain ⟨a',d⟩ := (p.right_iff y').mp z
    obtain ⟨k',c',f'⟩ := q.lines.cover a'
    have i' : k' < j := lt_of_not_ge fun z => d.not_ge ((inc.monotone (q.lines.mono z c')).trans_eq f'.symm)
    have w' := (inc.injective f').trans (eq _ i')
    exact (s.lines.sorted (show k' < i by omega) b).ne w'.symm
  exact s.nearest e b (by omega) ((p.left_iff w).mp z)

end Mark
end
end R5Series.Rows
