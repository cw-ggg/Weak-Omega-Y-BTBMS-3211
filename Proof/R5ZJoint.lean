import R5ZPrefix
/-! §§11.4–11.5 的同步证明。全体已经配对的自返头和其间的实头分开。
两个候选尚未核准时，只使用已给定森林的首差。 -/
set_option autoImplicit false
namespace R5Z.Joint
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]

/-- 若本侧用尽，自然涵盖全部实头。 -/
def Inner (D : Side X) (old : X → Prop) (u : X) :=
  D.real u ∧ ∀ t, D.legal t → ¬ old t → u < t

/-- 只需在单侧对候选作升层的反向比较。
`step` 对尚未小于候选的非自返实头，给出仍未小于候选的下一首头。
`checks` 列出最后待验的入口，允许直接小于候选的空头。 -/
structure Trial (D : Side X) (old : X → Prop) (z : X) : Prop where
  step : ∀ u, Inner D old u → ¬ old u → ¬ u < z →
    ∃ v, Inner D old v ∧ D.cost v < D.cost u ∧ ¬ v < z
  checks : ∃ need : X → Prop, (∀ u, need u → Inner D old u ∨ u < z) ∧
    ((∀ u, need u → u < z) → D.legal z)

theorem Trial.admitCandidate {D : Side X} {old : X → Prop} {z : X} (b : Trial D old z)
    (h : ∀ v, old v → v < z) : D.legal z := by
  have all : ∀ n u, D.cost u < n → Inner D old u → u < z := by
    intro n
    induction n with
    | zero => intro u r;omega
    | succ n ih =>
      intro u r a
      by_contra bad
      have no : ¬ old u := fun w => bad (h u w)
      obtain ⟨v,p,t,l⟩ := b.step u a no bad
      exact l (ih v (by omega) p)
  obtain ⟨_,src,finish⟩ := b.checks
  exact finish fun u r => (src u r).elim (all _ _ (Nat.lt_succ_self _)) id

def Ready (D : Side X) (old : X → Prop) (x : X) := old x ∨ Fresh D old x

/-- 在同一批较小调用上验证的局部命题。`compare` 仅比较一对实际来源的森林，
至少一枚为本轮首个未配头。没有预设输出合法、已换侧、可反求或全域严格保序。 -/
structure Local (S : System X Y) (P : Graph X Y) : Prop where
  forward : ∀ {x v}, Fresh S.A (left P) x → S.forward.Runs x v → Trial S.B (right P) v
  backward : ∀ {y u}, Fresh S.B (right P) y → S.backward.Runs y u → Trial S.A (left P) u
  compare : ∀ {x v y u}, Ready S.A (left P) x → Ready S.B (right P) y →
    (Fresh S.A (left P) x ∨ Fresh S.B (right P) y) →
    S.forward.Runs x v → S.backward.Runs y u → ((u < x ↔ y < v) ∧ (x < u ↔ v < y))
  add : ∀ {x y}, Fresh S.A (left P) x → Fresh S.B (right P) y →
    S.forward.Runs x y → S.backward.Runs y x → Extends S P x y

structure Laws (S : System X Y) : Prop where
  smallA : Descends S.A S.forward
  smallB : Descends S.B S.backward
  step : ∀ {P}, Segment S P → Local S P

variable {S : System X Y} {P : Graph X Y} {x u : X} {y v : Y}

/-- 推出实际候选的许可，并排除另一侧已用尽的情形。 -/
theorem nextB (p : Segment S P) (c : Local S P) (a : Fresh S.A (left P) x)
    (f : S.forward.Runs x v) : S.B.legal v ∧ ¬ right P v := by
  have b : ∀ y, right P y → y < v := by
    rintro y ⟨t,r⟩
    exact (c.compare (.inr a) (.inl ⟨_,r⟩) (.inl a) f (p.realized r).g).1.mp (a.ltA p r)
  exact ⟨(c.forward a f).admitCandidate b,fun w => lt_irrefl _ (b _ w)⟩

theorem nextA (p : Segment S P) (c : Local S P) (b : Fresh S.B (right P) y)
    (g : S.backward.Runs y u) : S.A.legal u ∧ ¬ left P u := by
  have a : ∀ x, left P x → x < u := by
    rintro x ⟨t,r⟩
    exact (c.compare (.inl ⟨_,r⟩) (.inr b) (.inr b) (p.realized r).f g).2.mpr (b.ltB p r)
  exact ⟨(c.backward b g).admitCandidate a,fun w => lt_irrefl _ (a _ w)⟩

/-- (11.9) 的两个严格方向都会与相应的首个未配项冲突。 -/
theorem meet (p : Segment S P) (c : Local S P) (a : Fresh S.A (left P) x)
    (b : Fresh S.B (right P) y) (f : S.forward.Runs x v) (g : S.backward.Runs y u) :
    v = y ∧ u = x := by
  obtain ⟨av,rv⟩ := nextB p c a f
  obtain ⟨bu,lu⟩ := nextA p c b g
  have hx : ¬ u < x := fun l => lu (a.previous _ bu l)
  have hy : ¬ v < y := fun l => rv (b.previous _ av l)
  obtain ⟨e,d⟩ := c.compare (.inr a) (.inr b) (.inl a) f g
  exact ⟨le_antisymm (le_of_not_gt (mt e.mpr hx)) (le_of_not_gt hy),
    le_antisymm (le_of_not_gt (mt d.mp hy)) (le_of_not_gt hx)⟩

theorem no_frontier (w : Laws S) (a : Fresh S.A (left (paired S)) x) : False := by
  have p := maximal S
  have c := w.step p
  obtain ⟨v,f⟩ := terminates w.smallA a.valid
  obtain ⟨av,rv⟩ := nextB p c a f
  obtain ⟨y,b⟩ := fresh_of_missing av rv
  obtain ⟨u,g⟩ := terminates w.smallB b.valid
  obtain ⟨rfl,rfl⟩ := meet p c a b f g
  have ext := p.push a b f g (c.add a b f g)
  exact a.new ⟨_,_,ext,.inr ⟨rfl,rfl⟩⟩

theorem full_left (w : Laws S) (a : S.A.legal x) : left (paired S) x := by
  by_contra bad
  obtain ⟨_,b⟩ := fresh_of_missing a bad
  exact no_frontier w b

theorem full_right (w : Laws S) (a : S.B.legal y) : right (paired S) y := by
  by_contra bad
  obtain ⟨t,b⟩ := fresh_of_missing a bad
  obtain ⟨u,g⟩ := terminates w.smallB b.valid
  obtain ⟨k,v⟩ := nextA (maximal S) (w.step (maximal S)) b g
  exact v (full_left w k)

theorem on_left (w : Laws S) (a : S.A.legal x) (f : S.forward.Runs x y) : paired S x y := by
  obtain ⟨_,e⟩ := full_left w a
  obtain rfl := S.forward.unique f ((maximal S).realized e).f
  exact e

theorem on_right (w : Laws S) (b : S.B.legal y) (g : S.backward.Runs y x) : paired S x y := by
  obtain ⟨_,e⟩ := full_right w b
  obtain rfl := S.backward.unique g ((maximal S).realized e).g
  exact e

theorem inverse (w : Laws S) :
    S.A.legal x ∧ S.forward.Runs x y ↔ S.B.legal y ∧ S.backward.Runs y x := by
  constructor
  · rintro ⟨a,f⟩
    have p := (maximal S).realized (on_left w a f)
    exact ⟨p.b,p.g⟩
  rintro ⟨b,g⟩
  have p := (maximal S).realized (on_right w b g)
  exact ⟨p.a,p.f⟩

theorem ordered (w : Laws S) (a : S.A.legal x) (b : S.A.legal u)
    (f : S.forward.Runs x y) (g : S.forward.Runs u v) :
    (x < u ↔ y < v) ∧ S.tag x y ∧ S.align x y u v := by
  have p := on_left w a f
  have q := on_left w b g
  exact ⟨(maximal S).order p q,((maximal S).realized p).tag,(maximal S).compatible p q⟩

end R5Z.Joint
