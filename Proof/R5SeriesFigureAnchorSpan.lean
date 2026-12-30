import R5SeriesFigureAnchorOpen

/-! 从任意正父号单头向右读。两侧各自取到第一个低于入口的符号以前。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Gate
open R5Translator (EqualRank)
open Affine (num num_take)
open BTBMS (Forest)
open R5PointAnchor (bare)
open TBMS.Native (columnCmp)
variable {K j r i n h : ℕ} {p q s t : Data}

def edge (N start : ℕ) (f : ℕ → Bool) := ((List.range N).find? fun i => start ≤ i && f i).getD N

theorem edge_at {m : ℕ} (f : ℕ → Bool) (l : j ≤ m) (v : m < n) (e : f m = true)
    (u : ∀ i, j ≤ i → i < m → f i ≠ true) : edge n j f = m := by
  have a : ((List.range n).find? fun i => j ≤ i && f i) = some m := by
    rw [List.find?_range_eq_some]
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.mem_range]
    refine ⟨⟨l,e⟩,v,?_⟩
    intro i w
    rcases lt_or_ge i j with k|k
    · simp [k.not_ge]
    simp [u i k w]
  rw [edge,a];rfl

theorem edge_all (f : ℕ → Bool) (u : ∀ i, j ≤ i → i < n → f i ≠ true) : edge n j f = n := by
  have a : ((List.range n).find? fun i => j ≤ i && f i) = none := by
    rw [List.find?_eq_none];intro i w
    rcases lt_or_ge i j with k|k
    · simp [k.not_ge]
    simp [u i k (List.mem_range.mp w)]
  rw [edge,a];rfl

def small (x : Forest) (r i : ℕ) : Bool :=
  ((R4Validity.enc x).columns[i]?).any fun c => columnCmp c (.snoc .nil (r+1) .nil) == .lt

def spanY (s : List ℕ) :=
  let j := indexY s + 2
  edge s.length j (fun i => decide (num s i < num s j))

def spanB (x : Forest) :=
  let j := indexB x
  edge x.cols.length j (small x (Digit.parent x j))

def slice (p : Data) : Data := (p.1.take (spanY p.1),Project.cutB p.2 (spanB p.2))

theorem small_iff (p : Data) (r i : ℕ) : small p.2 r i = true ↔
    ∃ c, (cols p)[i]? = some c ∧ columnCmp c (bare (r+1)) = .lt := by
  unfold small;change ((cols p)[i]?).any (fun c => columnCmp c (bare (r+1)) == .lt) = true ↔ _
  cases (cols p)[i]? <;> simp

theorem Window.threshold (a : Window K j r p q) (e : EqualRank p.1 p.2) (g : 0 < r) :
    num p.1 (j+2) = num q.1 (r+2)+1 ∧ Digit.parent p.2 j = r := by
  constructor
  · rw [← num_take _ (Nat.lt_succ_self (j+2)),(a.positive g).1,a.roof.floor_digit,a.roof.digits];omega
  rw [Digit.parent_eq,top,a.single e g];rfl

theorem Window.edges (a : Window K j r p q) (e : EqualRank p.1 p.2) (g : 0 < r) :
    spanY p.1 = edge p.1.length (j+2) (fun i => decide (num p.1 i < num q.1 (r+2)+1)) ∧
    spanB p.2 = edge (width p) j (small p.2 r) := by
  obtain ⟨l,u⟩ := a.indices e
  obtain ⟨d,b⟩ := a.threshold e g
  simp only [spanY,spanB,l,u,d,b,Nest.Floor.wide,and_self]

theorem Occupied.whole (b : Occupied K j r q p) (a : Roof K j r q) (g : 0 < r) :
    spanY p.1 = p.1.length ∧ spanB p.2 = width p := by
  obtain ⟨v,w⟩ := (b.window a g).edges (b.matched a g).rank g
  obtain ⟨x,y⟩ := b.clear a g
  rw [v,w]
  refine ⟨edge_all _ ?_,edge_all _ ?_⟩
  · intro i l h;exact mt of_decide_eq_true (x _ l h).not_gt
  intro i l _ u;obtain ⟨_,h,t⟩ := (small_iff _ _ _).mp u;exact y i l _ h t

theorem Rest.partial_span (v : Rest r h s p) (a : ClearY j h s.1) (b : ClearB j r s.2)
    (l : j+2 ≤ s.1.length) (k : j ≤ Figure.width s) :
    edge p.1.length (j+2) (fun i => decide (num p.1 i < h)) = s.1.length ∧
    edge (Figure.width p) j (small p.2 r) = Figure.width s := by
  refine ⟨edge_at _ l v.word (decide_eq_true v.digit) ?_,edge_at _ k v.width ((small_iff _ _ _).mpr v.col) ?_⟩
  · intro i w t u
    have z := a i w t
    rw [← v.left,num_take _ t] at z
    exact z.not_gt (of_decide_eq_true u)
  intro i w t u
  obtain ⟨_,e,d⟩ := (small_iff _ _ _).mp u
  rw [← List.getElem?_take_of_lt t,v.right] at e
  exact b i w _ e d

theorem Window.dissect (a : Window K j r p q) (e : EqualRank p.1 p.2) (g : 0 < r) :
    Occupied K j r q (slice p) ∧ spanY p.1 = (slice p).1.length ∧ spanB p.2 = width (slice p) ∧
    (slice p = p ∨ Rest r (num q.1 (r+2)+1) (slice p) p) := by
  rcases a.sectional e g with b|⟨s,t,v⟩
  · obtain ⟨l,w⟩ := b.whole a.roof g
    have z : slice p = p := by
      rw [slice,l,w,List.take_length];exact Prod.ext rfl (All.full p le_rfl)
    rw [z];exact ⟨b,l,w,.inl rfl⟩
  obtain ⟨l,w⟩ := a.edges e g
  obtain ⟨x,y⟩ := t.clear a.roof g
  have o := t.window a.roof g
  obtain ⟨v',u⟩ := v.partial_span x y o.long.le (o.width_gt (t.matched a.roof g).rank).le
  rw [v'] at l;rw [u] at w
  have z : slice p = s := by
    rw [slice,l,w,v.left];refine Prod.ext rfl ?_
    apply All.cols_inj (p:=cut p (width s)) (q:=s);rw [cols_cut,v.right]
  rw [z];exact ⟨t,l,w,.inr v⟩

end R5Series.Figure.Gate
