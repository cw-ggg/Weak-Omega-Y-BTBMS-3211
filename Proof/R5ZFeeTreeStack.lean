import R5ZFeeTreeDepth
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
open R5Series.Figure.Affine (num)
open R5Z.Letter.SupportY
noncomputable section
open Classical
variable {A B : Table} {q f m i j u v k : ℕ} {h g H : Addr} {σ : Atlas}
variable {x y d n : ℕ}


def levels (A : Table) (i : ℕ) := (parents A i).map (depth A)

theorem ancestor (h : x ∈ parents A i) : A.BelowCol x i := by
  rw [←rows_parents,List.mem_map] at h
  obtain ⟨⟨a,b⟩,k,rfl⟩ := h
  exact ⟨_,(mem_rows.mp k).1⟩

theorem level_move (r : Retain A B (push x d) n) (l : i < n) : levels B (push x d i) = levels A i := by
  rw [levels,levels,parent_move r l,List.map_map]
  exact List.map_congr_left fun j t => depth_move r ((ancestor t).left.trans l)

theorem level_lt (o : A.Ordered) (e : A.Same B i) (h : parents A i < parents B i) : levels A i < levels B i := by
  have rise ⦃x y⦄ (p : x ∈ parents A i) (r : y ∈ parents B i) (l : x < y) : depth A x < depth B y := by
    have a := ancestor p
    have b := ancestor r
    rw [←depth_same e b.left]
    have k := interval o (.inr a) l b.left.le
    exact depth_lt k
  have keep (x) (p : x ∈ parents A i) : depth A x = depth B x := depth_same e (ancestor p).left
  suffices ∀ X Y : List ℕ, X ⊆ parents A i → Y ⊆ parents B i → X < Y → X.map (depth A) < Y.map (depth B) from
    this _ _ (by simp) (by simp) h
  intro X Y a b u
  induction u with
  | nil => exact .nil
  | rel z => exact .rel (rise (a List.mem_cons_self) (b List.mem_cons_self) z)
  | @cons x X Y _ ih =>
    rw [List.map_cons,List.map_cons,keep _ (a List.mem_cons_self)]
    exact .cons (ih (fun _ v => a (List.mem_cons_of_mem _ v)) (fun _ v => b (List.mem_cons_of_mem _ v)))

theorem over_level (o : A.Ordered) (e : col A x = col A (x+d)) (h : A.Over x d i) :
    (∀ j, x ≤ j → j < i → levels A j = levels A (j+d)) ∧ levels A i < levels A (i+d) := by
  obtain ⟨C,k',p',t⟩ := h.failed
  have l := h.start
  obtain ⟨B,m⟩ := move_last h.prior l
  have k := m.slide
  have p := m.pre
  have eq := slide_same k k' l.le ((p.trans p'.symm).restrict (by omega))
  have g : OY.Exit B x d := fun ⦃_ _⦄ a b => vacant e a ((p (by omega : x+d < i+d)).mp b)
  have r := retain_of_exit k g
  refine ⟨fun j a b => ?_,?_⟩
  · have y := level_move (retain_of_exit h.prior (vacant e)) b
    rw [push_right a] at y;exact y.symm
  have y := level_move r (Nat.lt_succ_self _)
  rw [push_right l.le] at y
  rw [←y]
  exact level_lt (m.ordered o o) p (parents_lt p (eq.symm.short t))

variable {α : Type} [LinearOrder α] {K : ℕ → α}

def tape (A : Table) (K : ℕ → α) (x : ℕ) := (List.range' x (endpoint A x - x)).map K

omit [LinearOrder α] in
theorem tape_at (u : j < (tape A K x).length) : (tape A K x)[j] = K (x+j) := by
  simp [tape]

def Reflects (A : Table) (K : ℕ → α) := ∀ ⦃i j⦄, 3 ≤ i → i < A.n → 3 ≤ j → j < A.n →
  (levels A i = levels A j → K i = K j) ∧ (levels A i < levels A j → K i < K j)

theorem tape_grows (o : A.Ordered) (z : 3 ≤ x) (e : col A x = col A (x+d))
    (b : A.BelowCol (x+d) (i+d)) (h : A.Over x d i) (r : Reflects A K) : tape A K x < tape A K (x+d) := by
  have l := h.bound_end
  have a := h.start
  have y := ((block o (over_root h).2).span _).mp b
  obtain ⟨p,t⟩ := over_level o e h
  have m (x : ℕ) : (tape A K x).length = endpoint A x-x := by simp [tape]
  have m0 := m x
  have m1 := m (x+d)
  have j0 (k : ℕ) (u : k < (tape A K x).length) (v : x+k < i) :
      (tape A K x)[k] = (tape A K (x+d))[k]'(by omega) := by
    rw [tape_at,tape_at,show x+d+k=x+k+d by omega]
    exact (r (by omega) (by omega) (by omega) (by omega)).1 (p _ (by omega) v)
  rw [List.lt_iff_exists]
  by_cases u : i < endpoint A x
  · refine .inr ⟨i-x,by omega,by omega,fun k h => j0 k (by omega) (by omega),?_⟩
    rw [tape_at,tape_at,show x+(i-x)=i by omega,show x+d+(i-x)=i+d by omega]
    exact (r (by omega) (by omega) (by omega) l).2 t
  refine .inl ⟨?_,by omega⟩
  apply List.ext_getElem (by rw [List.length_take];omega)
  intro k t _
  rw [List.getElem_take];exact j0 k t (by omega)

def Siblings (A : Table) (K : ℕ → α) := ∀ ⦃x y m⦄, 2 ≤ m → Direct A m x → Direct A m y →
    endpoint A x = y → tape A K y ≤ tape A K x

theorem stacked (o : A.Ordered) (root : ∀ i, 2 < i → i < A.n → A.BelowCol 2 i)
    (r : Reflects A K) (a : Siblings A K) : TreeOrder A := by
  obtain ⟨s,rfl⟩ := o.represent
  apply criterion.mpr
  intro x z l y b h
  have e := at_stop l b h
  have n := b.trans_eq (code_n _).symm
  have t := (inside l).1
  have l0 : 2 < x := by
    by_contra! p
    obtain rfl : x = 2 := by omega
    obtain ⟨g,v⟩ := root _ t n
    have w : (code s) g 2 2 := by change col (code s) 2 g 2;rw [e];exact v
    exact lt_irrefl _ (Table.lt w)
  have f := root x l0 (t.trans n)
  obtain ⟨m,_,hm,mx⟩ := last_on (show ∃ m, m < x ∧ (code s).BelowCol m x from ⟨2,l0,f⟩)
  have dx : Direct (code s) m x := ⟨hm,fun ⦃_⦄ u => mx _ u.left u⟩
  have dy : Direct (code s) m (endpoint (code s) x) := by
    unfold OY.Direct BelowCol at dx ⊢
    change (∃ g, col (code s) (endpoint (code s) x) g m) ∧ ∀ ⦃i⦄, (∃ g, col (code s) (endpoint (code s) x) g i) → i ≤ m
    rw [←e];exact dx
  have u := a (dx.2 f) dx dy rfl
  by_contra! y0
  obtain ⟨d,k⟩ := Nat.exists_eq_add_of_le t.le
  change tree s x < tree s (endpoint (code s) x) at y0
  change endpoint (code s) x < len s at b
  rw [k] at y0 t e b u
  obtain ⟨i,v,w⟩ := witness e (by omega) (by omega) b y0
  exact u.not_gt (tape_grows o l0 e v w r)
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree
