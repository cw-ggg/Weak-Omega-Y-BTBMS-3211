import R5ZFeeForestInspect
/-! 递归内料的实际构造。高低两个真子森林分别下降，余下同胞也依各自的实切口拆开。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {u v m i j x y z k n : ℕ} {L : List ℕ} {σ : Atlas} {s : Symbol} {b : Bool}

/-- 高孩子和低孩子各为直接树序列。每一个 `cons` 都包含下一层两份真子森林。 -/
inductive Kids (A : Table) : ℕ → Bool → ℕ → ℕ → Word → Prop where
  | nil {u : ℕ} {b : Bool} {x : ℕ} : Kids A u b x x []
  | cons {u : ℕ} {b : Bool} {x y z v : ℕ} {H D T : Word} :
      Direct A u x → RootRange A (records A x) x y → (Elevated A u x ↔ b = true) →
      Kids A x true (x+1) z H → Kids A x false z y D → Kids A u b y v T →
      Kids A u b x v (records A x :: ((H ++ D) ++ T))

theorem Kids.actual {W : Word} (h : Kids A u b i j W) : i ≤ j ∧ W = rows A i j := by
  induction h with
  | nil => exact ⟨le_rfl,by simp [rows]⟩
  | @cons u b x y z v H D T _ r _ _ _ _ a c t =>
    refine ⟨r.nonempty.le.trans t.1,?_⟩
    rw [a.2,c.2,t.2,← rows_split _ a.1 c.1,← rows_split _ (a.1.trans c.1) t.1,
      rows_cons (r.nonempty.trans_le t.1)]

def Built (A : Table) (x y : ℕ) :=
  ∃ z, Kids A x true (x+1) z (rows A (x+1) z) ∧ Kids A x false z y (rows A z y)

theorem Partition.make (p : Partition A u v i L) (e : v-u ≤ n)
    (ih : ∀ ⦃x y⦄, y-x < n → RootRange A (records A x) x y → Built A x y)
    (test : ∀ x ∈ L, Elevated A u x ↔ b = true) : Kids A u b i v (rows A i v) := by
  induction p with
  | nil => simp only [rows,Nat.sub_self,List.range'_zero,List.map_nil];exact .nil
  | @cons i j L d r t rec =>
    have v0 := t.bound
    have u0 := d.1.left
    have f := r.nonempty
    obtain ⟨z,a,c⟩ := ih (by omega : j-i < n) r
    have y := Kids.cons d r (test i List.mem_cons_self) a c
      (rec (fun _ h => test _ (List.mem_cons_of_mem _ h)))
    rw [← rows_split _ a.actual.1 c.actual.1,← rows_split _ f v0,← rows_cons (f.trans_le v0)] at y
    exact y

theorem Partition.at_cut (p : Partition A u v i L) (a : i ≤ z) (l : z ≤ v)
    (h : ∀ t ∈ rows A i z, fence u < t) (e : Exit (fence u) (rows A z v)) :
    ∃ M N, Partition A u z i M ∧ Partition A u v z N := by
  induction p with
  | nil => obtain rfl := le_antisymm a l;exact ⟨[],[],.nil,.nil⟩
  | @cons i j L d r t ih =>
    rcases a.eq_or_lt with rfl|a
    · exact ⟨[],_,.nil,.cons d r t⟩
    have j0 : j ≤ z := by
      by_contra! b
      have f := h (records A i) (by rw [rows_cons a];exact List.mem_cons_self)
      have y := record_above_root ((r.span _).mpr ⟨a,b⟩)
      exact (f.trans y).not_ge (e _ _ (rows_cons (b.trans_le t.bound)))
    rw [rows_split _ r.nonempty.le j0] at h
    obtain ⟨M,N,a',b'⟩ := ih j0 (fun _ x => h _ (List.mem_append.mpr (.inr x)))
    exact ⟨_,N,.cons d r a',b'⟩

theorem build_pair (o : A.Ordered) (p : RootRange A (records A i) i j) (n0 : j-i ≤ n)
    (ih : ∀ ⦃x y⦄, y-x < n → RootRange A (records A x) x y → Built A x y)
    (a : i < z) (l : z ≤ j) (h : ∀ t ∈ rows A (i+1) z, fence i < t) (e : Exit (fence i) (rows A z j))
    (test : ∀ x, Direct A i x → x < j → (Elevated A i x ↔ x < z)) :
    Kids A i true (i+1) z (rows A (i+1) z) ∧ Kids A i false z j (rows A z j) := by
  obtain ⟨M,N,b,c⟩ := (partition o p).at_cut a l h e
  constructor
  · apply b.make (by omega : z-i ≤ n) ih
    intro x k
    rw [← b.list] at k
    obtain ⟨_,v,d⟩ := roots_mem.mp k
    exact iff_of_true ((test _ d (v.trans_le l)).mpr v) rfl
  apply c.make n0 ih
  intro x k
  rw [← c.list] at k
  obtain ⟨f,v,d⟩ := roots_mem.mp k
  exact iff_of_false (mt (test _ d v).mp f.not_gt) (by decide)

theorem build (o : A.Ordered) (p : RootRange A (records A i) i j) : Built A i j := by
  suffices ∀ n, j-i = n → Built A i j from this _ rfl
  intro n
  induction n using Nat.strong_induction_on generalizing i j with
  | h n ih =>
    intro v
    obtain ⟨z,a,l,h,e,t⟩ := actual_cut o p
    exact ⟨z,build_pair o p v.le (fun _ _ b y => ih _ b y rfl) a l h e t⟩

theorem Stem.inner (p : Stem A u i j k) (o : A.Ordered) (r : Anchored σ) :
    ∃ z H D, Kids A i true (i+1) z H ∧ Kids A i false z j D ∧
      σ.read A i = toLex (rename (σ.coding u i k) (records A i :: H),rename (σ.coding u i k) D) := by
  obtain ⟨z,a,l,h,e,t,f⟩ := p.inspect o r
  obtain ⟨y,x⟩ := build_pair o p.block le_rfl (fun ⦃_ _⦄ _ b => build o b) a l h e t
  rw [rows_cons a] at f
  exact ⟨z,_,_,y,x,f⟩

end
end R5Z.Fee.Pieces.Forest
