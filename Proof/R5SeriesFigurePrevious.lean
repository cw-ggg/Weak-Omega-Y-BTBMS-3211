import R5SeriesFigureRun

/-! 末 8 的公开展开保持第一父号紧邻。 -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace R5Series.Figure
open R5PointAnchor (code child)
open Grid (dbl)
open TBMSY.BTBMS.NER (bump)

private theorem seed_dbl (K t n : ℕ) (w : t < n) :
    (cols (seed K n))[3+t]? = some (dbl (2+t) (2+t)) := by
  rw [raw_seed]
  change (code (child (Ord.V (K+1) 2) n)).columns[3+t]? = _
  rw [Ord.Vcols,Ord.Jcols,List.getElem?_append_right (by simp),List.getElem?_map]
  change (List.range n)[3+t-3]?.map _ = _
  rw [show 3+t-3=t by omega,List.getElem?_range w,Option.map_some]
  unfold dbl;rw [show 2+t+1=3+t by omega];rfl

theorem seed_pivot (K n : ℕ) : top (seed K (n+1)) (3+n) = 2+n :=
  top_dbl (seed_dbl _ _ _ (Nat.lt_succ_self n))

variable {K i j m n : ℕ} {p : Data}

private theorem Good.public_top (g : Good K p) (l : 3 ≤ j) (w : width p = j+1)
    (a : 0 < top p j) : 2 ≤ top p j ∧ top p j < j := by
  refine ⟨?_,g.earlier (by omega) (by omega)⟩
  obtain ⟨y,x,rfl,t⟩ := g
  obtain ⟨_,_,_,_,h,e⟩ := t.atCol (j:=j) (by omega) (show j < width (raw y x) by omega)
  rw [top_dbl (p:=raw y x) e] at a ⊢
  exact h.resolve_left a.ne'

private theorem Good.splice_cols (g : Good K p) (w : width p = j+1)
    (u : 2 ≤ m) (v : m < j) (e : (cols p)[j]? = some (dbl (j-1) m)) (n : ℕ) :
    cols (next p (n+1)) = Grid.splice ((cols p).take j ++ [dbl (j-1) (top p m)])
      (cols (next p n)) m (j-m) := by
  obtain ⟨y,x,rfl,t⟩ := g
  change (code x).columns.length = j+1 at w
  change (code x).columns[j]? = _ at e
  have eq := List.take_succ_eq_append_getElem (l:=(code x).columns) (i:=j) (by omega)
  rw [List.getElem?_eq_getElem (by omega)] at e
  rw [← w,List.take_length,Option.some.inj e] at eq
  obtain ⟨r,o,s,_,_,f⟩ := t.atCol u (by omega)
  have h := OmegaY.Normalization.Scale.Table.lt s.high
  have b : ((code x).columns.take j)[m]? = some (dbl r o) := by
    rw [List.getElem?_take_of_lt v,f]
  have z := (Grid.dbl_repetition eq b (by omega)).2 n
  rw [List.length_take,min_eq_left (by omega)] at z
  rw [raw_next,raw_next,top_dbl (p:=raw y x) f]
  exact z

theorem Reach.adjacent {K : ℕ} {p : Data} (h : Reach K p) {i : ℕ} (l : 3 ≤ i) (w : i < width p) :
    (cols p)[i]? = some (Grid.dbl (i-1) (top p i)) := by
  suffices ∃ z, (cols p)[i]? = some (dbl (i-1) z) by
    obtain ⟨z,e⟩ := this
    rw [top_dbl e];exact e
  induction h generalizing i with
  | start n =>
    rw [width_seed] at w
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [show 3+t-1=2+t by omega]
    exact ⟨_,seed_dbl _ _ _ (by omega)⟩
  | pre _ _ ih =>
    rw [width_cut] at w
    rw [cols_cut,List.getElem?_take_of_lt (by omega)]
    exact ih l (by omega)
  | @copy p j g size low a n ih =>
    obtain ⟨z,e⟩ := ih low (by omega)
    have ez := top_dbl e
    obtain ⟨u,v⟩ := g.good.public_top low size a
    rw [ez] at u v
    have len (k : ℕ) : width (next p k) = j+k*(j-z) := by
      rw [(g.good.release size low a k).len,ez]
    have take : ((cols p).take j).length = j := by rw [List.length_take];unfold width at size;omega
    induction n generalizing i with
    | zero =>
      rw [len,Nat.zero_mul,Nat.add_zero] at w
      have c := congrArg cols (g.good.release size low a 0).pre
      rw [cols_cut,cols_cut] at c
      rw [← List.getElem?_take_of_lt w,c,List.getElem?_take_of_lt w]
      exact ih l (by omega)
    | succ n prev =>
      rw [g.good.splice_cols size u v e,Grid.splice]
      rcases lt_trichotomy i j with d|rfl|d
      · rw [List.getElem?_append_left (by simp [take];omega),
          List.getElem?_append_left (by omega),List.getElem?_take_of_lt d]
        exact ih l (by omega)
      · rw [List.getElem?_append_left (by simp [take]),List.getElem?_append_right take.le,take,Nat.sub_self]
        exact ⟨_,rfl⟩
      rw [len,Nat.succ_mul] at w
      obtain ⟨o,f⟩ := prev (i:=i-(j-z)) (by omega) (by rw [len];omega)
      rw [List.getElem?_append_right (by simp [take];omega),List.getElem?_map,List.getElem?_drop,
        List.length_append,List.length_singleton,take,show z+1+(i-(j+1))=i-(j-z) by omega,
        f,Option.map_some,Grid.new_dbl]
      have b : bump z (j-z) (i-(j-z)-1) = i-1 := by unfold bump;split <;> omega
      rw [b];exact ⟨_,rfl⟩

/- 若 t ≤ r，位置从 3+t 起的第二父号均不低于 2+t。一次展开最多损失一级。 -/
private def HighTail (r : ℕ) (p : Data) : Prop :=
  ∀ t, t ≤ r → ∀ i, 3+t ≤ i → i < width p → 2+t ≤ top p i

private theorem HighTail.copy {r : ℕ} (bound : HighTail (r+1) p) (h : Reach K p)
    (size : width p = j+1) (low : 3+(r+1) ≤ j) (n : ℕ) : HighTail r (next p n) := by
  have high := bound (r+1) le_rfl j low (by omega)
  have a : 0 < top p j := by omega
  have l : 3 ≤ j := by omega
  have v := h.good.earlier (i:=j) (by omega) (by omega)
  have len (k : ℕ) := (h.good.release size l a k).len
  have before (k t i : ℕ) (b : t ≤ r) (d : 3+t ≤ i) (f : i < j) : 2+t ≤ top (next p k) i := by
    rw [← top_cut _ f,(h.good.release size l a _).pre,top_cut _ f]
    exact bound t (by omega) i d (by omega)
  induction n with
  | zero =>
    intro t b i d w
    rw [len,Nat.zero_mul,Nat.add_zero] at w
    exact before _ _ _ b d w
  | succ n ih =>
    intro t b i d w
    by_cases f : i < j
    · exact before _ _ _ b d f
    have e := h.adjacent l (by omega)
    have c := h.good.splice_cols size (by omega) v e n
    have take : ((cols p).take j).length = j := by rw [List.length_take];unfold width at size;omega
    rcases (le_of_not_gt f).eq_or_lt with rfl|lt
    · have seam : (cols (next p (n+1)))[j]? = some (dbl (j-1) (top p (top p j))) := by
        rw [c,Grid.splice,List.getElem?_append_left (by simp [take]),
          List.getElem?_append_right take.le,take,Nat.sub_self];rfl
      rw [top_dbl seam]
      exact bound t (by omega) _ (by omega) (by omega)
    rw [len,Nat.succ_mul] at w
    let k := i-(j-top p j)
    have g : 3+t ≤ k := by unfold k;omega
    have u : k < width (next p n) := by rw [len];unfold k;omega
    have prev := (h.copy size l a n).adjacent (i:=k) (by omega) u
    let shift := bump (top p j) (j-top p j)
    have col : (cols (next p (n+1)))[i]? = some (dbl (shift (k-1)) (shift (top (next p n) k))) := by
      rw [c,Grid.splice,List.getElem?_append_right (by simp [take];omega),List.getElem?_map,
        List.getElem?_drop,List.length_append,List.length_singleton,take,
        show top p j+1+(i-(j+1))=k by unfold k;omega,prev,Option.map_some,Grid.new_dbl]
    rw [top_dbl col]
    have q := ih t b k g u
    unfold shift bump;split <;> omega

/-- 从下标 n+1 的种子开始，连续 k 次在整图末尾取下标 2。 -/
def twos (K n : ℕ) : ℕ → Data :=
  Nat.rec (motive := fun _ => Data) (seed K (n+1)) (fun _ p => next p 2)

theorem twos_zero (K n : ℕ) : twos K n 0 = seed K (n+1) := rfl

theorem twos_succ (K n k : ℕ) : twos K n (k+1) = next (twos K n k) 2 := rfl

private theorem twos_bound (K n k : ℕ) (a : k ≤ n) : Reach K (twos K n k) ∧
    4+n+k ≤ width (twos K n k) ∧ HighTail (n-k) (twos K n k) := by
  induction k with
  | zero =>
    rw [twos_zero]
    refine ⟨.start _,by rw [width_seed];omega,?_⟩
    intro t _ i l w
    rw [width_seed] at w
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
    rw [top_dbl (seed_dbl K v (n+1) (by omega))];omega
  | succ k ih =>
    obtain ⟨h,w,b⟩ := ih (by omega)
    let j := width (twos K n k)-1
    have size : width (twos K n k) = j+1 := by unfold j;omega
    have low : 3 ≤ j := by omega
    have pos := b (n-k) le_rfl j (by omega) (by omega)
    have u : 0 < top (twos K n k) j := by omega
    have v := h.good.earlier (i:=j) (by omega) (by omega)
    rw [twos_succ]
    rw [show n-k=n-(k+1)+1 by omega] at b
    refine ⟨h.copy size low u _,?_,b.copy h size (by omega) _⟩
    rw [(h.good.release size low u 2).len];omega

/-- 对每个 k ≤ n，第 k 步确为双方原始展开的下标 2，第二父号仍正且宽度严格增加。 -/
theorem twos_path (K n k : ℕ) (a : k ≤ n) :
    let p := twos K n k
    let q := twos K n (k+1)
    Reach K p ∧ 4+n+k ≤ width p ∧ 2+(n-k) ≤ top p (width p-1) ∧
    OmegaY.Expansion.expand p.1 2 = .ok q.1 ∧ BTBMS.expand p.2 2 = some q.2 ∧
    Reach K q ∧ width p < width q := by
  obtain ⟨h,w,b⟩ := twos_bound K n k a
  let j := width (twos K n k)-1
  have size : width (twos K n k) = j+1 := by unfold j;omega
  have low : 3 ≤ j := by omega
  have pos := b (n-k) le_rfl j (by omega) (by omega)
  have u : 0 < top (twos K n k) j := by omega
  have v := h.good.earlier (i:=j) (by omega) (by omega)
  dsimp only
  rw [twos_succ]
  refine ⟨h,w,pos,?_,?_,h.copy size low u 2,?_⟩
  · obtain ⟨y,x,e,_⟩ := h.good
    rw [e,raw_next];exact OmegaY.Expansion.Dynamics.next_run y.val _
  · obtain ⟨y,x,e,_⟩ := h.good
    rw [e,raw_next];exact R5PointAnchor.expand x _
  rw [(h.good.release size low u 2).len];omega

end R5Series.Figure
