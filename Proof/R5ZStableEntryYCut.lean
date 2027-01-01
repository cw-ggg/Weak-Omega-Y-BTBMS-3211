import R5ZStableEntryYRoot
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZStableEntryY
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5Z.Outer
open R5Z.Letter.SupportY R5ZTreeY R5ZZoneYRun
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {x i j n : ℕ} {w : Letter.Word} {A : Table}

/-- 原整数上从 x 的后一列开始，找到首个不大于根数的列。 -/
def ystop (w : Letter.Word) (x : ℕ) : ℕ :=
  x + 1 + ((w.drop (x+1)).takeWhile (· > num w x)).length

theorem ystop_range (l : x < len s) :
    RootRange (code s) (records (code s) x) x (ystop s.val x) := by
  let z := s.val.drop (x+1)
  let t := z.takeWhile (· > num s.val x)
  let v := z.dropWhile (· > num s.val x)
  have h : Above (num s.val x) t := above_take _ _
  have k : Stop (num s.val x) v := stop_drop _ _
  have eq : z = t ++ v := List.takeWhile_append_dropWhile.symm
  have w : z.length = len s - (x+1) := List.length_drop
  rw [eq,List.length_append] at w
  change RootRange _ _ _ (x+1+t.length)
  refine ⟨rfl,by omega,by rw [code_n];omega,fun j => ?_⟩
  have f (i) (b : x < i) : num s.val i = ((t ++ v)[i-(x+1)]?).getD 0 := by
    rw [←eq,show z = s.val.drop (x+1) from rfl,List.getElem?_drop,Nat.add_sub_of_le b];rfl
  constructor
  · intro d
    have y := d.bound.trans_eq (code_n _)
    refine ⟨d.left,lt_of_not_ge fun a => ?_⟩
    have u := larger ((code_order _).interval d (by omega : x < x+1+t.length) a)
    rw [f (x+1+t.length) (by omega),Nat.add_sub_cancel_left,List.getElem?_append_right le_rfl,Nat.sub_self] at u
    cases hv : v with
    | nil => rw [hv] at u;exact Nat.not_lt_zero _ u
    | cons => rw [hv] at u k;exact u.not_ge (k _ rfl)
  rintro ⟨b,a⟩
  apply under_digits b (by omega)
  intro i e m
  rw [f _ e,List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
  exact h _ (List.getElem_mem _)

theorem cut_bound (o : A.Ordered) (g : RootRange A (records A x) x n) :
    x < priceStop A x ∧ priceStop A x ≤ n := by
  have b := g.nonempty
  refine ⟨price_stop_after _ _,?_⟩
  rw [priceStop]
  cases e : principal A x with
  | none => exact b
  | some y =>
    obtain ⟨m,h⟩ := y
    have p := principal_iff.mp e
    have touching {i} (u : records A i = mirror x m h) : A.BelowCol x i :=
      ((mirror_iff p).mp u).choose_spec.1.direct.1
    change cutAt _ _ _ _ ≤ _
    rw [cutAt]
    split
    next t =>
      by_contra! a
      obtain ⟨i,j,v,l,k⟩ := (raw_ranges o t).inside b a
      have r := ((raw_ranges o t).range v).1
      have z := touching r.starts
      rcases l.eq_or_lt with rfl|l
      · exact lt_irrefl _ ((g.span _).mp z).2
      exact lt_irrefl _ ((g.span _).mp (z.trans ((r.span _).mpr ⟨l,k⟩))).2
    split
    next t =>
      split
      next u => exact ((g.span _).mp (touching u.1)).2
      exact ((g.span _).mp ((touching t.copy).trans (touch t.body.bit))).2
    split
    next t => exact ((g.span _).mp (touch t.1.bit)).2
    exact b

/-- 两个外根间没有其它外根。 -/
theorem next_root (a : Input s) (p : Direct (code s) 2 x) :
    (∀ i, x < i → i < ystop s.val x → ¬ Direct (code s) 2 i) ∧
    (ystop s.val x < len s → Direct (code s) 2 (ystop s.val x)) := by
  have g := ystop_range (p.1.bound.trans_eq (code_n _))
  refine ⟨fun i l b r => p.1.left.not_ge (r.2 ((g.span i).mpr ⟨l,b⟩)),?_⟩
  intro h
  refine ⟨touch (linked a (p.1.left.trans g.nonempty) h),?_⟩
  intro i k
  rcases lt_trichotomy i x with l|rfl|l
  · exact p.2 ((code_order _).interval k l g.nonempty.le)
  · exact (lt_irrefl _ ((g.span _).mp k).2).elim
  exact (lt_irrefl _ ((g.span _).mp (((g.span i).mpr ⟨l,k.left⟩).trans k)).2).elim

/-- 扫描全部物理根，暂不做 omit。每次的燃料至少覆盖未读列数。 -/
def scanRoots (w : Letter.Word) (start fuel : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ next i => if i < w.length then i :: next (ystop w i) else []) fuel start

def roots (w : Letter.Word) := scanRoots (fullHead w) 3 w.length

theorem scan_spec (a : Input s) (l : len s ≤ x+n) (p : x < len s → Direct (code s) 2 x) :
    (scanRoots s.val x n).Pairwise (· < ·) ∧
    ∀ i, i ∈ scanRoots s.val x n ↔ x ≤ i ∧ Direct (code s) 2 i := by
  have bound (i) (r : Direct (code s) 2 i) : i < len s := r.1.bound.trans_eq (code_n _)
  induction n generalizing x with
  | zero =>
    refine ⟨.nil,fun i => iff_of_false (by simp [scanRoots]) ?_⟩
    exact fun k => (bound _ k.2).not_ge (l.trans k.1)
  | succ n ih =>
    change (if x < len s then x :: scanRoots s.val (ystop s.val x) n else []).Pairwise _ ∧
      ∀ i, i ∈ (if x < len s then x :: scanRoots s.val (ystop s.val x) n else []) ↔ _
    split
    next b =>
      have r := p b
      have u := (ystop_range b).nonempty
      obtain ⟨gap,next⟩ := next_root a r
      obtain ⟨o,m⟩ := ih (by omega : len s ≤ ystop s.val x + n) next
      refine ⟨List.pairwise_cons.mpr ⟨fun i e => u.trans_le ((m i).mp e).1,o⟩,fun i => ?_⟩
      rw [List.mem_cons,m]
      constructor
      · rintro (rfl|⟨h,k⟩)
        · exact ⟨le_rfl,r⟩
        exact ⟨u.le.trans h,k⟩
      rintro ⟨h,k⟩
      exact h.eq_or_lt.elim (fun e => .inl e.symm) (fun t => .inr ⟨le_of_not_gt fun v => gap i t v k,k⟩)
    next b =>
      refine ⟨.nil,fun i => iff_of_false (by simp) ?_⟩
      exact fun k => b (k.1.trans_lt (bound _ k.2))

theorem first_root (a : Input s) (l : 3 < len s) : Direct (code s) 2 3 :=
  ⟨touch (linked a (by decide) l),fun ⦃_⦄ t => Nat.lt_succ_iff.mp t.left⟩

theorem roots_spec (a : Input s) (e : s.val = fullHead w) :
    (roots w).Pairwise (· < ·) ∧ ∀ i, i ∈ roots w ↔ Direct (code s) 2 i := by
  have l : len s ≤ 3 + w.length := by simp [len,e,fullHead];omega
  obtain ⟨o,t⟩ := scan_spec a l (first_root a)
  rw [e] at o t
  exact ⟨o,fun i => (t i).trans (and_iff_right_of_imp (fun b => b.1.left))⟩

end R5ZStableEntryY
