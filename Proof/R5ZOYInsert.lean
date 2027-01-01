import R5ZOYSignal

/-! §9.3 在临时前缀与后继之间插入一棵底树，原后缀的地址与数字。 -/
namespace R5Z.OY
open OmegaY.Normalization.Scale
open OneY.Normalization (push)
open OmegaY.Expansion.Dynamics (Expr)

variable {A B C : Table} {a d n i j x q : ℕ} {h g : Addr} {f : ℕ → ℕ}

/-- 全部保留列恰好按 `f` 逐格逐地址改号。 -/
structure Retain (A B : Table) (f : ℕ → ℕ) (n : ℕ) : Prop where
  strict : StrictMono f
  carry : ∀ ⦃j g i⦄, j < n → A g i j → B (g.map f) (f i) (f j)
  only : ∀ ⦃j g t⦄, j < n → B g t (f j) → ∃ i h, A h i j ∧ t = f i ∧ g = h.map f

/-- 即使有新列，旧列的付款父和记录仍逐一对应。 -/
theorem Retain.records (r : Retain A B f n) (l : j < n) :
    RecAt (col B (f j)) g i ↔ ∃ t b, RecAt (col A j) b t ∧ i = f t ∧ g = b.map f := by
  constructor
  · intro v
    obtain ⟨t,b,w,rfl,rfl⟩ := r.only l v.bit
    exact ⟨t,b,⟨w,fun ⦃_⦄ z => (Addr.strict r.strict).le_iff_le.mp (v.top (r.carry l z)),
      fun ⦃_ _⦄ e z => (Addr.strict r.strict).lt_iff_lt.mp (v.later (r.strict e) (r.carry l z))⟩,
      rfl,rfl⟩
  rintro ⟨t,b,v,rfl,rfl⟩
  refine ⟨r.carry l v.bit,?_,?_⟩
  · intro u z
    obtain ⟨k,y,w,e,rfl⟩ := r.only l z
    obtain rfl := r.strict.injective e
    exact (Addr.strict r.strict).monotone (v.top w)
  intro k u e z
  obtain ⟨m,y,w,rfl,rfl⟩ := r.only l z
  exact Addr.strict r.strict (v.later (r.strict.lt_iff_lt.mp e) w)

/-- 中间号在缝后第一列一概为空。 -/
def Exit (B : Table) (a d : ℕ) : Prop :=
  ∀ ⦃t g⦄, a ≤ t → ¬ B g t (a+d)

local notation "μ" => push a d

theorem exit_closed (s : A.Slide B a d n) (e : Exit B a d)
    (l : j < n) (z : B g i (μ j)) : ∃ t, i = μ t := by
  rcases lt_trichotomy j a with b|rfl|b
  · rw [push_left b] at z
    exact ⟨i,(push_left ((Table.lt z).trans b)).symm⟩
  · rw [push_at] at z
    exact ⟨i,(push_left (lt_of_not_ge fun w => e w z)).symm⟩
  obtain ⟨t,u,w⟩ := Table.Span.push_range b (Table.lt z)
  rcases w.push_cases with v|⟨rfl,v,y⟩
  · exact ⟨t,v⟩
  have ft := (s.back l u w z).1
  rw [push_at] at ft
  exact (e v (ft.resolve_left fun p => y.ne p.1)).elim

theorem closed_address (m : StrictMono f)
    (cl : ∀ ⦃j g i⦄, j < n → B g i (f j) → ∃ t, i = f t)
    (l : j < n) (u : Loc B (f j) g) : ∃ h : Addr, g = h.map f := by
  induction g generalizing j with
  | sky => exact ⟨.sky,rfl⟩
  | tip P i k ih =>
    have root : i ≤ f j := u.root
    obtain ⟨t,rfl⟩ : ∃ t, i = f t := by
      rcases root.eq_or_lt with w|w
      · exact ⟨j,w⟩
      exact cl l (u.source w)
    rcases u.prefix with rfl|z
    · exact ⟨.tip .sky t k,rfl⟩
    obtain ⟨h,rfl⟩ := ih ((m.le_iff_le.mp root).trans_lt l) (Loc.of_bit z)
    exact ⟨.tip h t k,rfl⟩

theorem retain_of_exit (s : A.Slide B a d n) (e : Exit B a d) : Retain A B (μ) n := by
  refine ⟨s.strict,fun ⦃_ _ _⦄ l y => s.carry l y,?_⟩
  intro j g t l y
  obtain ⟨i,rfl⟩ := exit_closed s e l y
  obtain ⟨h,rfl⟩ := closed_address s.strict (fun ⦃_ _ _⦄ k z => exit_closed s e k z) l
    (Table.dest y)
  exact ⟨i,h,s.reflect l y,rfl,rfl⟩

theorem Retain.peak (r : Retain A B f n) (l : j < n) (p : A.Peak j h q) :
    B.Peak (f j) (h.map f) (f q) := by
  refine ⟨r.carry l p.bit,?_⟩
  intro b k z
  obtain ⟨i,y,w,rfl,rfl⟩ := r.only l z
  exact ⟨(Addr.strict r.strict).monotone (p.high w).1,fun e =>
    r.strict.monotone ((p.high w).2 ((Addr.strict r.strict).injective e))⟩

theorem Retain.down (r : Retain A B f (j+1)) (p : A.Peak j h q)
    (u : B.Peak (f j) (h.map f) (f q)) : Retain p.down u.down f (j+1) := by
  refine ⟨r.strict,?_,?_⟩
  · intro x b i e z
    rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl|y
    · rcases lt_or_ge i q with t|t
      · exact (u.left_iff (r.strict t)).mpr (r.carry (Nat.lt_succ_of_lt p.left) ((p.left_iff t).mp z))
      obtain ⟨v,w⟩ := (p.right_iff t).mp z
      exact (u.right_iff (r.strict.monotone t)).mpr ⟨r.carry e v,Addr.strict r.strict w⟩
    exact (u.down_same (r.strict y)).mpr (r.carry e ((p.down_same y).mp z))
  intro x b i e z
  rcases (Nat.le_of_lt_succ e).eq_or_lt with rfl|y
  · rcases lt_or_ge i (f q) with t|t
    · obtain ⟨k,a,w,rfl,rfl⟩ := r.only (Nat.lt_succ_of_lt p.left) ((u.left_iff t).mp z)
      exact ⟨k,a,(p.left_iff (r.strict.lt_iff_lt.mp t)).mpr w,rfl,rfl⟩
    obtain ⟨v,w⟩ := (u.right_iff t).mp z
    obtain ⟨k,a,vv,rfl,rfl⟩ := r.only e v
    exact ⟨k,a,(p.right_iff (r.strict.le_iff_le.mp t)).mpr
      ⟨vv,(Addr.strict r.strict).lt_iff_lt.mp w⟩,rfl,rfl⟩
  obtain ⟨k,a,w,rfl,rfl⟩ := r.only e ((u.down_same (r.strict y)).mp z)
  exact ⟨k,a,(p.down_same y).mpr w,rfl,rfl⟩

variable {s t : Expr}

theorem Retain.last_digit {m k : ℕ} {u : 0 < len s} {v : 0 < len t}
    (r : Retain (code (snoc s u m)) (code (snoc t v k)) f (len s+1))
    (y : f (len s) = len t) : m = k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      obtain ⟨h,q,p,_⟩ := snoc_down v k
      have z := p.bit
      rw [← y] at z
      obtain ⟨i,b,w,_,_⟩ := r.only (Nat.lt_succ_self _) z
      exact (snoc_blank u w).elim
  | succ m ih =>
    obtain ⟨h,q,p,e⟩ := snoc_down u m
    have p' := r.peak (Nat.lt_succ_self _) p
    cases k with
    | zero =>
      rw [y] at p'
      exact (snoc_blank v p'.bit).elim
    | succ k =>
      obtain ⟨g,i,w,z⟩ := snoc_down v k
      have q' := p'
      rw [y] at q'
      obtain ⟨rfl,rfl⟩ := w.unique q'
      have rr := r.down p p'
      rw [e] at rr
      have eq : p'.down = code (snoc t v k) := by
        rw [← z]
        unfold Table.Peak.down
        congr 1
        rw [y]
      rw [eq] at rr
      exact congrArg Nat.succ (ih rr)

/-- 有序插入。`B` 已写好整棵新树，`cmp` 只查缝后第一列，
    `tree` 只要求新根之后的每个新点在这棵底树里。 -/
theorem insert (oa : A.Ordered) (ob : B.Ordered) (l : a ≤ x)
    (pre : B.Same A a) (cmp : Dom (col A a) (col B a) a)
    (tree : ∀ i, a < i → i < a+d → B.BelowCol a i) :
    ∃ C : Table, C.n = x+d+1 ∧ C.Same B (a+d) ∧ C.Ordered ∧ Retain A C (μ) (x+1) := by
  have v := pre.symm.fits le_rfl (A.fits a)
  have w : Fits B (a+d) (col A a) :=
    { v with shape := fun ⦃_ _⦄ z => ⟨(v.shape z).1,(v.shape z).2.trans_le (Nat.le_add_right _ _)⟩ }
  let R := B.put (a+d) _ w
  have order : R.Ordered := by
    apply ob.put
    intro i y
    rcases lt_trichotomy i a with b|rfl|b
    · rw [pre.colEq b]; exact oa b
    · exact cmp
    obtain ⟨h,z⟩ := tree i b y
    intro k g _ u _
    exact ⟨a,h,Table.lt u,b,z,fun t => lt_irrefl _ (Table.lt t)⟩
  have anchor : A.Anchor R a d := by
    refine ⟨pre.symm.trans ((Table.put_same w).symm.restrict (Nat.le_add_right _ _)),
      fun ⦃_ _⦄ _ => (Table.put_last w).symm,?_⟩
    rintro i b ⟨h,z⟩
    exact (b.not_gt (Table.lt ((Table.put_last w).mp z))).elim
  obtain ⟨C,y,t,s,o⟩ := anchor.extend l
  refine ⟨C,y,(t.restrict (Nat.le_succ _)).trans (Table.put_same w),o oa order,retain_of_exit s ?_⟩
  intro i h b z
  exact b.not_gt (Table.lt ((Table.put_last w).mp ((t (Nat.lt_succ_self _)).mp z)))

open OmegaY.Expansion.Dynamics (take) in
theorem digit_split (l : 0 < i) (z : i < len s) :
    ∃ m, ∃ r : 0 < len (take s i), code (snoc (take s i) r m) = (code s).take (i+1) ∧
      s.val[i]? = some (m+1) := by
  have w : len (take s (i+1)) = i+1 := by
    change (s.val.take (i+1)).length = _
    rw [List.length_take,min_eq_left z]
  obtain ⟨m,r,e⟩ := snoc_split w l
  have y : take (take s (i+1)) i = take s i := Subtype.ext (by
    change (s.val.take (i+1)).take i = _
    rw [List.take_take,min_eq_left (Nat.le_succ i)]
    rfl)
  rw [y] at r
  have k : take s (i+1) = snoc (take s i) r m := e.trans (Subtype.ext (by
    change (take (take s (i+1)) i).val ++ [m+1] = (take s i).val ++ [m+1]
    rw [y]))
  refine ⟨m,r,by rw [← k,code_take],?_⟩
  have b : s.val.take (i+1) = s.val.take i ++ [m+1] := congrArg Subtype.val k
  rw [List.take_succ_eq_append_getElem z] at b
  rw [List.getElem?_eq_getElem z,List.cons.inj (List.append_cancel_left b) |>.1]

theorem Retain.digit (r : Retain (code s) (code t) f n)
    (l : i < n) (p : 0 < i) (a : i < len s) (b : f i < len t) :
    s.val[i]? = t.val[f i]? := by
  obtain ⟨m,u,e,y⟩ := digit_split p a
  obtain ⟨k,v,w,z⟩ := digit_split ((Nat.zero_le (f 0)).trans_lt (r.strict p)) b
  have ls : len (OmegaY.Expansion.Dynamics.take s i) = i := List.length_take.trans (min_eq_left a.le)
  have lt : len (OmegaY.Expansion.Dynamics.take t (f i)) = f i :=
    List.length_take.trans (min_eq_left b.le)
  rw [y,z]
  suffices m = k from by rw [this]
  apply Retain.last_digit (f := f) (u := u) (v := v) _ (by rw [ls,lt])
  rw [ls,e,w]
  refine ⟨r.strict,?_,?_⟩
  · intro j g q y z
    exact Table.take_bit.mpr ⟨Nat.lt_succ_of_le (r.strict.monotone (Nat.le_of_lt_succ y)),
      r.carry (y.trans_le l) (Table.take_bit.mp z).2⟩
  intro j g q y z
  obtain ⟨a,h,t,rfl,rfl⟩ := r.only (y.trans_le l) (Table.take_bit.mp z).2
  exact ⟨a,h,Table.take_bit.mpr ⟨y,t⟩,rfl,rfl⟩

/-- 插入已授权的整棵树。结论包括缝后首项在内的全体后缀，
    只用临时表有序性，不要求事先通过原生返回。 -/
theorem insert_word (p : 0 < a) (l : a < len s) (w : len t = a+d)
    (pre : (code t).Same (code s) a)
    (cmp : Dom (col (code s) a) (col (code t) a) a)
    (tree : ∀ i, a < i → i < a+d → (code t).BelowCol a i) :
    ∃ u : Expr, u.val = t.val ++ s.val.drop a ∧
      Retain (code s) (code u) (μ) (len s) := by
  obtain ⟨C,y,b,o,r⟩ := insert (x := len s - 1) (code_order s) (code_order t)
    (by omega) pre cmp tree
  obtain ⟨u,rfl⟩ := o.represent
  rw [code_n] at y
  rw [show len s - 1 + 1 = len s by omega] at r
  have init : u.val.take (a+d) = t.val := by
    have eq := Table.take_eq b (by rw [code_n];omega) ((code_n t).trans w)
    rw [← code_take] at eq
    exact congrArg Subtype.val (code_injective eq)
  have tail : u.val.drop (a+d) = s.val.drop a := by
    apply List.ext_getElem?
    intro j
    rw [List.getElem?_drop,List.getElem?_drop,show a+d+j = μ (a+j) by
      rw [push_right (Nat.le_add_right _ _)];omega]
    have e : μ (a+j) = a+j+d := push_right (Nat.le_add_right _ _)
    by_cases z : a+j < len s
    · exact (r.digit z (by omega) z (by omega)).symm
    rw [List.getElem?_eq_none (by change len u ≤ _;omega),
      List.getElem?_eq_none (le_of_not_gt z)]
  exact ⟨u,by rw [← init,← tail,List.take_append_drop],r⟩

end R5Z.OY
