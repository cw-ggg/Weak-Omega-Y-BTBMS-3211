import R5ZYLiftPositionLow
import R5ZYLiftPositionWeak
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace R5ZYLiftPosition
open R5Z R5Z.Letter R5Z.LetterRun R5Z.StrongRun
open OmegaY.Normalization.Scale Machine Table OmegaY.Expansion.Dynamics
open R5ZZoneYRun
noncomputable section

variable {s t : Expr} {R : Sheet}

theorem prefix_rows (r : Records (code s) R) (n : ℕ) :
    (rows R).take n = rows (quickInput (take s n)) := by
  let S : Sheet := ⟨min n R.n,R.cols⟩
  have e : Records (code (take s n)) S := by
    rw [code_take]
    refine ⟨by rw [take_n,←r.len],?_⟩
    intro j l h i
    rw [take_n] at l
    obtain ⟨a,b⟩ := lt_min_iff.mp l
    exact (r.shows b).trans ((take_same _ _ a).symm)
  rw [←row_unique e (quickInput_ok _),rows,←List.map_take,List.take_range];rfl

theorem prefix_grid {k : ℕ} (hk : k ≤ 2) (r : Records (code s) R)
    (g : s.val.take (k+3) = values k 2) :
    (rows R).take (k+3) = rows (grid k 2) := by
  obtain ⟨v,e,_,q⟩ := checked k 2 hk le_rfl
  have u : take s (k+3) = v := Subtype.ext (g.trans e.symm)
  rw [prefix_rows r,u];exact row_unique (quickInput_ok _) q

theorem prefix_digits {k : ℕ} (hk : k ≤ 2) (r : Records (code s) R)
    (g : (rows R).take (k+3) = rows (grid k 2)) : s.val.take (k+3) = values k 2 := by
  rw [prefix_rows r] at g
  exact (decode_rows (quickInput_ok (take s (k+3)))).symm.trans
    ((congrArg LetterRun.decode g).trans (decode_grid hk le_rfl))

theorem change_prefix {x j y : ℕ} (l : j ≤ x) (w : len s = x+1)
    (e : t.val = s.val.take x ++ [y]) : t.val.take j = s.val.take j := by
  have m : j ≤ (s.val.take x).length := by rw [List.length_take];unfold len at w;omega
  rw [e,List.take_append_of_le_length m,List.take_take,min_eq_left l]

theorem move_prefix {x : ℕ} (a : Split (code s) (code t) 0 R5Series.G x)
    (l : 3 ≤ x) (g : s.val.take 3 = values 0 2) : t.val.take 4 = values 1 2 := by
  obtain ⟨_,_,r,v,_,q,d,u,_⟩ := predecessors a
  have z := prefix_grid (k:=0) (by decide) (quickInput_ok r)
    ((change_prefix l ((code_n _).symm.trans a.left) q).trans g)
  have w : (rows (insertRoot (quickInput r))).take 4 = rows (grid 1 2) := by
    rw [d.table_eq (quickInput_ok _)]
    have f (xs : Grid) : (moveTable xs).take 4 = moveTable (xs.take 3) := by
      simp only [moveTable,List.take_succ_cons,←List.map_take,←List.drop_one,List.take_drop]
    rw [f,z];decide +kernel
  rw [←change_prefix (Nat.succ_le_succ l) ((code_n _).symm.trans a.width) u]
  exact prefix_digits (k:=1) (by decide) (d.records (quickInput_ok _)) w

theorem cap_prefix {x : ℕ} (h : AllHigh s) (a : Split (code s) (code t) 1 Letter.second x)
    (l : 4 ≤ x) (g : s.val.take 4 = values 1 2) : t.val.take 5 = values 2 2 := by
  obtain ⟨_,_,r,v,_,q,d,u,_⟩ := cap_predecessors h (a.cap_rows h)
  have z := prefix_grid (k:=1) (by decide) (quickInput_ok r)
    ((change_prefix l ((code_n _).symm.trans a.left) q).trans g)
  rw [←change_prefix (Nat.succ_le_succ l) ((code_n _).symm.trans a.width) u]
  apply prefix_digits (k:=2) le_rfl (quickInput_ok _)
  have f (xs : Grid) : (capTable xs).take 5 = capTable (xs.take 4) := by
    simp only [capTable,List.take_succ_cons,←List.map_take,List.take_drop]
  rw [←d,f,z];decide +kernel

def Ladder (A : Table) (n : ℕ) := ∀ i < n, A (bare i 0) i (i+1)

open R5Series (G)
variable {A B : Table} {n j : ℕ}

theorem lower_seed {n : ℕ} {h : Addr} {a : ℕ} (p : (code (weak n).val).Peak n h a) :
    Ladder p.down n := by
  have f : (code (weak n).val).Full (n+1) 1 := saturated 1 n
  intro i l
  have v : (code (weak n).val) (bare i 0) i (i+1) :=
    (f (Nat.succ_lt_succ l)).mpr ⟨Nat.lt_succ_self _,Loc.head _ _ _,(bare_mono i).monotone (by decide)⟩
  rcases (show i+1 ≤ n from l).eq_or_lt with rfl|t
  · have b : (code (weak (i+1)).val) (bare i 1) i (i+1) :=
      (f (Nat.lt_succ_self _)).mpr ⟨Nat.lt_succ_self _,Loc.head _ _ _,le_rfl⟩
    exact (p.right_iff (Nat.le_of_lt_succ p.left)).mpr
      ⟨v,(bare_mono i (by decide : 0 < 1)).trans_le (p.high b).1⟩
  exact (p.down_same t).mpr v

theorem ladder_all (l : Ladder A n) {i j : ℕ} (a : i < j) (b : j ≤ n) : A (bare i 0) i j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ a).eq_or_lt with rfl|t
    · exact l _ b
    exact Table.trans (ih t (by omega)) (l _ b) (Addr.tip_left _ t _ _).le

theorem both_shifts {C : Table} (p : Split (code (weak n).val) B 0 G n)
    (q : Split B C 1 Letter.second (n+1)) : Ladder C (n+2) := by
  obtain ⟨_,_,_,_,a,b,v⟩ := p.lower
  obtain ⟨_,_,_,_,b',c,w⟩ := q.lower
  obtain ⟨rfl,rfl⟩ := b.unique b'
  have r : Ladder b.down (n+1) := by
    intro i h
    cases i with
    | zero => exact (b.down_same (Nat.succ_lt_succ p.cut)).mpr p.link
    | succ i =>
      have e := v.carry (show i+1 < n+1 by omega) (lower_seed a i (by omega))
      simpa [bare,Addr.map,OneY.Normalization.push] using e
  intro j k
  cases j with
  | zero => exact (q.same (by decide : 1 < 2)).mpr p.link
  | succ j =>
    cases j with
    | zero => exact q.link
    | succ j =>
      have e := w.carry (show j+1+1 < n+1+1 by omega) (r (j+1) (by omega))
      have e' : c.down (bare (j+2) 0) (j+2) (j+2+1) := by
        simpa [bare,Addr.map,OneY.Normalization.push] using e
      rcases (show j+2+1 ≤ n+2 from k).eq_or_lt with t|t
      · rw [t] at e' ⊢
        exact ((c.right_iff (by have := c.left;omega)).mp e').1
      exact (c.down_same t).mp e'

open R5ZChain (Law pieces pieces_iff actual_fee Weight)

theorem jump {W : Weight} (w : Law A W (n+1)) (l : Ladder A n) (b : j < n) :
    R5ZChain.fee W (col A j) + (j+1) ≤ R5ZChain.fee W (col A (j+1)) := by
  classical
  let mk : ℕ ↪ R5ZChain.Bit := ⟨fun i => (bare i 0,j),by
    intro i i' h
    exact congrArg (fun x : R5ZChain.Bit => x.1.q) h⟩
  let xs := (Finset.range (j+1)).map mk
  have d : Disjoint (pieces (col A j)) xs := by
    rw [Finset.disjoint_left]
    intro a q t
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp t
    exact (lt_irrefl j) (Table.lt ((pieces_iff (A.fits j)).mp q))
  have k : pieces (col A j) ∪ xs ⊆ pieces (col A (j+1)) := by
    intro a m
    apply (pieces_iff (A.fits _)).mpr
    rcases Finset.mem_union.mp m with p|p
    · have v := (pieces_iff (A.fits j)).mp p
      exact Table.trans v (l j b) (Addr.lt_tip (valid v) ((size v).trans (Table.lt v))
        (Addr.lt_sky (pos v)) _).le
    obtain ⟨i,t,rfl⟩ := Finset.mem_map.mp p
    rcases (Nat.le_of_lt_succ (Finset.mem_range.mp t)).eq_or_lt with rfl|u
    · exact l _ b
    exact Table.lower (l j b) (Loc.of_bit (h:=bare i 0) (ladder_all l u b.le))
      (Addr.tip_left _ u _ _).le
  have t : j+1 ≤ xs.sum W := by
    unfold xs;rw [Finset.sum_map]
    have h : ∑ _i ∈ Finset.range (j+1), (1 : ℕ) = j+1 := by simp
    exact h.ge.trans (Finset.sum_le_sum (fun i _ => by
      change 1 ≤ W (bare i 0,j);rw [w (by omega : j < n+1)];omega))
  have r := Finset.sum_le_sum_of_subset (f:=W) k
  rw [Finset.sum_union d] at r
  exact (Nat.add_le_add_left t _).trans r

def Spaced (d : Word) := d.Pairwise (fun x y => x + 4 ≤ y)

theorem spacing (w : len s = n+1) (l : Ladder (code s) n)
    (m : s.val.take 5 = values 2 2) : Spaced (s.val.drop 2) := by
  obtain ⟨W,p⟩ := R5ZChain.supply (code s) (n+1)
  have q (i : ℕ) (b : 2 ≤ i) (k : i+1 < len s) : s.val[i]'(Nat.lt_of_succ_lt k) + 4 ≤ s.val[i+1] := by
    rcases b.eq_or_lt with rfl|t
    · have e := congrArg (fun xs => xs[2]?) m
      have f := congrArg (fun xs => xs[3]?) m
      simp only [List.getElem?_take,show 2 < 5 by decide,show 3 < 5 by decide,if_true,
        List.getElem?_eq_getElem (show 2 < s.val.length by unfold len at k;omega),
        List.getElem?_eq_getElem k] at e f
      have u : s.val[2]'(Nat.lt_of_succ_lt k) = 4 := Option.some.inj e
      have v : s.val[3] = 9 := Option.some.inj f
      rw [u,v];decide
    have r := jump p l (j:=i) (by omega)
    have a := actual_fee (s:=s) (by omega : 0 < i) (by omega) (List.getElem?_eq_getElem (by unfold len at k;omega)) p (by omega)
    have c := actual_fee (s:=s) (by omega : 0 < i+1) k (List.getElem?_eq_getElem k) p (by omega)
    omega
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  rw [List.getElem_drop,List.getElem_drop]
  rw [List.length_drop] at hi hj
  induction j, lt using Nat.le_induction with
  | base => exact q (2+i) (by omega) (by unfold len;omega)
  | succ j h ih =>
    have a := q (2+j) (by omega) (by unfold len;omega)
    have b := ih (by omega) (by omega)
    exact b.trans ((Nat.le_add_right _ 4).trans a)

/-- 自第二次起每个复制次数只编码一枚等长字母。自第二次起都保留真实三数前缀。 -/
theorem family (hn : 2 ≤ n) :
    ∃ d, entry (b n) = [d] ∧ d.length = n+1 ∧ Double d ∧ RealHead (treeHead d) ∧
      block 1 <+: d ∧ Spaced d := by
  have hn' : 1 ≤ n := by omega
  let s := (weak n).val
  have w : len s = n+1 := (sizes n).2
  have e : Epsilon s := epsilon hn'
  obtain ⟨t,⟨x,p⟩,_⟩ := open_exists (weak_high hn')
  have l : x = n := Nat.succ.inj (p.left.symm.trans ((code_n _).trans w))
  subst x
  have z := (open_iff (weak_high hn') (weak n).property).mp (show OpenRoot s t from ⟨n,p⟩)
  have h := open_high z.1 (weak_high hn') ⟨n,p⟩
  have q : 4 ∉ t.val := by
    obtain ⟨u,g⟩ := h.start
    intro m
    have k : 4 ∈ t.val.drop 2 := by rw [g] at m ⊢;simpa using m
    obtain ⟨i,v,m4⟩ := List.mem_drop_iff_getElem.mp k
    exact (h.strict (i:=2+i) (by omega) (by unfold len;omega)).ne m4.symm
  have a : OpenStrong s t := by rw [OpenStrong,if_neg (weak_high hn').high];exact ⟨_,p⟩
  have j : entry (b n) = [capY t.val] := by
    change entry s.val = _
    rw [entry,strong_eq e a,letters,List.idxOf_of_notMem q,if_pos h.wide,
      List.take_length,List.drop_length];rfl
  have lt : t.val.length = n+1+1 := (code_n _).symm.trans p.width
  refine ⟨_,j,Nat.succ.inj ((capY_length h).trans lt),capY_double h,
    (from_entry e ((LetterRun.graph e).mp j) List.mem_cons_self).1,?_⟩
  rcases hn.eq_or_lt with rfl|i
  · have k : entry (b 2) = [block 1] := (actual_entry true).2.1
    rw [(List.cons.inj (j.symm.trans k)).1]
    exact ⟨List.prefix_refl _,by simp [Spaced,block]⟩
  obtain ⟨_,_,_,v,_⟩ := split hn hn
  have m := move_prefix p i (by change (b n).take 3 = _;rw [v];rfl)
  obtain ⟨r,y,b0,d⟩ := (capY_cap h).mp rfl
  have e' : y = n+1 := Nat.succ.inj (b0.left.symm.trans ((code_n _).trans lt))
  subst y
  have b' := cap_prefix h b0 (by omega) m
  rw [d]
  refine ⟨?_,spacing ((code_n _).symm.trans b0.width) (both_shifts p b0) b'⟩
  rw [List.prefix_iff_eq_take,List.take_drop,show 2+(block 1).length = 5 by rfl,b'];rfl
end
end R5ZYLiftPosition
