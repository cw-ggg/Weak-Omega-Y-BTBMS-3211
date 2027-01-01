import R5ZHZYMountainScore
import R5ZHZYMountainKey
import OneY.Dynamics
/-! upper §3.2 的双层压缩条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZHZYMountain
open OneY OneY.Numeric OneY.Normalization OneY.PairPTO OneY.PairPTO.Native
open OneY.PairPTO.Native.Blocks

/-- 对角为高度加一。层 1 有父即高度一，父高零。层 0 的满祖先性由 full 自动给出。 -/
def Short (s : ZeroY.Expr) := ∀ {i r v p}, v < length s → Edge s i r v p → i ≤ 1 ∧
    (i = 1 → r = 0 ∧ T s 1 p p = 1 ∧ T s 0 v v = T s 0 p p + 1)

variable {s : ZeroY.Expr} {z : RootAddress} {i r v p b n : ℕ}

theorem Short.sync (g : Short s) (h : Bad s z) (a : Edge s 1 r v p) (w : v < length s) :
    lifted s z 0 b v v = lifted s z 0 b p p + 1 := by
  have pv := ((graph s 1).row r).parent_left a
  have gap := ((g w a).2 rfl).2.2
  have lx : last s < length s := by have := h.nonempty; unfold last; omega
  have cinfo := g lx (control h)
  have neq : 0 < z.layer → v ≠ z.column := by
    intro pos eq
    have e := ((cinfo.2 (by omega)).2.1)
    have lt : r < T s 1 p v := (score_iff _ (Nat.ne_of_lt pv)).mpr (.direct a)
    have st : T s 1 p v < T s 1 v v := (score_valid _ _).strict pv w
    rw [eq] at lt st
    rw [e] at st
    omega
  let D := T s 0
  have ok : Score.Valid D (length s) := score_valid _ _
  have iff : (Score.branch D z.column z.layer 0 v ∧ D z.column z.column ≤ D v v) ↔
      (Score.branch D z.column z.layer 0 p ∧ D z.column z.column ≤ D p p) := by
    change D v v = D p p + 1 at gap
    have edge : D p v = D p p := full a
    constructor
    · rintro ⟨br,le⟩
      have cv := Nat.lt_of_le_of_ne br.2.1 (Ne.symm (neq br.1))
      have u := ok.strict cv w
      have t := br.2.2
      have j : D z.column z.column ≤ D p p := by omega
      exact ⟨(ok.branch_iff (Nat.le_of_lt pv) w (by omega : D z.column z.column ≤ D p v)).mpr br,j⟩
    rintro ⟨br,le⟩
    exact ⟨(ok.branch_iff (Nat.le_of_lt pv) w (by omega : D z.column z.column ≤ D p v)).mp br,by omega⟩
  unfold D at iff
  unfold lifted raised
  simp only [iff]
  split <;> omega

theorem Short.copy (g : Short s) (h : Bad s z) (n : ℕ) : Short (expand s n) := by
  intro i r j p w e
  obtain ⟨v,b,u,q,tag,old,keep,mj,mp,_⟩ := trace h w e
  have lx : last s < length s := by have := h.nonempty; unfold last; omega
  have vl : v < length s := by rcases tag with t|t <;> omega
  have info := g vl old
  refine ⟨info.1,?_⟩
  intro eq
  subst i
  have ctrl := g lx (control h)
  obtain ⟨u0,hq,_⟩ := info.2 rfl
  have vx : v < last s := by
    rcases tag with t|⟨_,_,a⟩
    · exact t.1
    have := (ctrl.2 (by omega)).1
    omega
  have pw := (((graph _ 1).row r).parent_left e).trans w
  have qx := (((graph _ 1).row u).parent_left old).trans vx
  rw [mj] at w
  rw [mp] at pw
  refine ⟨(keep ctrl.1).symm.trans u0,?_,?_⟩
  · rw [mp,same_score h le_rfl qx pw]
    exact (raised_above _ ctrl.1).trans hq
  rw [mj,mp,same_score h le_rfl vx w,same_score h le_rfl qx pw]
  exact g.sync h old vl

theorem diag_take (s : ZeroY.Expr) (i : ℕ) (l : v < n) :
    T (s.take n) i v v = T s i v v := by
  have eq := agree_take s n
  change score (graph _ i) v v = score (graph _ i) v v
  rw [score_diag,score_diag]
  have aux : ∀ r, (graph (s.take n) i).height v ≤ r ↔ (graph s i).height v ≤ r := by
    intro r
    rw [← (graph (s.take n) i).parent_none_iff,← (graph s i).parent_none_iff,eq i r v l]
  have a := (aux _).mp le_rfl
  have b := (aux _).mpr le_rfl
  omega

theorem Short.take (g : Short s) (n : ℕ) : Short (s.take n) := by
  intro i r v p w e
  have l : v < min n (length s) := by simpa only [length,ZeroY.Expr.take,List.length_take] using w
  obtain ⟨a,b⟩ := Nat.lt_min.mp l
  have old : Edge s i r v p := (agree_take s n i r v a).symm.trans e
  have p' := (((graph _ i).row r).parent_left old).trans a
  rw [diag_take _ _ p',diag_take _ _ a,diag_take _ _ p']
  exact g b old

theorem Short.step (g : Short s) {t : ZeroY.Expr} (d : Step t s) : Short t := by
  obtain ⟨_,n,rfl⟩ := step_iff_nonempty.mp d
  cases hz : findBadRoot s.values s.legal (last s) with
  | none =>
    rw [show expand s n = s.take (last s) from ZeroY.Expr.ext
      (expandValues_of_no_parent _ _ _ ((findBadRoot_none_iff _ _ _).mp hz))]
    exact g.take _
  | some z => exact g.copy hz n

def compact (s : ZeroY.Expr) (i r v p : ℕ) : Word :=
  if i = 0 then dyn 0 (root s 0 r v) else dyn 0 p ++ [e]

theorem Short.root_bound (h : Short s) (l : v < length s) (a : Edge s 1 0 v p)
    {q : ℕ} (d : Edge s 0 r v q) : root s 0 r v ≤ p := by
  have mx := ((h l a).2 rfl).2.2
  have gap : (graph s 0).height v = (graph s 0).height p + 1 := by
    change score (graph s 0) v v = score (graph s 0) p p + 1 at mx
    rw [score_diag,score_diag] at mx
    exact Nat.succ.inj mx
  have le := (graph s 0).parent_source d
  rw [gap] at le
  have pv := ((graph s 1).row 0).parent_left a
  have ep : (graph s 0).height p < T s 0 p v := by
    rw [full a]
    change _ < score (graph s 0) p p
    rw [score_diag];omega
  have anc := (score_iff (graph s 0) (Nat.ne_of_lt pv)).mp ep
  have t := ParentForest.Refines.ancestor
    ((graph s 0).refines_le (Nat.le_of_lt_succ le)) anc
  exact Nat.le_trans (Nat.le_of_eq (ParentForest.root_eq_of_ancestor t))
    ((graph s 0).rootAt_le _ _)

theorem Short.cheaper (g : Short s) (h : Bad s z) (a : Edge s i r (last s) p)
    (lo : i < z.layer ∨ i = z.layer ∧ r < z.row) :
    compact s i r (last s) p < compact s z.layer z.row (last s) z.column := by
  have w : last s < length s := by unfold last;have := h.nonempty;omega
  have ctrl := g w (control h)
  rcases (show z.layer = 0 ∨ z.layer = 1 by omega) with eq|eq
  · obtain rfl : i = 0 := by omega
    have ax := control h
    rw [eq] at ax ⊢
    exact dyn_strict 0 (root_strict ax (by omega))
  have zero := (ctrl.2 eq).1
  obtain rfl : i = 0 := by omega
  have ax := control h
  rw [eq,zero] at ax ⊢
  have le := g.root_bound w ax a
  change [d (root s 0 r (last s))] < [d z.column,e]
  rcases le.eq_or_lt with eq'|lt
  · rw [eq']; exact List.cons_lt_cons_self.mpr (List.nil_lt_cons ..)
  exact List.Lex.rel (by simpa [d,LetterHeight.atom_lt] using lt : d (root s 0 r (last s)) < d z.column)

theorem compact_shift (c x b : ℕ) {t : ZeroY.Expr} {u j q : ℕ}
    (mp : q = move c x b p) (l : root t i r j ≤ move c x b (root s i u v)) :
    compact t i r j q ≤ rename x c b (compact s i u v p) := by
  by_cases hi : i = 0
  · subst i
    change key 1 0 _ r ≤ rename _ _ _ (key 1 0 _ u)
    rw [key_shift]
    exact key_le l (by omega) (by omega)
  rw [compact,compact,if_neg hi,if_neg hi,mp]
  exact le_rfl
end R5ZHZYMountain
