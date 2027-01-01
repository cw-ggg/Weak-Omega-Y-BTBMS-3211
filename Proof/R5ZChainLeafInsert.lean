import R5ZChainLeafZero

/-! 两枚外名 D 的第二头可以装入每个严格前驱，且对所有这类材料保序。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZChain.HZY.Height
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5WReselectReview (Cut below)
open R5PointAnchor (code child Live)
open R5TriProbe (R)
open Ordinal
noncomputable section
variable {x y z : Cut}

def root : Expr := .snoc .nil .nil
def shell : Column := .snoc .nil 1 (key 2)

theorem base : code D = zero root shell 1 := by
  rw [code,double_eq]
  simp only [doubleRaw,headD,R4Validity.enc_node,R4Validity.col,R4Validity.cell,
    R4Validity.enc_empty,List.map_cons,List.map_nil];rfl

theorem active : Live (code D) := ⟨_,_,_,_,base⟩

theorem first : code (child D 0) = root.snoc (shell.snoc 1 .nil) := code_at (cs:=[]) rfl base 0

theorem next (n : ℕ) : code (child D (n+1)) = put root shell 1 (child D n) :=
  recurse (cs:=[]) rfl (by simp) base n

theorem actual (h : R x < R D) (n : ℕ) :
    ∃ t : Cut, code t = copies root shell 1 x n ∧ R t < R D := by
  rw [R5PointAnchor.rank_limit active,Ordinal.lt_iSup_iff] at h
  obtain ⟨k,l⟩ := h
  obtain ⟨t,e,u⟩ := supply (next k) l n
  exact ⟨t,e,u.trans (R5PointAnchor.smaller active.ne _)⟩

def insert (x : Cut) (l : R x < R D) := (actual l 0).choose

theorem picture (l : R x < R D) : code (insert x l) = put root shell 1 x :=
  (actual l 0).choose_spec.1

theorem below_D (l : R x < R D) : R (insert x l) < R D := (actual l 0).choose_spec.2

theorem compare (l : R x < R D) (m : R y < R D) :
    R (insert x l) < R (insert y m) ↔ R x < R y := by
  have g {u v : Cut} (a : R u < R D) (b : R v < R D) (h : R u < R v) :
      R (insert u a) < R (insert v b) := by
    obtain ⟨t,e,z⟩ := supply (picture b) h 0
    obtain rfl : t = insert u a := R5PointAnchor.code_inj (e.trans (picture a).symm)
    exact z
  refine ⟨fun t => ?_,g l m⟩
  rcases lt_trichotomy (R x) (R y) with h|h|h
  · exact h
  · obtain rfl := ordinal_eq h;exact (lt_irrefl _ t).elim
  exact (g m l h).asymm t |>.elim

theorem indexed (n : ℕ) : insert (child D n) (R5PointAnchor.smaller active.ne n) = child D (n+1) :=
  R5PointAnchor.code_inj ((picture _).trans (next n).symm)

theorem nil_code (e : R x = 0) : code x = .nil := by
  by_contra f
  have u := R5PointAnchor.smaller f 0;rw [e] at u;exact (not_lt_of_ge zero_le u).elim

theorem bottom (l : R x < R D) (e : R x = 0) : insert x l = child D 0 := by
  apply R5PointAnchor.code_inj;rw [picture l,first,put,J,nil_code e];rfl

theorem strict (l : R x < R D) : R x < R (insert x l) := by
  by_contra! h
  have f (n : ℕ) : R (child D n) ≤ R x := by
    induction n with
    | zero =>
      obtain ⟨t,e⟩ := obtain_rank (zero_le.trans_lt l)
      have v := e.trans_le (show 0 ≤ R x from zero_le)
      have w := v.trans_lt l
      rw [← bottom w e]
      rcases v.eq_or_lt with k|k
      · obtain rfl := ordinal_eq k;exact h
      exact ((compare w l).mpr k).le.trans h
    | succ n ih =>
      rw [← indexed]
      rcases ih.eq_or_lt with k|k
      · have m := ordinal_eq k;subst x;exact h
      exact ((compare _ l).mpr k).le.trans h
  exact l.not_ge ((R5PointAnchor.rank_limit active).trans_le (Ordinal.iSup_le f))

theorem continuous (l : R x < R D) (u : Live (code x)) :
    R (insert x l) = ⨆ n, R (insert (child x n) ((R5PointAnchor.smaller u.ne n).trans l)) := by
  rw [R5PointAnchor.rank_limit (x:=insert x l) ⟨_,_,_,_,picture l⟩]
  apply congrArg iSup;funext n;apply congrArg R;apply R5PointAnchor.code_inj
  rw [picture];apply R5PointAnchor.next_code;rw [picture];exact live u n
end
end R5ZChain.HZY.Height
