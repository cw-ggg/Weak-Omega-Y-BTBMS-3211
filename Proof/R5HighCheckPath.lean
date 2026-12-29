import R5HighCheckOrd
import R5TriProbeRank

/-! 单裸分支、删除和真实生成的全部闭前段。 -/
set_option autoImplicit false
namespace R5HighCheck
open BTBMS BTBMS.Scan BTBMS.Closure R5WColors
variable {k m n : ℕ} {A B : Forest}

theorem Good.special (h : Good k m 0 A) (src : InL A) (kind : stepKind A = some .special)
    (step : expand A n = some B) : Good k m 0 B := by
  obtain ⟨π,G,cs,P,p,X,N,path,hg,hc,ne,_,rfl⟩ := spx_special_shape src kind step
  have ha : A.colAt ⟨π,cs.length⟩ = some (P ++ [(p,X)]) := by simp [Tree.colAt,hg,hc]
  have a := h.col ha
  have u := a.sub (List.sublist_append_left _ _)
  let b := ColAddr.num 0 ⟨π,cs.length⟩
  have low : relKey b (.node X.cols.dropLast) < cap k :=
    ((relKey_lt_iff b _ _).mpr (spx_dropLast_lt ne)).trans_le (a.1.1 (p,X) (by simp))
  refine (spxAll_replace (φ := Row k m) (fun x y => x ≤ y) ?_
    (fun ys zs q _ _ le => spx_le_last ys zs q le)
    (fun _ _ _ _ _ le old => (Row.lower le old).1) π A G cs 0 path hg hc h ⟨?_,?_⟩ ?_).1
  · intro ys
    apply spx_le_lastCol
    have lt := (Forest.le_iff_cmp _ _).mp (special_col_lt_D3 P p X ne N).le
    simpa only [Tree.cmp,Tree.cmpCols,spx_then_eq] using lt
  · intro x hx
    rcases spx_mem_special hx with hx | rfl
    · exact u.1.1 x hx
    · exact low.le
  · rw [tops_append]
    have zero : tops k b (List.replicate N (p,Tree.node X.cols.dropLast)) = 0 := by
      simp [tops,keys,List.count_replicate,low.ne]
    rw [zero,Nat.add_zero]
    exact u.1.2
  · intro x hx
    rcases spx_mem_special hx with hx | rfl
    · exact u.2 x hx
    · exact spxAll_dropLast (a.2 (p,X) (by simp))

theorem Good.expand (h : Good k m 0 A) (src : InL A) (step : BTBMS.expand A n = some B) :
    Good k m 0 B := by
  by_cases emp : A = Tree.empty
  · subst A; rw [expand_empty] at step; cases step; exact h
  obtain ⟨kind,hk⟩ := Option.isSome_iff_exists.mp (stepKind_isSome emp src.1 src.2.1)
  cases kind with
  | deletion => rw [expand_deletion hk] at step; cases step; exact spxAll_dropLast h
  | ordinary => exact h.ordinary src hk step
  | special => exact h.special src hk step

theorem initial (K m : ℕ) : Good (K+1) m 0 (R5TriProbe.A (K+1) m) := by
  have inner : Good (K+1) m 2 (stack 1 (K+1)) := by
    apply node.mpr
    intro j c hc
    obtain rfl := (List.mem_replicate.mp (List.mem_of_getElem? hc)).2
    have l : relKey (2+j) Tree.empty < cap (K+1) := by
      rw [← stack_key (2+j),relKey_lt_iff]
      exact Forest.empty_lt (by simp [stack,Tree.empty])
    refine ⟨⟨?_,?_⟩,?_⟩
    · simp [pair,l.le]
    · simp [tops,keys,pair,l.ne]
    · simp [pair,Good.empty]
  change Good (K+1) m 0 (.node ([[]] ++ [List.replicate m (0,stack 1 (K+1))]))
  rw [append,single,single]
  refine ⟨by simp [Whole,Row,tops,keys],⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain rfl := (List.mem_replicate.mp hx).2
    exact (stack_key 1 _).le
  · exact List.count_le_length.trans (by simp [keys])
  · intro x hx
    obtain rfl := (List.mem_replicate.mp hx).2
    exact inner

open R5WReselectReview

theorem Good.below (y : Cut) (h : Good k m 0 y.val.val) (x : BTBMS.Std)
    (le : x.val ≤ y.val.val) : Good k m 0 x.val := by
  induction y using R5WEquality.wellOrder.wf.induction with
  | h y ih =>
    rcases le.lt_or_eq with l|e
    · have src := std_inL y.val.property
      obtain ⟨i,E,step,a,b⟩ := cofinal x.property src l
      let z : Cut := ⟨⟨E,.expand i y.val.property step⟩,lt_trans b y.property⟩
      exact ih z b (h.expand src step) a
    · rw [e]; exact h

theorem closed (K n : ℕ) (x : BTBMS.Std) (le : x.val ≤ R5TriProbe.A (K+1) (n+1)) :
    Good (K+1) (n+1) 0 x.val :=
  Good.below (R5TriProbe.child (K+1) n) (initial K (n+1)) x le

end R5HighCheck
