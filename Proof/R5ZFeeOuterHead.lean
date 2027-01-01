import R5ZFeeOuterExit
/-! §11.3. 将严格记录字比较反射回真实整数块，允许任意未核准的两份输入。 -/
set_option autoImplicit false
namespace R5Z.Outer
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
variable {s t : Expr} {p d x : ℕ}

theorem real {i : ℕ} {A : Table} (h : i < (after A p).length) :
    (after A p)[i] = records A (p+1+i) := by simp [after]

theorem same (e : s.val.take x = t.val.take x) : (code s).Same (code t) x := by
  have w : OmegaY.Expansion.Dynamics.take s x = OmegaY.Expansion.Dynamics.take t x := Subtype.ext e
  have y := congrArg code w
  rw [code_take,code_take] at y
  exact (take_same _ _).symm.trans (y.symm ▸ take_same (code t) x : ((code s).take x).Same (code t) x)

theorem digit (m : (code s).Same (code t) x) (l : 0 < x) (a : x < len s) (b : x < len t)
    (h : s.val[x] < t.val[x]) : records (code s) x < records (code t) x := by
  rcases m.tri with e|e|e
  · exact record_lt m e
  · exact (h.not_ge (Failure.first_digit l a b m.symm e.symm.dom).2).elim
  exact (h.not_ge (Failure.first_digit l a b m.symm e.1).2).elim

theorem digit_strict (a : p < len s) (b : p < len t) (e : s.val.take (p+1) = t.val.take (p+1))
    (h : s.val < t.val) : after (code s) p < after (code t) p := by
  change p < s.val.length at a
  change p < t.val.length at b
  rw [List.lt_iff_exists] at h ⊢
  rcases h with ⟨k,l⟩|⟨i,g,u,m,z⟩
  · have r : (code s).Same (code t) s.val.length := same (by rwa [List.take_length])
    left
    have y : (after (code s) p).length < (after (code t) p).length := by
      simp only [after_len,code_n,len];omega
    refine ⟨List.ext_getElem (by rw [List.length_take,min_eq_left y.le]) ?_,y⟩
    intro j w _
    rw [List.getElem_take,real,real]
    simp only [after_len,code_n,len] at w
    exact record_eq (r.match_col (by omega) _)
  have n : p+1 ≤ i := by
    by_contra! bad
    have q : i < (s.val.take (p+1)).length := by rw [List.length_take];omega
    have f := List.getElem_of_eq e q
    rw [List.getElem_take,List.getElem_take] at f
    exact z.ne f
  have r : (code s).Same (code t) i := by
    apply same
    refine List.ext_getElem (by simp only [List.length_take];omega) ?_
    intro j w _
    rw [List.getElem_take,List.getElem_take]
    rw [List.length_take] at w; exact m _ (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le n
  right
  refine ⟨j,by simp only [after_len,code_n,len];omega,by simp only [after_len,code_n,len];omega,?_,?_⟩
  · intro i l
    rw [real,real]
    exact record_eq (r.match_col (by omega) _)
  rw [real,real]
  exact digit r (by omega) g u z

theorem digit_iff (a : p < len s) (b : p < len t) (e : s.val.take (p+1) = t.val.take (p+1)) :
    after (code s) p < after (code t) p ↔ s.val < t.val := by
  refine ⟨fun h => ?_,digit_strict a b e⟩
  rcases lt_trichotomy s.val t.val with k|k|k
  · exact k
  · obtain rfl := Subtype.ext k;exact (lt_irrefl _ h).elim
  exact (h.not_gt (digit_strict b a e.symm k)).elim

/-- 不压缩普通片的保留区。逐列要求且仅要求实记录经父号和地址重挂。 -/
structure Retained (s t : Expr) (p d : ℕ) : Prop where
  root : p < len t
  base : t.val.take (p+1) = s.val.take (p+1)
  inside : len t + d ≤ len s
  slots : ∀ x, p < x → x < len t → ∀ j g, OY.RecAt (col (code s) (x+d)) g j ↔
    ∃ i h, OY.RecAt (col (code t) x) h i ∧ entry j g = moved p d (entry i h)
  ending : Stop (code s) p d (len t - (p+1))

theorem Retained.word (r : Retained s t p d) :
    (after (code s) (p+d)).take (len t - (p+1)) = forecast (code t) p d := by
  have e := r.inside
  refine List.ext_getElem (by rw [List.length_take,after_len,forecast_len,code_n,code_n];omega) ?_
  intro k _ u
  rw [List.getElem_take,actual,expected]
  rw [forecast_len,code_n] at u
  apply (sorted _ _).eq_of_mem_iff
  · rw [List.pairwise_map];exact (sorted _ _).imp fun w => moved_strict p d w
  intro a
  rw [has,r.slots _ (by omega) (by omega),List.mem_map]
  constructor
  · rintro ⟨i,h,y,k⟩;exact ⟨entry i h,(has _).mpr y,k.symm⟩
  rintro ⟨b,l,rfl⟩;exact ⟨_,_,(has _).mp l,rfl⟩

/-- (11.5) 的未压缩情形。结论比较整数词，条件仅核验真实记录及首次退出。 -/
theorem Retained.compare (r : Retained s t p d) (u : 0 < d) (z : (code s).Return p (p+d)) :
    (∀ j, ¬ (code s).Over p d j) ↔ t.val < s.val := by
  have a := r.root
  have b := r.inside
  have h := map_strict (map_strict (moved_strict p d))
  rw [anchor_cut (code_order _) z u (by rw [code_n];omega) r.ending,r.word,forecast,forecast,
    h.lt_iff_lt,digit_iff r.root (by omega) r.base]

end R5Z.Outer
