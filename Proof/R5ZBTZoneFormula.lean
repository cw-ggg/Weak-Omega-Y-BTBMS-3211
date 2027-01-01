import R5ZBTZoneTop

/-! 在原生端点间判定整片名字，推出严格支撑的全叶公式。 -/
set_option maxHeartbeats 1600000
namespace R5ZBTZone
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT
open R5WReselectReview (Cut)
variable {a b e : Cut} {d : Forest} {w : List Forest}

def Upper (d : Forest) := ∀ v ∈ names d, v < adjoin (support d) d

def Reached (d : Forest) := doubleRoot ∉ (support d).cols ∧ lift (support d) ≤ d ∨
  ∃ v ∈ names d, support d ≤ v

theorem bounded (p : Supplied d) (r : support d = a.val.val) (s : Standard d) (u : Upper d)
    (h : Occurs d e) : above d (letters e.val.val) ≤ strictSupport d := by
  obtain ⟨x,m,k⟩ := contained s h
  have l := k.trans_lt (u _ m)
  rw [r] at l
  rw [strictSupport,r];exact below p.1 (r ▸ p.strong) (epsilon s h).1 l

theorem attained (p : Supplied d) (r : support d = a.val.val) (s : Standard d) :
    Reached d ↔ strictSupport d = [] ∨ ∃ e, Occurs d e ∧ strictSupport d ≤ above d (letters e.val.val) := by
  have t : Strong a.val.val := r ▸ p.strong
  have k : strictSupport d = [] ↔ doubleRoot ∉ (support d).cols ∧ lift (support d) ≤ d := by
    rw [strict_nil p r,r];exact and_iff_right t
  by_cases z : strictSupport d = []
  · exact iff_of_true (.inl (k.mp z)) (.inl z)
  have f := (strict_full p r).resolve_left z
  have j : leaf a.val.val := by
    refine ⟨t,fun u => z ?_⟩
    rw [f,u];rfl
  rw [Reached,or_iff_right (mt k.mpr z),or_iff_right z,r,crosses s j]
  apply exists_congr;intro e
  apply and_congr_right;intro h
  constructor
  · intro l
    rw [strictSupport,r];exact above_le (epsilon s h).1 t l
  intro l
  rw [f] at l
  have q : above d (letters e.val.val) ≤ letters e.val.val :=
    le_of_not_gt (List.takeWhile_prefix _).le
  exact le_of_not_gt fun v => (l.trans q).not_gt (letters_strict (epsilon s h).1 t v)

theorem formula (p : Supplied d) (n : Native (support d)) (s : Standard d)
    (u : Upper d) (k : Reached d) : LeafFormula Occurs d := by
  obtain ⟨a,r⟩ := n
  refine ⟨fun e h => ⟨epsilon s h,(absent p.1.1 h).1,bounded p r s u h⟩,?_⟩
  rcases (attained p r s).mp k with z|⟨e,h,l⟩
  · exact .inl z
  exact .inr ⟨e,h,l.antisymm (bounded p r s u h)⟩

theorem upper_of_bound (p : Supplied d) (h : ∀ v ∈ names d, v ≤ best d) : Upper d :=
  fun _ m => (h _ m).trans_lt (material_lt p)

theorem above_admission (p : Supplied d) (r : support d = a.val.val) (g : Admission a b d) :
    strictSupport d ++ [d] ≤ letters b.val.val := by
  obtain ⟨c,k⟩ := (p.1.shifted (a.val.val.cols.length-1)).start
  have f : b.val.val.cols = a.val.val.cols ++ doubleRoot :: c := by rw [g.2.2,adjoin,Tree.cols,k]
  obtain ⟨h,y⟩ := admitted_front p.1 g
  have t : doubles b.val.val = doubles a.val.val ++ d ::
      (((sites (a.val.val.cols.length+1) c).map (scanAt b.val.val)).filter isDouble) := by
    rw [doubles,← scan_blocks ((strong_raw _).mp g.2.1.1).1,
      scan_append ((strong_raw _).mp g.1).1 f rfl,List.filter_append,scan_site (double_at h),y,
      List.filter_cons,if_pos p.1.1];rfl
  have pre (xs ys : List Forest) : xs ++ [d] ≤ xs ++ d :: ys := by
    exact le_of_not_gt (show xs ++ [d] <+: xs ++ d :: ys from ⟨ys,by simp⟩).le
  rcases strict_full p r with z|z
  · rw [z,List.nil_append]
    have m := doubles_sub (x:=b) (d:=d) (by rw [t];simp)
    have q := letters_order ((strong_raw _).mp g.2.1.1).1
    generalize letters b.val.val = xs at *
    cases xs with
    | nil => contradiction
    | cons x xs =>
      have le : d ≤ x := (List.mem_cons.mp m).elim Eq.le ((List.pairwise_cons.mp q).1 _)
      rcases le.eq_or_lt with rfl|l
      · exact List.cons_le_cons _ (le_of_not_gt (List.not_lt_nil _))
      exact le_of_lt (List.Lex.rel l)
  rw [z,letters,letters,t,← cut_len,← cut_len,admitted_high p.1 g]
  split
  · generalize doubles a.val.val = ds
    cases ds with
    | cons x xs =>
      rw [prepend,List.cons_append,prepend];split
      · exact List.cons_le_cons _ (List.cons_le_cons _ (pre xs _))
      exact List.cons_le_cons _ (pre xs _)
    | nil =>
      rw [List.nil_append,prepend,prepend];split
      · exact List.cons_le_cons _ (List.cons_le_cons _ (le_of_not_gt (List.not_lt_nil _)))
      next m => exact le_of_lt (List.Lex.rel (lt_of_not_ge m))
  exact pre _ _

theorem strict_desc (p : Supplied d) (r : support d = a.val.val) :
    Desc (strictSupport d ++ [d]) := by
  have t : Strong a.val.val := r ▸ p.strong
  have f := letters_order ((strong_raw _).mp t).1
  rw [strictSupport,r,Desc,List.pairwise_append]
  refine ⟨f.sublist (List.takeWhile_prefix _).sublist,by simp,?_⟩
  intro x m y h
  obtain rfl := List.mem_singleton.mp h
  generalize letters a.val.val = xs at m
  clear f
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    rw [List.takeWhile_cons] at m
    split at m
    · next z =>
      rcases List.mem_cons.mp m with rfl|m
      · exact le_of_lt (of_decide_eq_true z)
      exact ih m
    contradiction

theorem formula_iff (p : Supplied d) (r : support d = a.val.val) (g : Admission a b d)
    (s : Standard d) : LeafFormula Occurs d ↔ Upper d ∧ Reached d := by
  refine ⟨fun h => ⟨?_,(attained p r s).mpr (h.2.imp_right ?_)⟩,fun h => formula p ⟨a,r⟩ s h.1 h.2⟩
  · unfold Upper;rw [r,← g.2.2,under_iff s g.2.1]
    intro e m
    obtain ⟨l,f,k⟩ := h.1 _ m
    rw [scan_letters ((strong_raw _).mp l.1).1,scan_letters ((strong_raw _).mp g.2.1.1).1]
    exact ((strict_compare (strict_desc p r) f).mpr k).trans_le (above_admission p r g)
  rintro ⟨e,m,t⟩;exact ⟨e,m,t.le⟩

theorem image_iff (n : w ≠ []) (p : ∀ d ∈ w, Supplied d) (v : ValidSupports w)
    (j : ∀ d ∈ w, Pasting d) (s : ∀ d ∈ w, Standard d) (u : ∀ d ∈ w, Upper d)
    (k : ∀ d ∈ w, Reached d) : Image w ↔ Desc w ∧ LeafTest Occurs w := by
  rw [strict_image n v j,and_iff_right p]
  exact and_congr_right fun o => leaf_test o fun d m => formula (p d m) (v d m) (s d m) (u d m) (k d m)
end R5ZBTZone
