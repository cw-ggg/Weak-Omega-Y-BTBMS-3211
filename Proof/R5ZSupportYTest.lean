import R5ZSupportYStrict
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}
variable {bs cs left right : Blocks}

def above (d : Word) (cs : Blocks) := cs.takeWhile (d < ·)

theorem InZone.small (h : InZone d s) : len s ≤ d.length := by
  obtain ⟨m,v,k,t,y,u⟩ := h
  have w := u.bound.2.2
  rw [y,List.length_cons,List.length_cons,unbias,List.length_map] at w
  exact w.trans (scan_zone k).size

theorem InZone.omit (h : InZone d s) (q : Letters s cs) : d ∉ cs := by
  intro m
  have b := h.small
  obtain ⟨_,_,_,_,_,z⟩ := h
  obtain ⟨u,_,w,g⟩ := any_witness z.bound.1 z.bound.2.1 q m
  have a : len u ≤ len s := g.length_le
  have := w.wide;omega

theorem nil_low (bs : Blocks) : ([] : Blocks) ≤ bs := by
  cases bs with
  | nil => exact le_rfl
  | cons => exact le_of_lt List.Lex.nil

theorem low_nil {bs : Blocks} : bs ≤ ([] : Blocks) ↔ bs = [] :=
  ⟨fun h => h.antisymm (nil_low _),fun h => h.le⟩

theorem cons_low {x y : Word} {bs cs : Blocks} : x :: bs ≤ y :: cs ↔ x < y ∨ x = y ∧ bs ≤ cs := by
  simp only [le_iff_lt_or_eq,List.cons_lt_cons_iff,List.cons.injEq];tauto


theorem cut_iff (e : d ∉ cs) (p : ∀ i ∈ left, d ≤ i) :
    Before cs (left ++ d :: right) ↔ above d cs ≤ left := by
  change cs < left ++ d :: right ↔ _
  unfold above
  induction left generalizing cs with
  | nil =>
    cases cs with
    | nil => exact iff_of_true List.Lex.nil le_rfl
    | cons i cs =>
      have a : i ≠ d := by rintro rfl;exact e List.mem_cons_self
      rw [List.nil_append,List.cons_lt_cons_iff,List.takeWhile_cons,low_nil]
      by_cases q : d < i
      · simp [q,q.not_gt,a]
      have z := (le_of_not_gt q).lt_of_ne a
      simp [q,z]
  | cons i left ih =>
    cases cs with
    | nil => exact iff_of_true List.Lex.nil (nil_low _)
    | cons j cs =>
      have q := p _ List.mem_cons_self
      rw [List.cons_append,List.cons_lt_cons_iff,List.takeWhile_cons];simp only [decide_eq_true_eq]
      split
      · rw [cons_low,ih (fun y => e (List.mem_cons_of_mem _ y))
          (fun _ y => p _ (List.mem_cons_of_mem _ y))]
      next b =>
        have a := (le_of_not_gt b).lt_of_ne (by rintro rfl;exact e List.mem_cons_self)
        exact iff_of_true (.inl (a.trans_le q)) (nil_low _)

def Test (bs : Blocks) := ∀ ⦃left d right⦄, bs = left ++ d :: right →
  ∀ ⦃s cs⦄, InZone d s → Letters s cs → above d cs ≤ left

theorem split_sorted (p : Sorted (left ++ d :: right)) : ∀ i ∈ left, d ≤ i := by
  intro i m
  exact le_of_not_gt ((List.pairwise_append.mp p).2.2 _ m _ List.mem_cons_self)

theorem test_iff (p : Sorted bs) : Test bs ↔ Below bs := by
  constructor
  · rintro b s cs ⟨_,m,h⟩ q
    obtain ⟨_,_,rfl⟩ := List.append_of_mem m
    exact (cut_iff (h.omit q) (split_sorted p)).mpr (b rfl h q)
  rintro b left d right rfl s cs h q
  exact (cut_iff (h.omit q) (split_sorted p)).mp (b ⟨_,List.mem_append_right _ List.mem_cons_self,h⟩ q)

theorem actual_test (p : Admissible bs) : Test bs := (test_iff p.2.1).mpr (necessary p)

def Code (s : Expr) (bs : Blocks) := (s.val = [1,2] ∧ bs = []) ∨
  (Strong s ∧ Relative s ∧ Letters s bs)

def UsedCut (d : Word) (bs : Blocks) := bs = [] ∨ ∃ s cs, InZone d s ∧ Letters s cs ∧ above d cs = bs

theorem first_code (p : Admissible (d :: bs)) (h : RunSupport d s) :
    ∃ cs, Code s cs ∧ above d cs = [] := by
  have k := (actual_level p).mp h
  rcases k.1 with z|⟨a,b,e,v,r⟩
  · exact ⟨[],.inl ⟨z,rfl⟩,rfl⟩
  have t := read_parts a.toStrong k (w:=[]) (by simp [Pieces]) (by simp)
  have y : s.val ≠ [1,2] := by intro g;have := a.wide;unfold len at this;rw [g] at this;contradiction
  refine ⟨[e],.inr ⟨a.toStrong,b,?_⟩,?_⟩
  · rw [Letters,t.1,t.2,if_neg y];exact ⟨_,v,rfl⟩
  change ¬d < e at r
  simp [above,r]

theorem strict_first (p : Admissible (d :: bs)) (h : RunSupport d s) :
    ∃ cs, Code s cs ∧ IsGreatest {w | UsedCut d w} (above d cs) := by
  obtain ⟨cs,k,y⟩ := first_code p h
  refine ⟨_,k,?_⟩
  rw [y];refine ⟨.inl rfl,?_⟩
  rintro w (rfl|⟨_,_,u,z,rfl⟩)
  · exact le_rfl
  exact actual_test p (left:=[]) rfl u z
end R5Z.Letter.SupportY
