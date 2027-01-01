import R5ZSupportBTRead

/-! 对实际最大材料，以如下首个严格不足的位置刻画 C++ 的根块截断。 -/
set_option maxHeartbeats 1800000
namespace R5ZSupportBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan
open R5WReselectReview (Cut)
variable {x y : Cut} {F G d : Forest} {i : ℕ} {bs cs : List Column} {c : Column}

theorem mapped_shift (l : 0 < i) (f : Forest) :
    Tree.map (down i) (shift 1 (i-1) f) = f := by
  rw [shift,treeMap_map,show down i ∘ shiftVal 1 (i-1) = id by
    funext n;simp only [Function.comp_apply,down,shiftVal,id_eq];split_ifs <;> omega,treeMap_id]

theorem read_site (g : Gap F) (l : 0 < i) (e : F.cols.drop i = c::cs)
    (h : stays 1 c = false) (nz : c ≠ []) :
    shift 1 (i-1) (scanAt F i) = Tree.node (c :: segment 1 cs) := by
  have a : ChildAt F i := ⟨_,by rw [← List.head?_drop,e];rfl,(child_iff nz).mpr h⟩
  have t := g _ a
  have y : trim (tailAt F i) = shift 1 (i-1) (trim ((tailAt F i).map (down i))) := by
    rw [← trim_shift,t]
  rw [scanAt,y,mapped_shift l,← y,tailAt,e];rfl

def Enough (d F : Forest) (i : ℕ) := shift 1 (i-1) d ≤ tailAt F i

def kept (d F : Forest) (i : ℕ) (cs : List Column) :=
  segment 1 cs ++ emit (i+(segment 1 cs).length)
    (((sites i cs).map (scanAt F)).takeWhile (fun a => decide (d ≤ a)))

theorem more (p : DoubleBlock d) (e : F.cols.drop i = c :: cs) (h : stays 1 c = true) : Enough d F i := by
  obtain ⟨ds,r⟩ := (p.shifted (i-1)).start
  have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  rw [Enough,tailAt,e,← id (shift _ _ _),r,board_le]
  apply le_of_lt;apply List.Lex.rel
  by_contra! z;exact Bool.noConfusion (stays_mono z h)

theorem kept_cons (p : DoubleBlock d) (g : Gap F) (l : 0 < i) (e : F.cols.drop i = c :: cs) :
    (Enough d F i ∧ kept d F i (c :: cs) = c :: kept d F (i+1) cs) ∨
    (¬Enough d F i ∧ kept d F i (c :: cs) = []) := by
  have y : segment 1 (c :: cs) = if stays 1 c then c :: segment 1 cs else [] := by
    rw [segment,List.takeWhile_cons];rfl
  by_cases h : stays 1 c = true
  · refine .inl ⟨more p e h,?_⟩
    rw [kept,kept,y,if_pos h,List.length_cons,sites_cons,if_pos h,List.cons_append,
      show ∀ j, i+(j+1)=i+1+j by intro j;omega]
  have z : kept d F i (c :: cs) = emit i ((scanAt F i :: (sites (i+1) cs).map (scanAt F)).takeWhile
      (fun a => decide (d ≤ a))) := by
    rw [kept,y,if_neg h,List.length_nil,Nat.add_zero,sites_cons,if_neg h,List.map_cons,List.nil_append]
  have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  by_cases nz : c = []
  · subst c;obtain ⟨ds,r⟩ := (p.shifted (i-1)).start
    obtain ⟨t,b⟩ := p.start
    have v : scanAt F i < d := by
      rw [scanAt,tailAt,e,trim,Tree.cols,Tree.map,← id d,b,board_lt];exact List.Lex.rel List.Lex.nil
    refine .inr ⟨?_,by rw [z,List.takeWhile_cons,if_neg (by simpa using v)];rfl⟩
    rw [Enough,not_le,tailAt,e,← id (shift _ _ _),r,board_lt];exact List.Lex.rel List.Lex.nil
  have u := read_site g l e (Bool.eq_false_iff.mpr h) nz
  have k : trim (tailAt F i) = shift 1 (i-1) (scanAt F i) := by rw [u,tailAt,e];rfl
  by_cases b : d ≤ scanAt F i
  · refine .inl ⟨?_,?_⟩
    · apply le_trans (shift_le_shift_D3 _ _ b)
      rw [u,tailAt,e,board_le]
      exact List.cons_le_cons _ (le_of_not_gt ((List.takeWhile_prefix (stays 1) (l:=cs)).map tokens).le)
    have len := width_shift (scanAt F i) (i-1)
    rw [u,Tree.cols,List.length_cons] at len
    rw [z,List.takeWhile_cons,if_pos (decide_eq_true b),emit_cons,u,Tree.cols,← len,
      List.cons_append,show ∀ j, i+(j+1)=i+1+j by intro j;omega];rfl
  refine .inr ⟨?_,by rw [z,List.takeWhile_cons,if_neg (by simpa using b)];rfl⟩
  intro r
  have t := trim_mono (show shift 1 (i-1) d ≤ tailAt F i from r)
  rw [(p.shifted _).trim_self,k] at t
  exact t.not_gt ((shift_lt_shift _ _).mpr (lt_of_not_ge b))

theorem first_stop (p : DoubleBlock d) (g : Gap F) (l : 0 < i) (e : F.cols.drop i = cs) :
    let k := i + (kept d F i cs).length
    kept d F i cs <+: cs ∧ ¬Enough d F k ∧ ∀ j, i ≤ j → j < k → Enough d F j := by
  induction cs generalizing i with
  | nil =>
    obtain ⟨ds,r⟩ := (p.shifted (i-1)).start
    have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
    refine ⟨List.prefix_refl _,?_,fun j u h => (h.not_ge u).elim⟩
    change ¬Enough d F i
    rw [Enough,not_le,tailAt,e,← id (shift _ _ _),r,board_lt];exact List.Lex.nil
  | cons c cs ih =>
    dsimp only
    rcases kept_cons p g l e with ⟨a,b⟩|⟨a,b⟩
    · obtain ⟨⟨u,w⟩,z,y⟩ := ih (i:=i+1) (by omega) (by rw [← List.drop_drop,e];rfl)
      rw [b,List.length_cons,show i+((kept d F (i+1) cs).length+1)=i+1+(kept d F (i+1) cs).length by omega]
      refine ⟨⟨u,congrArg (c :: ·) w⟩,z,?_⟩
      intro j q t;rcases q.eq_or_lt with rfl|q;exact a;exact y j q t
    rw [b,List.length_nil,Nat.add_zero]
    exact ⟨List.nil_prefix,a,fun j t w => (w.not_ge t).elim⟩

theorem cut_spec (p : DoubleBlock d) (g : Gap F) (h : Start F) :
    let a := floorAt d F
    a.cols <+: F.cols ∧ ¬Enough d F a.cols.length ∧ ∀ j, 0 < j → j < a.cols.length → Enough d F j := by
  obtain ⟨cs,e⟩ := List.head?_eq_some_iff.mp h.1
  have u := h.2;rw [e,List.tail_cons] at u
  have r := first_stop (i:=1) p g (by decide) (cs:=cs) (by rw [e];rfl)
  have z : (floorAt d F).cols = [] :: kept d F 1 cs := by
    rw [floorAt,Tree.cols,scanBlocks,e,List.tail_cons,kept,u,List.nil_append];rfl
  dsimp only
  rw [z,List.length_cons,Nat.add_comm _ 1,e]
  obtain ⟨⟨t,b⟩,y⟩ := r
  exact ⟨⟨t,congrArg ([] :: ·) b⟩,y⟩

theorem cut_sufficient (p : DoubleBlock d) (g : Gap F) (h : Start F) : F < adjoin (floorAt d F) d := by
  obtain ⟨⟨t,b⟩,l,_⟩ := cut_spec p g h
  rw [Enough,not_le,tailAt,← b,List.drop_left] at l
  have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  conv_lhs => rw [← id F,← b]
  rw [adjoin,board_lt]
  apply prepend_columns
  rw [← board_lt,id];exact l

theorem cut_le (p : DoubleBlock d) (g : Gap F) (h : Start F)
    (nz : 0 < G.cols.length) (t : F < adjoin G d) : floorAt d F ≤ G := by
  obtain ⟨a,_,k⟩ := cut_spec p g h
  have id (B : Forest) : Tree.node B.cols = B := by cases B;rfl
  by_contra! e
  have l : board G.cols < board (floorAt d F).cols := by rw [← board_lt,id,id];exact e
  rw [← id F,adjoin,board_lt] at t
  obtain ⟨cs,b,y⟩ := board_interval (l.le.trans (le_of_not_gt (a.map tokens).le)) t
  have z : G.cols.length < (floorAt d F).cols.length := by
    by_contra! u
    have j := (List.prefix_append G.cols cs).trans (show G.cols ++ cs <+: F.cols from b ▸ List.prefix_refl _)
    have v : (floorAt d F).cols <+: G.cols := by
      rcases List.prefix_or_prefix_of_prefix a j with v|v
      · exact v
      exact (v.eq_of_length (v.length_le.antisymm u)).symm ▸ List.prefix_refl _
    exact (v.map tokens).le l
  have m := k _ nz z
  rw [Enough,tailAt,b,List.drop_left] at m
  exact m.not_gt (by rw [← board_lt,id] at y;exact y)

theorem support_min (p : DoubleBlock d) (h : Admission x y d) :
    (support d).cols <+: (best d).cols ∧ best d < adjoin (support d) d ∧
    ∀ G : Forest, 0 < G.cols.length → best d < adjoin G d → support d ≤ G := by
  obtain ⟨g,b⟩ := best_shape h
  exact ⟨(cut_spec p g b).1,cut_sufficient p g b,fun _ l t => cut_le p g b l t⟩

theorem support_necessary (p : DoubleBlock d) (h : Admission x y d) : support d ≤ x.val.val :=
  (support_min p h).2.2 _ (width_pos (R5Global.Ordinary.positive ((strong_raw _).mp h.1).1))
    (by rw [← h.2.2];exact best_strict p h)
end R5ZSupportBT
