import R5ZFanSibling

/-! `letters.cpp` 根块扫描与逐字回装。 -/
set_option maxHeartbeats 1350000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5Global.Ordinary (Clean)
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys
variable {x : Cut} {E : Forest} {i j : ℕ} {cs ds : List Column} {c : Column}

def sites (i : ℕ) (cs : List Column) : List ℕ :=
  cs.foldr (fun c k j => if stays 1 c then k (j+1) else j :: k (j+1)) (fun _ => []) i

theorem sites_cons (i : ℕ) (c : Column) (cs : List Column) : sites i (c :: cs) =
    if stays 1 c then sites (i+1) cs else i :: sites (i+1) cs := rfl

def blocks (E : Forest) := (sites 1 E.cols.tail).map (block E)

def emit (i : ℕ) (xs : List Forest) : List Column :=
  xs.foldr (fun d k j => (shift 1 (j-1) d).cols ++ k (j+d.cols.length)) (fun _ => []) i

theorem emit_cons (i : ℕ) (d : Forest) (xs : List Forest) : emit i (d :: xs) =
    (shift 1 (i-1) d).cols ++ emit (i+d.cols.length) xs := rfl

theorem child_iff (e : c ≠ []) : Child c ↔ stays 1 c = false := by
  cases c with
  | nil => contradiction
  | cons a cs =>
    obtain ⟨p,h⟩ := a
    simp [Child,stays]

theorem trim_shift (k : ℕ) (E : Forest) : trim (shift 1 k E) = shift 1 k (trim E) := by
  have b : stays 1 ∘ Tree.mapCol (shiftVal 1 k) = stays 1 := by
    funext c
    cases c with
    | nil => rfl
    | cons a cs =>
      obtain ⟨p,h⟩ := a
      change decide (1 ≤ shiftVal 1 k p) = decide (1 ≤ p)
      have z : 1 ≤ shiftVal 1 k p ↔ 1 ≤ p := by rw [shiftVal];split <;> omega
      simp only [z]
  cases E
  rw [trim,trim,ker_shift_node,ker_shift_node,Tree.cols,Tree.cols,← List.map_take,← List.map_tail,
    segment,List.takeWhile_map,b,List.map_append];rfl

theorem raw_block (e : x.val.val.cols.drop i = c :: cs) (h : Child c) :
    shift 1 (i-1) (block x.val.val i) = Tree.node (c :: segment 1 cs) := by
  have d : ChildAt x.val.val i := ⟨_,by rw [← List.head?_drop,e];rfl,h⟩
  rw [block,← trim_shift,d.restore,tailAt,e];rfl

theorem sites_mem (e : E.cols.drop i = cs) (s : [] ∉ cs) :
    j ∈ sites i cs ↔ i ≤ j ∧ ChildAt E j := by
  induction cs generalizing i with
  | nil =>
    refine iff_of_false (by simp [sites]) ?_
    rintro ⟨l,c,k,_⟩
    have := (List.getElem?_eq_some_iff.mp k).1
    have z := congrArg List.length e
    rw [List.length_drop,List.length_nil] at z;omega
  | cons c cs ih =>
    have a : E.cols[i]? = some c := by rw [← List.head?_drop,e];rfl
    have d : ChildAt E i ↔ stays 1 c = false := by simp [ChildAt,a,child_iff (show c ≠ [] from fun v => s (by rw [v];simp))]
    have k : E.cols.drop (i+1) = cs := by rw [← List.drop_drop,e];rfl
    have v := ih k (fun h => s (.tail _ h))
    rw [sites_cons]
    by_cases t : i = j
    · subst j;rw [d];split <;> simp_all
    split <;> simp [v,Ne.symm t,show i+1 ≤ j ↔ i ≤ j by omega]

theorem sites_increasing (i : ℕ) (cs : List Column) :
    (∀ j ∈ sites i cs, i ≤ j) ∧ (sites i cs).Pairwise (· < ·) := by
  induction cs generalizing i with
  | nil => simp [sites]
  | cons c cs ih =>
    obtain ⟨u,k⟩ := ih (i+1)
    have m : ∀ j ∈ sites (i+1) cs, i ≤ j := fun j h => Nat.le_of_succ_le (u j h)
    rw [sites_cons];split
    · exact ⟨m,k⟩
    exact ⟨List.forall_mem_cons.mpr ⟨le_rfl,m⟩,List.pairwise_cons.mpr ⟨u,k⟩⟩

theorem sites_order (e : x.val.val.cols.drop i = cs) (s : [] ∉ cs) :
    ((sites i cs).map (block x.val.val)).Pairwise (fun a b => b ≤ a) := by
  rw [List.pairwise_map]
  apply (sites_increasing i cs).2.imp_of_mem
  exact fun a b t => block_le ((sites_mem e s).mp a).2 ((sites_mem e s).mp b).2 t

theorem sorted_blocks (h : Clean x) : (blocks x.val.val).Pairwise (fun a b => b ≤ a) := by
  obtain ⟨cs,e,s⟩ := clean_cols h
  exact sites_order (by rw [List.drop_one] : x.val.val.cols.drop 1 = x.val.val.cols.tail)
    (by rw [e];exact s)

theorem width_shift (E : Forest) (i : ℕ) : (shift 1 i E).cols.length = E.cols.length := by
  cases E;rw [ker_shift_node,Tree.cols,Tree.cols,List.length_map]

theorem emit_sites (e : x.val.val.cols.drop i = cs) (s : [] ∉ cs) :
    segment 1 cs ++ emit (i + (segment 1 cs).length) ((sites i cs).map (block x.val.val)) = cs := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    have n : c ≠ [] := fun v => s (by rw [v];simp)
    have k : x.val.val.cols.drop (i+1) = cs := by rw [← List.drop_drop,e];rfl
    have d := ih k (fun v => s (.tail _ v))
    rw [segment,List.takeWhile_cons,sites_cons]
    split
    · rw [List.cons_append,List.length_cons,show ∀ u, i+(u+1) = i+1+u by intro u;omega]
      exact congrArg (c :: ·) d
    next g =>
      have w := raw_block e ((child_iff n).mpr (Bool.eq_false_iff.mpr g))
      have l := width_shift (block x.val.val i) (i-1)
      rw [w,Tree.cols,List.length_cons] at l
      rw [List.map_cons,List.length_nil,Nat.add_zero,List.nil_append,emit_cons,w,Tree.cols,
        ← l,List.cons_append,show ∀ u, i+(u+1) = i+1+u by intro u;omega,d]

theorem root_first (h : Clean x) (e : x.val.val.cols = [] :: c :: cs) : Child c := by
  have b : c ≠ [] := by
    obtain ⟨_,w,t⟩ := clean_cols h
    obtain rfl := (List.cons.inj (w.symm.trans e)).2
    exact fun l => t (by rw [l];simp)
  cases c with
  | nil => contradiction
  | cons a ys =>
    obtain ⟨p,v⟩ := a
    have k : (parents x.val.val (outer 1))[0]? = some p := by
      rw [parents,outer,Tree.colAt,Tree.forestAt,Option.bind_some,e];rfl
    have l := parent_lt (std_inL x.val.property).1 k
    rw [outer_num] at l
    exact ⟨_,_,by rw [show p = 0 by omega]⟩

theorem emit_blocks (h : Clean x) : Tree.node ([] :: emit 1 (blocks x.val.val)) = x.val.val := by
  obtain ⟨cs,e,s⟩ := clean_cols h
  have a : segment 1 cs = [] := by
    cases cs with
    | nil => rfl
    | cons c cs => rw [segment,List.takeWhile_cons,(child_iff (fun t => s (by rw [t];simp))).mp
        (root_first h e)];rfl
  have t := emit_sites (x:=x) (i:=1) (by rw [e];rfl) s
  rw [a,List.nil_append,List.length_nil,Nat.add_zero] at t
  rw [blocks,e,List.tail_cons,t,← e];cases x.val.val;rfl
end R5ZFan
