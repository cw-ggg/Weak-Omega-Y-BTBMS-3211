import R5ZFanRoots

/-! 双裸字母的切口是第一枚完整双裸，左右恰给全高前缀和双裸块串。 -/
set_option maxHeartbeats 1350000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5Global R5Global.Layers
open R5TriProbe (R)
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys
variable {x : Cut} {E : Forest} {i j : ℕ} {cs ds : List Column}

def cut (E : Forest) := E.cols.idxOf doubleRoot
def high (E : Forest) : Forest := .node (E.cols.take (cut E))
def isDouble (d : Forest) := decide (d.cols.head? = some doubleRoot)
def doubles (E : Forest) := (blocks E).filter isDouble

theorem sorted (h : Ordinary.Clean x) : (doubles x.val.val).Pairwise (fun a b => b ≤ a) :=
  (sorted_blocks h).filter _

theorem front (a : ChildAt x.val.val i) :
    isDouble (block x.val.val i) = true ↔ x.val.val.cols[i]? = some doubleRoot := by
  rw [isDouble,decide_eq_true_eq]
  obtain ⟨c,e,h⟩ := a
  obtain ⟨l,g⟩ := List.getElem?_eq_some_iff.mp e
  have z := raw_block (x:=x) (i:=i) (cs:=x.val.val.cols.drop (i+1))
    (by rw [List.drop_eq_getElem_cons l,g]) h
  constructor
  · intro m
    have t := congrArg (fun f : Forest => f.cols.head?) z
    obtain ⟨w,b⟩ := List.head?_eq_some_iff.mp m
    generalize block x.val.val i = d at t b
    obtain ⟨u⟩ := d
    change u = _ at b
    rw [b,ker_shift_node,List.map_cons,double_shift] at t
    exact e.trans (congrArg some (Option.some.inj t).symm)
  intro m
  rw [block,trim,normal_cons m,Tree.cols]
  change some (Tree.mapCol _ doubleRoot) = _
  simp [doubleRoot,lowRoot,Tree.mapCol,Tree.empty,Tree.map,Tree.mapCols]

theorem cut_spec (E : Forest) : doubleRoot ∉ (high E).cols ∧
    (E.cols.drop (cut E) = [] ∨ ∃ us, E.cols.drop (cut E) = doubleRoot :: us) := by
  by_cases h : doubleRoot ∈ E.cols
  · obtain ⟨a,b,t,n⟩ := Eps.split h
    have z : cut E = a.length := by rw [cut,t,List.idxOf_append_of_notMem n];simp
    rw [high,Tree.cols,z,t,List.take_left,List.drop_left]
    exact ⟨n,.inr ⟨_,rfl⟩⟩
  rw [high,Tree.cols,cut,List.idxOf_eq_length_iff.mpr h,List.take_length,List.drop_length]
  exact ⟨h,.inl rfl⟩

theorem cut_pos (h : Ordinary.Clean x) : 0 < cut x.val.val := by
  obtain ⟨_,e,_⟩ := clean_cols h
  simp [cut,e,doubleRoot,lowRoot]

theorem high_spec (s : Strong x.val.val) :
    ∃ a : Cut, high x.val.val = a.val.val ∧ Strong a.val.val ∧ R a ≤ R x ∧
      doubleRoot ∉ a.val.val.cols := by
  have p := cut_pos ((strong_raw _).mp s).1
  have n : x.val.val.cols.take (cut x.val.val) ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_take,min_eq_left (show cut x.val.val ≤ _ from List.idxOf_le_length)]
    exact p
  obtain ⟨a,f,k,l⟩ := strong_prefix s (List.take_append_drop (cut x.val.val) _).symm n
  exact ⟨a,f.symm,k,l,by rw [f];exact (cut_spec x.val.val).1⟩

theorem sites_append (i : ℕ) (cs ds : List Column) :
    sites i (cs ++ ds) = sites i cs ++ sites (i+cs.length) ds := by
  induction cs generalizing i with
  | nil => simp [sites]
  | cons c cs ih =>
    rw [List.cons_append,sites_cons,sites_cons,ih,List.length_cons,show i+(cs.length+1) = i+1+cs.length by omega]
    split <;> rfl

theorem site_lt (m : j ∈ sites i cs) : j < i + cs.length := by
  induction cs generalizing i with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.length_cons]
    rw [sites_cons] at m
    split at m
    · have := ih m;omega
    rcases List.mem_cons.mp m with rfl|m
    · omega
    have := ih m;omega

theorem site_double (s : Strong x.val.val) (a : ChildAt x.val.val i) :
    isDouble (block x.val.val i) = true ↔ cut x.val.val ≤ i := by
  rw [front a]
  constructor
  · intro e
    by_contra! r
    exact (cut_spec x.val.val).1 (List.mem_of_getElem? (i:=i) (by
      rw [high,Tree.cols,List.getElem?_take_of_lt r];exact e))
  intro l
  have t : x.val.val.cols[cut x.val.val]? = some doubleRoot := by
    obtain ⟨c,m,_⟩ := a
    exact List.getElem?_idxOf (List.idxOf_lt_length_iff.mp (l.trans_lt (List.getElem?_eq_some_iff.mp m).1))
  rcases l.eq_or_lt with rfl|k
  · exact t
  exact double_after s t a k

theorem cut_len (E : Forest) : (high E).cols.length = cut E := by
  rw [high,Tree.cols,List.length_take,cut,min_eq_left List.idxOf_le_length]

theorem cut_sites (h : Ordinary.Clean x) : sites 1 x.val.val.cols.tail =
    sites 1 (high x.val.val).cols.tail ++ sites (cut x.val.val) (x.val.val.cols.drop (cut x.val.val)) := by
  have p := cut_pos h
  have n : (high x.val.val).cols ≠ [] := List.length_pos_iff.mp ((cut_len _).symm ▸ p)
  have u : x.val.val.cols.tail = (high x.val.val).cols.tail ++ x.val.val.cols.drop (cut x.val.val) := by
    rw [← List.tail_append_of_ne_nil n,high,Tree.cols,List.take_append_drop]
  rw [u,sites_append,List.length_tail,cut_len,Nat.add_sub_of_le p]

theorem cut_doubles (s : Strong x.val.val) : doubles x.val.val =
    (sites (cut x.val.val) (x.val.val.cols.drop (cut x.val.val))).map (block x.val.val) := by
  have h := ((strong_raw _).mp s).1
  obtain ⟨_,e,n⟩ := clean_cols h
  have u (i : ℕ) (m : i ∈ sites 1 x.val.val.cols.tail) : ChildAt x.val.val i :=
    ((sites_mem (E:=x.val.val) (i:=1) (by rw [List.drop_one]) (by rw [e];exact n)).mp m).2
  rw [cut_sites h] at u
  rw [doubles,blocks,List.filter_map,cut_sites h,List.filter_append]
  have k : 1 + (high x.val.val).cols.tail.length = cut x.val.val := by
    rw [List.length_tail,cut_len,Nat.add_sub_of_le (cut_pos h)]
  congr 1
  rw [List.filter_eq_nil_iff.mpr (fun i m => by
    rw [Function.comp_apply,site_double s (u i (List.mem_append_left _ m))]
    exact (site_lt m |>.trans_eq k).not_ge),List.nil_append]
  exact List.filter_eq_self.mpr (fun i m => (site_double s (u i (List.mem_append_right _ m))).mpr
    ((sites_increasing _ _).1 _ m))

theorem cut_emit (s : Strong x.val.val) : emit (cut x.val.val) (doubles x.val.val) =
    x.val.val.cols.drop (cut x.val.val) := by
  have h := ((strong_raw _).mp s).1
  have n : [] ∉ x.val.val.cols.drop (cut x.val.val) := by
    obtain ⟨_,e,k⟩ := clean_cols h
    rw [← Nat.add_sub_of_le (cut_pos h),← List.drop_drop,List.drop_one,e,List.tail_cons]
    exact fun u => k (List.mem_of_mem_drop u)
  have g := emit_sites (x:=x) (i:=cut x.val.val) rfl n
  have z : segment 1 (x.val.val.cols.drop (cut x.val.val)) = [] := by
    rcases (cut_spec x.val.val).2 with t|⟨cs,t⟩ <;> rw [t] <;> rfl
  rw [z,List.length_nil,Nat.add_zero,List.nil_append,← cut_doubles s] at g
  exact g

theorem rebuild (s : Strong x.val.val) : Tree.node ((high x.val.val).cols ++
    emit (high x.val.val).cols.length (doubles x.val.val)) = x.val.val := by
  rw [cut_len,cut_emit s,high,Tree.cols,List.take_append_drop]
  cases x.val.val;rfl

end R5ZFan
