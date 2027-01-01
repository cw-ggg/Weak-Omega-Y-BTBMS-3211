import R5ZStableScanYRoots
set_option autoImplicit false
namespace R5ZStableScanY
open R5Z R5Z.OY
variable {X : Type}

/-- 列表头为栈顶。同一父的严格小项才弹出。 -/
def push (parent : X → ℕ) (lt : X → X → Bool) (stack : List X) (v : X) :=
  v :: stack.dropWhile (fun u => parent u == parent v && lt u v)

def group (parent : X → ℕ) (lt : X → X → Bool) (xs : List X) :=
  (xs.foldl (push parent lt) []).reverse

section
variable [LinearOrder X] {p : X → ℕ} {lt : X → X → Bool} {xs : List X} {x : X}

theorem pop (d : Desc xs) (e : ∀ a ∈ xs, (p a == p x && lt a x) = true ↔ a < x) :
    push p lt xs.reverse x = (credit xs [x]).reverse := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [push,List.reverse_cons,credit]
    split
    next b =>
      rw [List.dropWhile_append_of_pos (fun y h => (e y (List.mem_cons_of_mem _
        (List.mem_reverse.mp h))).mpr ((d.le (List.mem_reverse.mp h)).trans_lt b))]
      rw [List.dropWhile_cons,if_pos ((e a List.mem_cons_self).mpr b)];rfl
    next b =>
      have n := mt (e a List.mem_cons_self).mp b
      rw [List.dropWhile_append,List.reverse_cons,←ih d.tail (fun y t => e y (.tail _ t)),push]
      split
      next h => rw [List.isEmpty_iff.mp h,List.dropWhile_cons,if_neg n];rfl
      rfl

theorem group_eq (d : xs.Pairwise (fun a b => p b ≤ p a))
    (test : ∀ a b, p b ≤ p a → ((p a == p b && lt a b) = true ↔ a < b)) :
    group p lt xs = reduce xs := by
  suffices xs.foldl (push p lt) [] = (reduce xs).reverse by rw [group,this,List.reverse_reverse]
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    obtain ⟨s,_,z⟩ := List.pairwise_append.mp d
    rw [List.foldl_append,ih s,List.foldl_cons,List.foldl_nil,reduce_split]
    apply pop (reduce_desc xs)
    intro a h
    exact test a b (z a (Fee.reduced_mem h) b List.mem_cons_self)
end

/-- 对已按父分段的真实费符号，栈算法与收费层的右归约一致。 -/
theorem pay_group (xs : List Payment)
    (d : xs.Pairwise (fun a b => (ofLex b).1 ≤ (ofLex a).1)) :
    group (fun a => (ofLex a).1) (fun a b => decide ((ofLex a).2 < (ofLex b).2)) xs = reduce xs := by
  refine group_eq d ?_
  intro a b h
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Prod.Lex.lt_iff,or_iff_right h.not_gt]

abbrev Y := List ℕ
abbrev YTree := R5ZTipStruct.Tree Y
abbrev YTip := R5ZTipStruct.Tip Y
abbrev YPacket := R5ZTipStruct.Packet Y

def grade : R5ZTipStruct.Tree X → ℕ
  | .mk t _ => t.k

def charged (j : ℕ) (cs : List (ℕ × R5ZTipStruct.Packet X)) :
    R5ZTipStruct.Packet X → R5ZTipStruct.Tree X
  | .mk ks v =>
    let high := fun t => decide (2*j+1 < grade t)
    .mk (.odd j cs (ks.takeWhile high)) (.mk (ks.dropWhile high) v)

def join : R5ZTipStruct.Tree X → Option (ℕ × List (ℕ × R5ZTipStruct.Packet X) × R5ZTipStruct.Packet X)
  | .mk (.odd j cs h) (.mk l v) => some (j,cs,.mk (h ++ l) v)
  | _ => none

theorem split_back (j : ℕ) (cs : List (ℕ × R5ZTipStruct.Packet X)) (p : R5ZTipStruct.Packet X) :
    grade (charged j cs p) = 2*j+1 ∧ join (charged j cs p) = some (j,cs,p) := by
  cases p
  simp only [charged,grade,R5ZTipStruct.Tip.k,join,List.takeWhile_append_dropWhile,and_self]

theorem split_spec (j : ℕ) (cs : List (ℕ × R5ZTipStruct.Packet X)) (ks : List (R5ZTipStruct.Tree X)) (v : X) :
    ∃ h l, charged j cs (.mk ks v) = .mk (.odd j cs h) (.mk l v) ∧ h ++ l = ks ∧
      (∀ t ∈ h, 2*j+1 < grade t) ∧ ∀ t z, l = t::z → grade t ≤ 2*j+1 := by
  let k := fun t : R5ZTipStruct.Tree X => decide (2*j+1 < grade t)
  refine ⟨_,_,rfl,List.takeWhile_append_dropWhile,?_,?_⟩
  · exact fun t m => of_decide_eq_true (List.all_eq_true.mp (List.all_takeWhile (l:=ks) (p:=k)) t m)
  intro t z e
  have n := List.head?_dropWhile_not k ks
  rw [show ks.dropWhile k = _ from e] at n
  exact le_of_not_gt fun h => (Bool.eq_false_iff.mp n) (decide_eq_true h)
end R5ZStableScanY
