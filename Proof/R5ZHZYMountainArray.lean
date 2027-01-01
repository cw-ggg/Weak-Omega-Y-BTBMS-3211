import R5ZHZYMountainCover
import R5ZFullPairRankPosition
/-! 以真实森林编码读出每个正列的末头价格。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZHZYMountain
open R5ZFullPairRank WordPrice R4Validity
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)

variable {k t j n i r q : ℕ} {B : Cut}

def line (k t j : ℕ) : Row := List.replicate (k+1) (j,S) ++ List.replicate t (j,e)

theorem cells {h : ℕ × Letter} (a : h ∈ line k t j) : h = (j,S) ∨ h = (j,e) := by
  rcases List.mem_append.mp a with x|x
  · exact .inl (List.mem_replicate.mp x).2
  exact .inr (List.mem_replicate.mp x).2

theorem line_read (k t j : ℕ) : readable (j+1) (line k t j) := by
  constructor
  · intro h a
    rcases cells a with rfl|rfl
    · exact ⟨Nat.lt_succ_self _,le_rfl,Or.inl rfl⟩
    exact ⟨Nat.lt_succ_self _,bot_le,trivial⟩
  exact .inr ⟨j,S,_,by rw [line,List.replicate_succ,List.cons_append],rfl,WithBot.bot_lt_coe _⟩

theorem line_code (k t j : ℕ) : col (stripe k t j) = physical (j+1) (line k t j) := by
  simp only [col,stripe,physical,line,List.map_append,List.map_replicate,cell,pair,enc_node,enc_empty,List.map_cons,List.map_nil]
  rfl

theorem line_price (k t j : ℕ) : ν ((line k t j).map Prod.snd) = high (k+1) t := by
  simp only [line,List.map_append,List.map_replicate,high]
  apply ν_of_desc
  rw [Desc,List.pairwise_append]
  refine ⟨List.pairwise_replicate.mpr (.inr le_rfl),List.pairwise_replicate.mpr (.inr le_rfl),?_⟩
  intro a _ b hb
  rw [(List.mem_replicate.mp hb).2];exact bot_le

theorem hit (k t j : ℕ) : Hit (line k t j) (high (k+1) t) j := by
  let s := line k t j
  have l : (s.length-1)+1 = s.length := by simp [s,line]; omega
  have h : s.length-1 < s.length := by omega
  refine ⟨_,h,?_,?_⟩
  · rcases cells (List.getElem_mem h) with a|a <;> rw [a]
  rw [l,List.take_length,line_price]

theorem array_size (h : B.val.val = array k t n) : (code B).columns.length = n+1 := by
  simp [code,h,array,enc_node,TBMSY.Band.list_columns]

theorem array_col (h : B.val.val = array k t n) (l : j < n) :
    (code B).columns[j+1]? = some (physical (j+1) (line k t j)) := by
  simp only [code,h,array,enc_node,TBMSY.Band.list_columns,List.map_cons,List.getElem?_cons_succ,
    List.getElem?_map,List.getElem?_range l,Option.map_some,line_code]

theorem array_shape (h : B.val.val = array k t n) : Shape (code B) := by
  intro u C a
  have l := (List.getElem?_eq_some_iff.mp a).1
  rw [array_size h] at l
  cases u with
  | zero =>
    refine ⟨[],⟨by simp,.inl rfl⟩,?_⟩
    simp only [code,h,array,enc_node,TBMSY.Band.list_columns,List.map_cons,List.getElem?_cons_zero,
      Option.some.injEq] at a
    exact a.symm
  | succ j => exact ⟨_,line_read k t j,Option.some.inj (a.symm.trans (array_col h (by omega)))⟩
theorem array_pay (h : B.val.val = array k t n) (l : j < n) (hi : i ≤ k+1)
    (ht : i = k+1 → r ≤ t) (q : ℕ) : Path (code B) (key (k+1) i q r) (j+1) j := by
  have a : Path (code B) (high (k+1) t) (j+1) j :=
    .single ⟨_,line_read _ _ _,array_col h l,hit ..⟩
  apply weaken a
  unfold key
  split
  · next g => exact (low g _ _).le
  rcases (ht (by omega)).eq_or_lt with eq|lt
  · rw [eq]
  exact (high_strict _ lt).le
end R5ZHZYMountain
