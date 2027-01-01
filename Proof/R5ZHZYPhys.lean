import R5ZHZYPhysBounds

/-! `V_{k+1}[b]` 的实际子树和全标准严格前驱。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5ZHZYPhys
open BTBMS BTBMS.Scan BTBMS.Closure
open R5ZFullPairRank (pair dst target)
open R5PointAnchor (child code)
open R5TriProbe (follow follow_cons R)
open R5WReselectReview (Cut)

variable {m b : ℕ} {E F : Forest}

theorem path (h : IsStd E) (p : P m b E) (ns : List ℕ) (e : follow E ns = some F) :
    IsStd F ∧ P m b F := by
  induction ns generalizing E with
  | nil => change some E = some F at e; cases e;exact ⟨h,p⟩
  | cons i ns ih =>
    rw [follow_cons] at e
    obtain ⟨G,g,t⟩ := Option.bind_eq_some_iff.mp e
    exact ih (.expand i h g) (step h p g) t

theorem start (k b : ℕ) : expand (target k true) b = some (R5ZFullPairRank.slots k b) := by
  have t := R5PointAnchor.expand (dst k true) b
  rw [R5ZFullPairRank.raw,R5ZFullPairRank.special] at t
  exact t

theorem loaded (m b : ℕ) : Fits m b (List.replicate m cap ++ List.replicate b .empty) := by
  induction m with
  | zero => simp [Fits.zero]
  | succ m ih => rw [List.replicate_succ,List.cons_append,Fits.full];exact ih

theorem double (j k b : ℕ) : All (k+1) b (j+1) (S j) := by
  rw [S,all_one]
  constructor
  · change Fits (k+1) b [.empty,.empty]
    rw [Fits.low bare_lt,Fits.low bare_lt,Fits];trivial
  intro x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hx
  rw [hx];exact all_empty _ _ _

theorem slots (k b : ℕ) : IsStd (R5ZFullPairRank.slots k b) ∧ P (k+1) b (R5ZFullPairRank.slots k b) := by
  have h := IsStd.expand b (R5ZFullPairRank.standard k true) (start k b)
  refine ⟨h,?_⟩
  suffices p : All (k+1) b 0 (R5ZFullPairRank.slots k b) from ⟨first (std_inL h) p,p⟩
  rw [R5ZFullPairRank.slots,all_cons,all_one]
  refine ⟨⟨by simp [letters,Fits],by simp⟩,?_,?_⟩
  · rw [letters,List.map_append,List.map_replicate,List.map_replicate]
    change Fits (k+1) b (List.replicate (k+1) (relKey 1 (S 1)) ++ List.replicate b .empty)
    rw [rel_S];exact loaded _ _
  intro x hx
  rcases List.mem_append.mp hx with hx|hx <;> rw [List.eq_of_mem_replicate hx]
  · exact double 1 k b
  exact all_empty _ _ _

theorem subtree (k b : ℕ) (ns : List ℕ) :
    ∃ F, follow (R5ZFullPairRank.slots k b) ns = some F ∧ IsStd F ∧ P (k+1) b F := by
  have e := R5ZChain.Path.run (child (dst k true) b) ns
  rw [R5ZFullPairRank.special] at e
  exact ⟨_,e,path (slots k b).1 (slots k b).2 ns e⟩

/-- 通过严格下降的普通秩，给每个标准严格前驱构造一条非空原生路径。 -/
theorem addressed (x y : Cut) (h : R y < R x) :
    ∃ n ns, follow x.val.val (n::ns) = some y.val.val := by
  have ne : code x ≠ .nil := by
    intro e;rw [R5PointAnchor.rank_nil e] at h;exact (not_lt_of_ge bot_le h)
  obtain ⟨i,g⟩ := R5PointAnchor.cofinal h
  refine ⟨i,?_⟩
  simp only [follow_cons,R5PointAnchor.expand,Option.bind_some]
  rcases g.lt_or_eq with t|t
  · obtain ⟨j,ns,e⟩ := addressed (child x i) y t
    exact ⟨j::ns,e⟩
  have eq : (child x i).val.val = y.val.val := by
    apply le_antisymm
    · exact not_lt.mp fun z => t.not_lt ((R5TriProbe.compare _ _).mpr z)
    exact not_lt.mp fun z => t.symm.not_lt ((R5TriProbe.compare _ _).mpr z)
  exact ⟨[],congrArg some eq⟩
termination_by R x
decreasing_by exact R5PointAnchor.smaller ne i

theorem address (k b : ℕ) (h : IsStd E) (lt : E < R5ZFullPairRank.slots k b) :
    ∃ n ns, follow (R5ZFullPairRank.slots k b) (n::ns) = some E := by
  rw [← R5ZFullPairRank.special] at lt ⊢
  let x := child (dst k true) b
  let y : Cut := ⟨⟨E,h⟩,lt.trans x.property⟩
  exact addressed x y ((R5TriProbe.compare _ _).mpr lt)

theorem before (k b : ℕ) (h : IsStd E) (lt : E < R5ZFullPairRank.slots k b) : P (k+1) b E := by
  obtain ⟨n,ns,e⟩ := address k b h lt
  exact (path (slots k b).1 (slots k b).2 (n::ns) e).2
end R5ZHZYPhys
