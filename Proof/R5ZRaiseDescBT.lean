import R5ZRaiseDescBTRanks
set_option maxHeartbeats 1900000
namespace R5ZRaiseDescBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (head low layer tree packet book raiseHead Blocks)
open R5Z.Cantor (Named)
open R5ZBTMaterial (paintAll)
variable {d e y h : Forest} {cs ds bs : List Column} {c : Column} {p q r i n : ℕ}
  {s t : Forward} {f : ℕ → ℕ} {w : Layer} {b : Book}

variable {xs : List Forest}

/-- 书册高头逐一调用，随后按字母、树的次序访问全部节点头。 -/
noncomputable def children (d : Forest) (xs : List Forest) :=
  (book d).high ++ xs.flatMap (fun e => Named.heads (tree e))

theorem mem_children : h ∈ children d xs ↔ Calls d xs h := by
  simp only [children,List.mem_append,List.mem_flatMap,Calls]

theorem encoded (a : encode d = some xs) (f : ¬ Stable d) (k : Calls d xs h) :
    RealHead h ∧ rank h < rank d := by
  obtain ⟨u,y,t,j,rfl⟩ := encode_iff.mp a
  obtain ⟨z,g,r⟩ := raise u.1
  obtain rfl := Option.some.inj (t.symm.trans g)
  exact drop r u j f k

/-- 关系的左元是实际子调用。 -/
def Edge (h d : Forest) := ¬ Stable d ∧ ∃ xs, encode d = some xs ∧ h ∈ children d xs

theorem edge_lt (a : Edge h d) : RealHead h ∧ rank h < rank d := by
  obtain ⟨f,xs,g,m⟩ := a
  exact encoded g f (mem_children.mp m)

theorem wf : WellFounded Edge :=
  Subrelation.wf (fun a => (edge_lt a).2) (measure rank).wf

theorem pathBound (a : ℕ → Forest) (n : ℕ) (k : ∀ i < n, Edge (a (i+1)) (a i)) :
    rank (a n) + n ≤ rank (a 0) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := (edge_lt (k n (Nat.lt_succ_self _))).2
    have := ih (fun i h => k i (by omega));omega

/-- 上层合法性接口只针对真正执行升层的输入。 -/
def Readable := ∀ d, RealHead d → ¬ Stable d → ∀ y, raiseHead d = some y →
  Valid (scanLetters y) ∧ joinLetters (scanLetters y) = y

theorem read_ok (v : Readable) (u : RealHead d) (f : ¬ Stable d) :
    ∃ xs, encode d = some xs := by
  obtain ⟨y,g,r⟩ := raise u.1
  exact ⟨_,encode_iff.mpr ⟨u,y,g,(read_iff r u).mpr (v d u f y g),rfl⟩⟩

/-- 有限展开停在稳定实头。空词且空高册的非稳定输入也可直接结束。 -/
inductive Finishes : Forest → Prop where
  | stable {d : Forest} : RealHead d → Stable d → Finishes d
  | promote {d : Forest} {xs : List Forest} : ¬ Stable d → encode d = some xs →
      (∀ h ∈ children d xs, Finishes h) → Finishes d

theorem terminates (v : Readable) (u : RealHead d) : Finishes d := by
  induction d using wf.induction with
  | h d ih =>
    by_cases f : Stable d
    · exact .stable u f
    obtain ⟨xs,g⟩ := read_ok v u f
    refine .promote f g ?_
    intro e k
    have a : Edge e d := ⟨f,xs,g,k⟩
    exact ih e a (edge_lt a).1

theorem realRoot (u : RealHead d) : head d = d := by
  have k : ∀ a ∈ d.cols, R5ZTreeBT.keep a = true := by
    intro a m
    obtain ⟨cs,t⟩ := u.1.1.start;rw [t] at m
    rcases List.mem_cons.mp m with rfl|m
    · decide
    have l : a ∈ d.cols.tail := by rw [t];exact m
    exact decide_eq_true ⟨fun j => u.2.1 (j ▸ l),fun j => u.2.2 (j ▸ l)⟩
  have e := List.takeWhile_append_of_pos (l₂:=[]) k
  simp only [List.append_nil,List.takeWhile_nil] at e
  rw [head,e,R5ZPaste.node_cols]

theorem literalSelf (v : encode d = some [d]) : Stable d ∧ (book d).high = [] := by
  obtain ⟨u,y,t,j,g⟩ := encode_iff.mp v
  obtain ⟨z,k,r⟩ := raise u.1
  obtain rfl := Option.some.inj (t.symm.trans k)
  have a : d ∈ scanLetters y := by rw [g];simp
  have m : d ∈ Named.heads (tree d) := by rw [R5ZTreeBT.tree_eq u.1.1,realRoot u];exact .head _
  have b := tieStable r u j a m le_rfl
  exact ⟨b.1,b.2.2.2.2⟩

end R5ZRaiseDescBT
