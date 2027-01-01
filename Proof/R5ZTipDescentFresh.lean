import R5ZTipDescentNative

namespace R5ZTipDescent
open R5ZTipDepth R5ZTipStruct R5ZHeadWF R5Z.Cantor.Queries
open R5Z.Cantor (Names)
open R5Z.Cantor.Weak (Word)
open BTBMS (Forest)
set_option maxHeartbeats 1800000
variable {X : Type} [LinearOrder X] {F : Face X} {N : Names X} {x c y : X}
  {m : ℕ} {f : ℕ → ℕ}

/-- 旧下标一律原样保留。新名按任意严格递增的编号插入，可留余量。 -/
def reserve (m : ℕ) (f : ℕ → ℕ) (i : ℕ) := if i < m then i else m + f (i-m)

theorem mono (m : ℕ) (s : StrictMono f) : StrictMono (reserve m f) := by
  intro i j lt
  unfold reserve
  split <;> split <;> first | omega | exact Nat.add_lt_add_left (s (by omega)) _

variable (a : F.Model N)
include a

theorem width (v : F.Fin c) (e : F.c.width (F.q.support c) = some m) (n : ℕ) :
    m ≤ n ↔ ∀ i, F.c.tag i ∈ F.q.support c → i < n := by
  rw [R5ZTipTails.width a.ready.toCorrect v.2] at e
  rw [← Option.some.inj e,fresh_le]
  simp only [R5ZTipTails.index_mem a.ready.toCorrect v.2]

theorem fixed (v : F.Fin c) (e : F.c.width (F.q.support c) = some m) (f : ℕ → ℕ) :
    F.rename (change F (reserve m f)) c = some c := by
  apply a.law.identity _ v.1
  intro z j
  obtain ⟨i,rfl⟩ := v.2 _ j
  rw [change_tag a,reserve,if_pos ((width a v e _).mp le_rfl _ j)]

theorem reserve_run (s : StrictMono f) (v : F.Fin c) (e : F.c.width (F.q.support c) = some m)
    (r : F.Fin x) : ∃ y, F.rename (change F (reserve m f)) x = some y ∧ F.Fin y ∧
      (x < c ↔ y < c) ∧ F.dense y = F.dense x ∧
      (∀ i, F.c.tag i ∈ F.q.support y ↔ ∃ j, F.c.tag j ∈ F.q.support x ∧ reserve m f j = i) := by
  have k := mono m s
  have onx := change_on a k r.2
  obtain ⟨y,t,_,p⟩ := a.law.run _ r.1 _ onx
  have idc := fixed a v e f
  refine ⟨y,t,changed a k r t,?_,a.law.normal a.ready.toCorrect r.1 onx t,?_⟩
  · constructor
    · intro l
      exact a.law.strict _ _ r.1 v.1 l _ (change_on a k (List.forall_mem_append.mpr ⟨r.2,v.2⟩))
        _ _ t idc
    intro l
    rcases lt_trichotomy x c with z|rfl|z
    · exact z
    · exact (l.ne (Option.some.inj (t.symm.trans idc))).elim
    exact (l.asymm (a.law.strict _ _ v.1 r.1 z _
      (change_on a k (List.forall_mem_append.mpr ⟨v.2,r.2⟩)) _ _ idc t)).elim
  intro i
  rw [LiftRun.mem_image p]
  constructor
  · rintro ⟨z,h,g⟩
    obtain ⟨j,rfl⟩ := r.2 _ h
    exact ⟨j,h,a.ready.toCorrect.tag_inj (Option.some.inj ((change_tag a _ _).symm.trans g))⟩
  rintro ⟨j,h,rfl⟩
  exact ⟨_,h,change_tag a _ _⟩

/-- 对实际压名图，旧尾和新名两部分都给出精确支撑，允许旧尾留空。 -/
theorem reserved {C : Codec X} {k : Grade} {w : List (Packet X)} {body : X}
    {atoms : List (Tip X)} (s : StrictMono f) (v : F.Fin c)
    (e : F.c.width (F.q.support c) = some m) (r : F.Fin x)
    (p : Packed C m k body w x atoms)
    (leaves : C.headLeaves x = (F.q.support x).filterMap F.c.index) :
    ∃ y, F.rename (change F (reserve m f)) x = some y ∧ F.Fin y ∧
      (x < c ↔ y < c) ∧ F.dense y = F.dense x ∧
      ∀ i, F.c.tag i ∈ F.q.support y ↔
        i ∈ tails C.leaves w ∨ ∃ j < atoms.length, m + f j = i := by
  obtain ⟨y,t,g,l,b,h⟩ := reserve_run a s v e r
  refine ⟨_,t,g,l,b,?_⟩
  intro i
  rw [h]
  have member (j : ℕ) : F.c.tag j ∈ F.q.support x ↔ j ∈ C.headLeaves x := by
    rw [leaves,R5ZTipTails.index_mem a.ready.toCorrect r.2]
  constructor
  · rintro ⟨j,q,rfl⟩
    rw [member] at q
    unfold reserve
    split
    · next lt => exact .inl ((p.low j).mpr ⟨lt,q⟩)
    next ge =>
      have := (p.high j (by omega)).mp q
      exact .inr ⟨j-m,by omega,rfl⟩
  rintro (z|⟨j,q,rfl⟩)
  · obtain ⟨lt,m⟩ := (p.low i).mp z
    exact ⟨i,(member i).mpr m,if_pos lt⟩
  refine ⟨m+j,(member _).mpr ((p.high _ (by omega)).mpr (by omega)),?_⟩
  rw [reserve,if_neg (by omega),Nat.add_sub_cancel_left]
end R5ZTipDescent
