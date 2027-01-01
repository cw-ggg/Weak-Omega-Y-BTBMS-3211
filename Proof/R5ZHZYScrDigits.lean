import R5ZHZYScrScreen

/-! 只抽出有外部有限上界的两组位置。即使模型内前缀长度非标准，
低位比较也始终在原模型中全称量化。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZHZYScr
open OneY.PairPTO.ACA Second R5WInternal R5ZHZYCover R5WCode
open R5WPrices (val)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
  {R : RawModel W} {t c n a : N} {m b : ℕ}

theorem Bare.positions (h : Bare R c n b a) : ∃ tail : List N, tail.Nodup ∧ tail.length ≤ b ∧
    (∀ i, i ∈ tail ↔ i < n ∧ a ≤ i) ∧ ∀ i ∈ tail, val R c i = R.zero := by
  have stop (b : ℕ) : ∃ tail : List N, tail.Nodup ∧ tail.length ≤ b ∧
      (∀ i, i ∈ tail ↔ i < n ∧ n ≤ i) ∧ ∀ i ∈ tail, val R c i = R.zero := by
    exact ⟨[],by simp,by simp,fun i => iff_of_false (List.not_mem_nil) (fun p => p.1.not_ge p.2),by simp⟩
  induction b generalizing a with
  | zero => rw [Bare] at h;subst a;exact stop _
  | succ b ih =>
    rw [Bare] at h
    rcases h with rfl|⟨l,e,h⟩
    · exact stop _
    obtain ⟨xs,u,q,r,z⟩ := ih h
    have fresh : a ∉ xs := fun p => lt_irrefl _ ((R5WBlocks.next R).mp ((r a).mp p).2)
    refine ⟨a::xs,u.cons fresh,Nat.succ_le_succ q,fun i => ?_,?_⟩
    · rw [List.mem_cons,r,R5WBlocks.next]
      exact ⟨fun p => p.elim (fun g => g.symm ▸ ⟨l,le_rfl⟩) (fun g => ⟨g.1,g.2.le⟩),
        fun p => p.2.eq_or_lt.imp Eq.symm (fun v => ⟨p.1,v⟩)⟩
    intro i p
    rcases List.mem_cons.mp p with rfl|v
    · exact e
    exact z _ v

theorem Runs.positions (h : Runs R t c n b m a) :
    ∃ high : List N, high.Nodup ∧ high.length ≤ m ∧
      (∀ i ∈ high, a ≤ i ∧ i < n ∧ val R c i = cap R t 1) ∧
      (∀ i < n, a ≤ i → i ∉ high → val R c i ≠ cap R t 1 ∧
        W (indexOf decoder.compare.program) (val R c i) (cap R t 1)) ∧
      (high.length = m → ∃ tail : List N, tail.Nodup ∧ tail.length ≤ b ∧
        (∀ i, i ∈ tail ↔ i < n ∧ a ≤ i ∧ ∀ j ∈ high, j < i) ∧
        ∀ i ∈ tail, val R c i = R.zero) := by
  induction m generalizing a with
  | zero =>
    rw [Runs] at h
    obtain ⟨tail,u,q,r,z⟩ := h.2.positions
    exact ⟨[],by simp,le_rfl,by simp,fun i l k _ => h.1 i l k,
      fun _ => ⟨tail,u,q,by simpa using r,z⟩⟩
  | succ m ih =>
    rw [Runs] at h
    rcases h with p|⟨i,l,k,w,e,h⟩
    · exact ⟨[],by simp,by simp,by simp,fun i l k _ => p i l k,by simp⟩
    obtain ⟨xs,u,q,r,v,z⟩ := ih h
    have fresh : i ∉ xs := fun p => lt_irrefl _ ((R5WBlocks.next R).mp (r _ p).1)
    refine ⟨i::xs,u.cons fresh,Nat.succ_le_succ q,?_,?_,?_⟩
    · intro j g
      rcases List.mem_cons.mp g with rfl|g
      · exact ⟨k,l,e⟩
      exact ⟨k.trans ((R5WBlocks.next R).mp (r _ g).1).le,(r _ g).2⟩
    · intro j jl ja g
      rw [List.mem_cons,not_or] at g
      rcases lt_or_gt_of_ne g.1 with lt|gt
      · exact w j lt ja
      exact v j jl ((R5WBlocks.next R).mpr gt) g.2
    intro full
    obtain ⟨tail,d,y,p,f⟩ := z (Nat.succ.inj full)
    refine ⟨tail,d,y,fun j => ?_,f⟩
    rw [p,R5WBlocks.next,List.forall_mem_cons]
    exact ⟨fun g => ⟨g.1,k.trans g.2.1.le,g.2⟩,fun g => ⟨g.1,g.2.2⟩⟩

section
open OmegaY.PTO.Gap Thin Reduct R5WPrices R5WKeys
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {A : RawModel (Tests V)}
  {r : Old V} {k : Num V}

theorem digits (row : RowOK A m b (baseAt A H r) (col A H r)) (l : k ≤ lengthAt A H r) :
    Nonempty (Price.Digits A H m b r k) := by
  obtain ⟨high,u,q,p,v,z⟩ := (row.2 _ l).positions
  refine ⟨⟨high,u,q,fun i g => (p i g).2,fun i lt g => (v i lt (R5WBlocks.zero_le A i) g).2,?_⟩⟩
  intro full
  obtain ⟨tail,d,y,h,f⟩ := z full
  exact ⟨tail,d,y,fun i => by rw [h,and_iff_right (R5WBlocks.zero_le A i)],f⟩
end
end
end R5ZHZYScr
