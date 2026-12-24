import R5WLetterRowsScan

/-! 进入一次附高。将前缀路径正规化时保持层基号，在子层读取旧父时只用属主以前的可见栈。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5WLetterPay
open R5WLetterRows R5WInternal R5WBlocks R5WHistory R5WBranches R5WPool R5WFreeze OneY.PairPTO.ACA Geo
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {x z y w i j s t k p b m : N}

abbrev child (z v j : N) := inside R (R.left z) (R.S (depth R z)) v j

theorem at_child {v : N} (a : Frame R z k v) (lim : len R (R.left z) ≤ R.left z) (j : N) :
    loc R (child R z v j) = site R (height R z k) (R.S (phys R z)) j := by
  rw [child,← R5WLetterRows.address_eq R z k v R.zero j]
  exact a.loc R lim _ _

theorem occurs {v : N} (a : Frame R z k v) (c : Closed R (height R z k) j) :
    Occurs R (child R z v j) := by
  rw [child,← R5WLetterRows.address_eq R z k v R.zero j]
  exact a.closed R _ c

/-- 签发仅允许同层移动，旧回复若指向层基以下则没有任何签发母。 -/
theorem no_step (e : Reply R (R5WFreeze.row R w) p) (lt : p < base R w) (z : N) : ¬ Step R z w := by
  intro st
  have eq : p = phys R z := by
    rcases e with ⟨a,c⟩|⟨a,c⟩ <;> rcases st.2.2.2.2 with ⟨b,d⟩|⟨b,d⟩
    · exact first_eq R c d
    · contradiction
    · contradiction
    exact first_eq R c d
  have be : base R w = base R z := by rw [base,st.2.2.1,bottom,site,R.left_pair,R.right_pair]
  rw [eq,be] at lt
  exact lt.not_ge (base_le R _ _)

/-- 将子栈上的一空路径限制到属主的旧栈。 -/
theorem restrict_old (equal : ∀ i ≤ m, get R t i = get R s i)
    (old : R5WHistory.Old R t k m p) : R5WHistory.Old R s m m p := by
  obtain ⟨i,lt,edge,path⟩ := old
  rw [rep_iff,equal _ le_rfl] at edge
  refine ⟨i,lt,edge,?_⟩
  intro q h start step
  refine path (fun j => j < m → q j) ((R.M.idFn.lt (R.M.K m)).imp h) (fun _ => start) ?_ lt
  intro a _ b l e f g
  rw [rep_iff,equal _ g.le] at e
  exact step a g b l e (f (l.trans g))
end
end R5WLetterPay
