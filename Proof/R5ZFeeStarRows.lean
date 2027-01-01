import R5ZRate
/-! 从原生付款父字恢复逐行地址。像行筛后恰为按原顺序移来的实付。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace R5Z.Failure.FeeStar
open OmegaY.Normalization.Scale Table OY
open OneY.Normalization (push)
open Classical
abbrev Row := Addr × ℕ
abbrev Asc (a b : Row) := a.1 < b.1
variable {A B : Table} {x q d : ℕ} {ok : Addr → Prop} {X : List ℕ} {a : Row}

private theorem address_trace (t : Trace (col A x) x ok X) :
    ∃ L : List Row, L.map Prod.snd = X ∧ L.Pairwise Asc ∧
      ∀ a : Row, a ∈ L ↔ ok a.1 ∧ Pays (col A x) a.1 a.2 := by
  induction t with
  | nil e =>
    refine ⟨[],rfl,.nil,fun a => ⟨by simp,?_⟩⟩
    exact fun h => (e (Table.lt h.2.1) h.1 h.2.1).elim
  | @cons ok i h Y p _ ih =>
    obtain ⟨L,rfl,u,m⟩ := ih
    obtain ⟨f,b⟩ := p.first (A.fits x) le_rfl
    refine ⟨(h,i)::L,rfl,List.pairwise_cons.mpr ⟨fun a z => ((m a).mp z).1.2,u⟩,?_⟩
    rintro ⟨g,j⟩
    rw [List.mem_cons,m]
    constructor
    · rintro (e|⟨v,y⟩)
      · cases e; exact ⟨p.allow,f⟩
      exact ⟨v.1,y⟩
    rintro ⟨k,y⟩
    rcases (b k y).eq_or_lt with rfl|e
    · exact .inl (Prod.ext rfl (le_antisymm (f.2 y.1) (y.2 f.1)))
    exact .inr ⟨⟨k,e⟩,y⟩

def rows (A : Table) (x : ℕ) : List Row := Classical.choose (address_trace (parents_spec A x))

theorem rows_parents (A : Table) (x : ℕ) : (rows A x).map Prod.snd = parents A x :=
  (choose_spec (address_trace (parents_spec A x))).1

theorem rows_asc (A : Table) (x : ℕ) : (rows A x).Pairwise Asc :=
  (choose_spec (address_trace (parents_spec A x))).2.1

theorem mem_rows : a ∈ rows A x ↔ Pays (col A x) a.1 a.2 :=
  ((choose_spec (address_trace (parents_spec A x))).2.2 a).trans (and_iff_right trivial)

def move (q d : ℕ) (a : Row) : Row := (a.1.map (push q d),push q d a.2)

def old (A : Table) (x q d : ℕ) (a : Row) : Bool :=
  decide (a ∈ (rows A x).map (move q d))

theorem mem_old : old A x q d a = true ↔ ∃ b ∈ rows A x, move q d b = a := by
  simp [old]

theorem images (c : CopyAt A B q d x) :
    (rows B (x+d)).filter (old A x q d) = (rows A x).map (move q d) := by
  letI : Std.Antisymm Asc := ⟨fun _ _ h e => (lt_asymm h e).elim⟩
  letI : Std.Irrefl Asc := ⟨fun _ => lt_irrefl _⟩
  apply List.Pairwise.eq_of_mem_iff ((rows_asc _ _).filter _)
    ((rows_asc A x).map _ (fun _ _ e => shiftMono q d e))
  intro a
  rw [List.mem_filter,mem_old,List.mem_map]
  refine and_iff_right_of_imp ?_
  rintro ⟨b,y,rfl⟩
  exact mem_rows.mpr ((c.pay _ _).mpr (mem_rows.mp y))

/-- 每个新增行与其后的首低位同父。这个低位无需从费率猜测。 -/
theorem locate (c : CopyAt A B q d x) (u : a ∈ rows B (x+d))
    (e : old A x q d a ≠ true) :
    ∃ b ∈ rows A x, Round (push q d) a.1 b.1 ∧ b.1.deg = 0 ∧
      Asc a (move q d b) ∧ a.2 = (move q d b).2 := by
  obtain ⟨i,h,v,w,_,r⟩ := (c.extra _ _).mp (mem_rows.mp u)
  have m : (h,i) ∈ rows A x := mem_rows.mpr v
  have n : a.1 ≠ h.map (push q d) := fun t =>
    e (mem_old.mpr ⟨_,m,Prod.ext t.symm w.symm⟩)
  exact ⟨_,m,r,(r.new n).2,r.cap.lt_of_ne n,w⟩

theorem moved_mem (c : CopyAt A B q d x) (u : a ∈ rows A x) :
    move q d a ∈ rows B (x+d) := mem_rows.mpr ((c.pay _ _).mpr (mem_rows.mp u))

end R5Z.Failure.FeeStar
