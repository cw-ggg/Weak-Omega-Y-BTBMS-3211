import R5WBlocksForest

/-! Standard correctness of the common-origin comparison. Used only to
prove the finite guard accepts every standard output. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WBlocks.Standard
open R5WInternal R5WCode TBMS.Native TBMSY.BTBMS.NER Raw Encodable Classical
open scoped R5WCode
noncomputable section

theorem shift_lex {α : Type} (f : α → α → Ordering) (g : α → α) (x y : List α)
    (h : ∀ a ∈ x, ∀ b ∈ y, f (g a) (g b) = f a b) :
    lexRun ((x.map g).map f) (y.map g) = lexRun (x.map f) y := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      simp only [List.map_cons,lexRun,h a (by simp) b (by simp),
        ih y (fun i p j q => h i (by simp [p]) j (by simp [q]))]

theorem shift_cmp (n : Nat) (x y : Expr) : TBMS.Native.cmp (Raw.raise 0 n x) (Raw.raise 0 n y) =
    TBMS.Native.cmp x y := by
  rw [TBMS.Native.cmp,TBMS.Native.cmp,expr_comparators,expr_comparators,raised_columns,raised_columns]
  apply shift_lex
  intro a ha b _
  rw [columnCmp,columnCmp,column_comparators,column_comparators,raised_entries,raised_entries]
  apply shift_lex
  intro u hu v _
  simp only [entryCmp,Raw.raised,bump,Nat.not_lt_zero,if_false,Nat.compare_eq_ite_lt,
    Nat.add_lt_add_iff_right,shift_cmp n u.2 v.2]
termination_by ec x
decreasing_by exact (lt_entry _ _ hu).trans (lt_column _ _ ha)

abbrev single (a : Column) := Expr.snoc .nil a

theorem single_cmp (a b : Column) : TBMS.Native.cmp (single a) (single b) = columnCmp a b := by
  simp only [TBMS.Native.cmp,expr_comparators,single,Expr.columns,List.nil_append,List.map_cons,
    List.map_nil,lexRun]
  cases columnCmp a b <;> rfl

mutual
 theorem twice (s t : Nat) (x : Expr) : Raw.raise 0 s (Raw.raise 0 t x) = Raw.raise 0 (t+s) x := by
    cases x with
    | nil => rfl
    | snoc p a => rw [Raw.raise,Raw.raise,Raw.raise,twice _ _ p,twiceCol _ _ a]
 theorem twiceCol (s t : Nat) (a : Column) :
      raiseColumn 0 s (raiseColumn 0 t a) = raiseColumn 0 (t+s) a := by
    cases a with
    | nil => rfl
    | snoc p v x =>
      simp only [raiseColumn,twiceCol _ _ p,twice _ _ x,bump,Nat.not_lt_zero,if_false,Nat.add_assoc]
end

def rel (a b : Column) := columnCmp a b = .lt

theorem rel_iff (a b : Column) : rel a b ↔ ExprLt (single a) (single b) := by
  rw [ExprLt,single_cmp]; rfl

local instance : IsStrictTotalOrder Column rel where
  irrefl a := fun h => irrefl (r := ExprLt) _ ((rel_iff _ _).mp h)
  trans a b c h k := (rel_iff _ _).mpr (@IsTrans.trans Expr ExprLt _ _ _ _
    ((rel_iff _ _).mp h) ((rel_iff _ _).mp k))
  trichotomous := by
    intro a b h k
    have v := cmp_swap (single a) (single b)
    rw [single_cmp,single_cmp] at v
    apply (columnCmp_eq_iff a b).mp
    cases e : columnCmp a b with
    | lt => exact (h e).elim
    | eq => rfl
    | gt => exact (k (v.trans (by rw [e];rfl))).elim

scoped instance : LinearOrder Column := linearOrderOfSTO rel

theorem shift_col (n : Nat) : StrictMono (raiseColumn 0 n) := by
  intro a b l
  apply (rel_iff _ _).mpr
  change TBMS.Native.cmp (Raw.raise 0 n (single a)) (Raw.raise 0 n (single b)) = .lt
  rw [shift_cmp,single_cmp]; exact l

abbrev base (z : Nat) := StdM.right z
def rawCol (z i : Nat) := Denumerable.ofNat Column (colAt StdM z i)
def read (b z i : Nat) := raiseColumn 0 (b - base z) (rawCol z i)

def common (z v i : Nat) := if base z = base v then colAt StdM z i else up StdM z v i

theorem aligned (z v b i : Nat) (h : base z + base v ≤ b) :
    ∃ n, read b z i = raiseColumn 0 n (Denumerable.ofNat Column (common z v i)) ∧
      read b v i = raiseColumn 0 n (Denumerable.ofNat Column (common v z i)) := by
  by_cases e : base z = base v
  · refine ⟨b - base z,?_⟩
    simp only [common,e,if_true,read,rawCol,and_self]
  refine ⟨b - (base z + base v),?_⟩
  simp only [common,if_neg e,if_neg (Ne.symm e),up,raised_std,Denumerable.ofNat_encode,twiceCol,read,rawCol]
  unfold base at *
  rw [show StdM.right v + (b-(StdM.right z + StdM.right v)) = b - StdM.right z by omega,
      show StdM.right z + (b-(StdM.right z + StdM.right v)) = b - StdM.right v by omega]
  exact ⟨rfl,rfl⟩

theorem equal (z v b i : Nat) (h : base z + base v ≤ b) :
    sameCol StdM z v i ↔ read b z i = read b v i := by
  obtain ⟨n,e,f⟩ := aligned z v b i h
  have inj : Function.Injective (Denumerable.ofNat Column) := fun a b p => by
    simpa only [Denumerable.encode_ofNat] using congrArg encode p
  rw [e,f,(shift_col n).injective.eq_iff,inj.eq_iff]
  by_cases w : base z = base v
  · simp only [common,if_pos w,if_pos w.symm]; simp [sameCol,show StdM.right z = StdM.right v from w]
  simp only [common,if_neg w,if_neg (Ne.symm w)]; simp [sameCol,show StdM.right z ≠ StdM.right v from w]

variable {m : Nat} (D : Decoder m)

theorem earlier (x y : Nat) : EarlierCol StdM D x y ↔
    Denumerable.ofNat Column x < Denumerable.ofNat Column y := by
  obtain ⟨a,rfl⟩ : ∃ a : Column, encode a = x := ⟨_,Denumerable.encode_ofNat _⟩
  obtain ⟨b,rfl⟩ : ∃ b : Column, encode b = y := ⟨_,Denumerable.encode_ofNat _⟩
  rw [Denumerable.ofNat_encode,Denumerable.ofNat_encode,EarlierCol,column_std]
  exact ⟨And.right,fun l => ⟨fun e => l.ne (encode_injective e),l⟩⟩

theorem less (z v b i : Nat) (h : base z + base v ≤ b) :
    ltCol StdM D z v i ↔ read b z i < read b v i := by
  obtain ⟨n,e,f⟩ := aligned z v b i h
  rw [e,f,(shift_col n).lt_iff_lt,← earlier D]
  by_cases w : base z = base v
  · simp only [common,if_pos w,if_pos w.symm]; simp [ltCol,show StdM.right z = StdM.right v from w]
  simp only [common,if_neg w,if_neg (Ne.symm w)]; simp [ltCol,show StdM.right z ≠ StdM.right v from w]

def Root (z : Nat) := base z < len StdM (StdM.left z) ∧ roots.hit StdM z

theorem earlier_active {v i k : Nat} (root : Root v) (a : active StdM v k) (l : i < k) :
    active StdM v i := by
  obtain ⟨x,j,rfl⟩ : ∃ x j, StdM.pair x j = v := ⟨_,_,StdM.pair_unpair v⟩
  simp only [Root,base,active,StdM.left_pair,StdM.right_pair,add_std] at root a ⊢
  have p : roots.sees StdM x j := root.2
  exact convex StdM (start_in StdM root.1 p rfl) a (Nat.le_add_right _ _) (by omega)

def text (b z : Nat) : Lex (Nat → WithBot Column) :=
  toLex fun i => if active StdM z i then ↑(read b z i) else ⊥

theorem lt_text (z v b : Nat) (r : Root v) (h : base z + base v ≤ b) :
    OuterLT StdM D z v ↔ text b z < text b v := by
  constructor
  · rintro ⟨k,_,p,t,d⟩
    refine ⟨k,fun i l => ?_,?_⟩
    · have a := earlier_active r p l
      obtain ⟨g,e⟩ := t i l a
      simp [text,a,g,(equal z v b i h).mp e]
    by_cases q : active StdM z k
    · simpa [text,q,p] using (less D _ _ b k h).mp (d.resolve_left (not_not.mpr q))
    simp [text,q,p]
  rintro ⟨k,t,d⟩
  have p : active StdM v k := by
    by_contra q
    simp [text,q] at d
  refine ⟨k,(shift_ge StdM _ _).trans_lt p.1,p,?_,?_⟩
  · intro i l a
    have e := t i l
    by_cases g : active StdM z i
    · refine ⟨g,(equal z v b i h).mpr ?_⟩
      simpa [text,g,a] using e
    simp [text,g,a] at e
  by_cases q : active StdM z k
  · right; apply (less D _ _ b k h).mpr; simpa [text,q,p] using d
  exact .inl q
end
end R5WBlocks.Standard
