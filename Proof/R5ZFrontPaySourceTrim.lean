import R5ZFrontRetreat
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontPaySource
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Positive
open R5ZFrontYReturn (Live Written)
open R5ZFrontRetreat
open OneY.Normalization (push)
variable {A : Table} {x q d m i j n : ℕ} {g h H : Addr} {σ : Atlas}

/-- A writer may erase early payers and lower the final grant. Each surviving
    payer keeps every later strict grant above it in the source column. -/
def Trim (A : Table) (q d x : ℕ) :=
  ∀ ⦃j g⦄, RecAt (col A (x+d)) g j → ∃ i h, RecAt (col A x) h i ∧
    j = push q d i ∧ g ≤ h.map (push q d) ∧
    ∀ ⦃k t⦄, RecAt (col A x) t k → i < k → A (t.map (push q d)) (push q d k) (x+d)

theorem prefix_trim (e : records A (x+d) <+: (records A x).map (moved q d)) : Trim A q d x := by
  intro j g p
  have v : entry j g ∈ records A (x+d) := (has _).mpr p
  obtain ⟨a,r,b⟩ := List.mem_map.mp (e.subset v)
  have y : (push q d (ofLex a).1,(ofLex a).2.map (push q d)) = (j,g) := congrArg ofLex b
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj y
  refine ⟨_,_,(has a).mp r,rfl,le_rfl,?_⟩
  intro k t u l
  have z : moved q d (entry k t) ∈ (records A x).map (moved q d) := List.mem_map.mpr
    ⟨entry k t,(has _).mpr u,rfl⟩
  obtain ⟨L,e⟩ := e
  have ord : ((records A x).map (moved q d)).Pairwise (· > ·) := List.pairwise_map.mpr
    ((Outer.sorted _ _).imp (fun w => moved_strict q d w))
  rw [←e,List.mem_append] at z
  rcases z with z|z
  · exact ((has _).mp z).bit
  rw [←e] at ord
  exact ((List.pairwise_append.mp ord).2.2 _ v _ z).not_gt
    (moved_strict q d (Prod.Lex.lt_iff.mpr (.inl l))) |>.elim

/-- The rounding operation also covers rows created in the numbering gap. -/
theorem available_all (s : A.Slide A q d x) (t : Trim A q d x) :
    ∀ a ∈ FeeStar.rows A (x+d), available A q d x a := by
  rintro ⟨g,j⟩ z
  have v : Pays (col A (x+d)) g j := mem_rows.mp z
  obtain ⟨h,r,l⟩ := record_of_paid (A.fits _) v
  obtain ⟨i,b,k,rfl,u,y⟩ := t r
  have loc := Table.loc v.1
  obtain ⟨a,w,e⟩ := s.round (Table.lt k.bit) loc
  have ab : a ≤ b := le_of_not_gt fun f => (e.least (Table.valid k.bit) f).not_ge (l.trans u)
  refine ⟨loc,(a,i),mem_rows.mpr ((pays_iff (A.fits x)).mpr ⟨Table.lower k.bit w ab,?_⟩),rfl,e⟩
  intro j h l' p
  obtain ⟨j',_,v',last⟩ := last_on (P:=col A x h) ⟨j,Table.lt p,p⟩
  obtain ⟨b',r',lb⟩ := record_of_paid (A.fits x) (show Pays (col A x) h j' from
    ⟨v',fun ⦃_⦄ a => last _ (Table.lt a) a⟩)
  have L := l'.trans_le (last _ (Table.lt p) p)
  have p' := ((pays_iff (A.fits _)).mp v).2 (pushMono q d L) (y r' L)
  exact lb.trans_lt ((Addr.strict (pushMono q d)).lt_iff_lt.mp (p'.trans_le e.cap))

/-- Every actual row can be used when the last payment consists of one coin. -/
theorem single (s : A.Slide A q d x) (t : Trim A q d x) (u : EndPrice σ A (x+d))
    (p : LastPaid A (x+d) m H) {a : Projection.Slot Invoice}
    (v : (fees σ A).final A (x+d) m H = [a]) : Supply σ A q d x := by
  refine ⟨_,rows_asc _ _,available_all s t,.inl ⟨_,_,_,[(H,m)],p,end_row p,?_,?_⟩⟩
  · change List.Forall₂ (· ≤ ·) (frontSlots (fees σ A).toSheet A (x+d) H) (frontSlots _ _ _ _)
    generalize frontSlots (fees σ A).toSheet A (x+d) H = L
    induction L with
    | nil => exact .nil
    | cons _ _ ih => exact .cons le_rfl ih
  have y := (u p).2
  rw [v] at y ⊢
  exact .cons ((consLe.mp y).elim le_of_lt (fun b => b.1.le)) .nil

end R5ZFrontPaySource
