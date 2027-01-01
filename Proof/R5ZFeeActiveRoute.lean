import R5ZFeeActiveScan
/-! 原生换父路径的每一步成为同额实付查询，末步用反列序给出余串上界。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest.Active
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar
open OneY.Normalization (push)
noncomputable section
variable {A B C : Table} {m f u v x i j k q d n : ℕ} {h g H : Addr} {T : Symbol}
variable {y z L X : ℕ}
open OY.Projection OY.Physical
variable {α : Type} [LinearOrder α] [OrderBot α] {R : Receipts α} {b : Addr}

theorem Plain.next (t : Plain R A y) : Next (col A y) b i ↔ Starts i (laterCharge R A y (b < ·)) := by
  obtain ⟨U,r⟩ := trace_exists (A.fits y) (b < ·) y
  rw [t.more r]
  cases r with
  | nil e =>
    constructor
    · rintro ⟨⟨_,l,g⟩,_⟩;exact (e (Table.lt g) l g).elim
    rintro ⟨_,_,z⟩;contradiction
  | @cons _ m h U a _ =>
    have w : Next (col A y) b m := ⟨⟨_,a.allow,a.bit⟩,fun ⦃_ _⦄ l g => a.last (Table.lt g) l g⟩
    constructor
    · intro c;obtain rfl := c.unique w;exact ⟨_,_,rfl⟩
    rintro ⟨z,V,e⟩
    have eq : m = i := congrArg (fun s : Slot α => (ofLex s).1) (List.cons.inj e).1
    subst i;exact w

theorem push_cost : Monotone (List.map (fun i => mark i (pureFee (α:=α) 0))) := by
  intro U V h
  induction U generalizing V with
  | nil => exact nilLe _
  | cons i U ih =>
    cases V with
    | nil => exact ((List.nil_lt_cons i U).not_ge h).elim
    | cons k V =>
      apply consLe.mpr
      rcases consLe.mp h with l|⟨rfl,w⟩
      · exact .inl (Prod.Lex.lt_iff.mpr (.inl l))
      exact .inr ⟨rfl,ih w⟩

theorem flat_last (o : A.Ordered) (s : Flat A x) (t : Plain R A x) (p : PeakLate A q x v b)
    (n : Next (col A x) b i) : AtLast R A q x := by
  let active := fun y => y < x ∧ b.q < y ∧ SameLow (col A x) (col A y) b y
  let G := query (total R A) active (face R A q x)
  have lookup : ∀ ⦃y⦄, active y → G.rest y = laterCharge R A y (b < ·) :=
    fun ⦃_⦄ a => rest_eq s t p a.2.1 a.1 a.2.2 active
  have step : ∀ ⦃y m⦄, active y → (G.step y m ↔ Next (col A y) b m) := by
    intro y m a
    rw [Replies.step,lookup a,← (s.plain R a.1).next]
    exact and_iff_right a
  refine ⟨v,b,i,active,p,n,fun ⦃_ _⦄ a => ⟨_,(step a.1).mp a,.inl rfl⟩,?_⟩
  have l : i < q := by
    obtain ⟨_,a,z⟩ := n.1;exact lt_of_not_ge (fun h => a.not_ge (p.high h z))
  obtain ⟨y,U,V,path,c,r,w,h⟩ := turn_bound o p.paid.1 (l.trans_le p.late) n
  have visit : ∀ ⦃z⦄, Path A b v z → ∀ ⦃j⦄, Next (col A z) b j → active z := by
    intro z e j a
    have u := (path_le e).trans_lt (Table.lt p.paid.1)
    obtain ⟨g,k,b'⟩ := a.1
    refine ⟨u,?_,fun ⦃m h⦄ r l => (Table.branch p.paid.1 (r.trans_le (path_le e)) l).trans (path_low e r l)⟩
    apply lt_of_le_of_lt _ (Table.lt (Table.root b'))
    by_contra! l
    exact k.asymm (by simpa only [← s.shape u.le b',← s.shape le_rfl p.paid.1] using Addr.tip_left .sky l 0 0)
  have a := visit path c
  refine ⟨y,?_,(step a).mpr c,?_⟩
  · clear c a r w h
    induction path with
    | refl => exact .refl
    | tail e k ih => exact ih.tail ((step (visit e k)).mpr k)
  rw [lookup a,t.more r,(s.plain R a.1).more w];exact push_cost h

theorem actual_route (o : A.Ordered) (s : Anchors A) (f : First A q d j)
    (a : A g q (q+d)) (R : Receipts α) (due : DueOld A q (q+d)) : Route R A q (q+d) := by
  obtain ⟨m,H,w,z⟩ := due
  have r := f.entry o w z
  have b : Flat A (q+d) := fun ⦃_ _ _⦄ k t => pre_zero o s f (k.trans_lt (f.within o).1) t
  have t := b.end_plain R r.right r.old (.inr ⟨_,a⟩) (alive_both f o a).2
  obtain ⟨v,h,p⟩ := late_exists a
  have k := ceiling_of_paid r.right.paid r.old p.late p.paid.1
  obtain ⟨i,_,⟨g,y,u⟩,l⟩ := last_on (P:=fun i => ∃ g, h < g ∧ A g i (q+d))
    ⟨_,Table.lt r.right.paid.1,_,k,r.right.paid.1⟩
  exact (flat_last o b t p (i:=i) ⟨⟨_,y,u⟩,fun ⦃_ _⦄ a t => l _ (Table.lt t) ⟨_,a,t⟩⟩).route
end
end R5Z.Fee.Pieces.Forest.Active
