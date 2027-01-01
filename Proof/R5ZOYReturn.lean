import R5ZOYRows

/-! §10.2 最大返回的阈值间隙与复制中额外行的付款父。 -/
namespace R5Z.OY
open OmegaY.Normalization.Scale
open OneY.Normalization (push)
variable {A B : Table} {x i j a d n q z : ℕ} {h g : Addr}

/-- 允许相对头，故只排除严格晚于 `q` 的同截面根。 -/
structure LastReturn (A : Table) (q z : ℕ) : Prop where
  earlier : q < z
  eq : Agree (col A z) (col A q) q
  last : ∀ ⦃i⦄, q < i → i < z → ¬ Agree (col A z) (col A i) i

theorem LastReturn.diff (r : LastReturn A q z) (o : A.Ordered) (l : q < i) (t : i < z) :
    ∃ j g, q ≤ j ∧ j < i ∧ A g j i ∧ ¬ A g j z := by
  have e : Earlier (col A z) (col A i) i := ⟨o t,r.last l t⟩
  obtain ⟨j,g,v,y,b,w⟩ := e.witness
  refine ⟨j,g,le_of_not_gt ?_,v,y,b⟩
  intro u
  obtain ⟨k,h,p,s,c,f⟩ := o l u y (fun e => b ((r.eq u).mpr e))
  exact f ((w k p (s.trans l) h).mp ((r.eq s).mpr c))

/-- 若晚处有某边不低于 `h`，则沿更早的边追到 `q` 处即可读出 `h`。
    只要求 `h` 在 `q` 可用。中途各表不一定含它。 -/
theorem LastReturn.bound (r : LastReturn A q z) (o : A.Ordered) (p : Loc A q h)
    (l : q ≤ i) (b : A g i z) (u : h ≤ g) : A h q z := by
  rcases l.eq_or_lt with rfl|l
  · exact Table.lower b p u
  have y : ∀ ⦃k t⦄, k < i → t ≤ h → (A t k z ↔ A t k i) :=
    fun ⦃_ _⦄ w v => Table.branch b w (v.trans u)
  have w := Table.lt b
  clear b u
  induction i using Nat.strongRecOn with
  | ind i ih =>
    obtain ⟨j,t,e,v,c,f⟩ := r.diff o l w
    have m : h < t := lt_of_not_ge fun s => f ((y v s).mpr c)
    rcases e.eq_or_lt with rfl|e
    · exact (y v le_rfl).mpr (Table.lower c p m.le)
    exact ih j v e.le e (fun ⦃k b⦄ l z => (y (l.trans v) z).trans
      (Table.branch c l (z.trans m.le))) (v.trans w)

/-- (10.1) 对任何在旧表可用而本格未达到的上界均成立，包括紧后地址。 -/
theorem LastReturn.gap (r : LastReturn A q z) (o : A.Ordered) (p : Loc A q h)
    (b : ¬ A h q z) (l : q ≤ i) (v : A g i z) : g < h :=
  lt_of_not_ge fun e => b (r.bound o p l v e)

local notation "μ" => push a d

/-- 额外真行只能在像父上付款，拉回为一条原表上的实际付款。 -/
theorem slide_round_pays (s : A.Slide B a d n) (l : x < n) (b : a < x) :
    Pays (col B (μ x)) g j ↔ ∃ i h, Pays (col A x) h i ∧ j = μ i ∧
      Loc B (μ i) g ∧ Round (μ) g h := by
  constructor
  · intro p
    obtain ⟨t,r,_⟩ := record_of_paid (B.fits _) p
    obtain ⟨i,u,w,rfl,rfl⟩ := (slide_records s l b).mp r
    have y := Table.lt w.bit
    have v := Table.loc p.1
    obtain ⟨h,z,m⟩ := s.round (y.trans l) v
    refine ⟨i,h,⟨(s.project l y (.last s.strict i) m p.1).2,?_⟩,rfl,v,m⟩
    intro k t
    exact le_of_not_gt fun e => (((pays_iff (B.fits _)).mp p).2 (s.strict e)
      (s.carry l t)).not_ge m.cap
  rintro ⟨i,h,p,rfl,v,m⟩
  apply (pays_iff (B.fits _)).mpr
  refine ⟨Table.lower (s.carry l p.1) v m.cap,?_⟩
  intro k y e w
  obtain ⟨t,z,u⟩ := Table.Span.push_range b (Table.lt w)
  obtain ⟨_,h',c,q⟩ := s.back l z u w
  have i' := s.strict.lt_iff_lt.mp (e.trans_le u.cap)
  exact q.trans_lt (m.least (Table.valid c) (((pays_iff (A.fits _)).mp p).2 i' c))

/-- 若目标行不在任何原地址像中，它与所取回的零次行之像同父。 -/
theorem added_row (s : A.Slide B a d n) (l : x < n) (b : a < x)
    (p : Pays (col B (μ x)) g j) (new : ∀ h : Addr, g ≠ h.map (μ)) :
    ∃ h, h.deg = 0 ∧ g < h.map (μ) ∧ Pays (col B (μ x)) (h.map (μ)) j ∧
      ∀ t : Addr, t.Valid → t < h → t.map (μ) < g := by
  obtain ⟨i,h,v,rfl,_,r⟩ := (slide_round_pays s l b).mp p
  exact ⟨h,(r.new (new h)).2,r.cap.lt_of_ne (new h),(slide_pays s l b).mpr v,
    fun _ t w => r.least t w⟩

end R5Z.OY
