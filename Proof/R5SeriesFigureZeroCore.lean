import R5SeriesFigureZeroLocate

/-! 双侧独立余类判据。只需处理 J 以下的主项和正父号代换后第一次严格跌落的主项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Series.Figure.Gate.Zero
open BTBMS (Forest)
variable {K j r i n : ℕ} {p q s t : Data}

def CoreY (K : ℕ) (s : List ℕ) := Clean s ∧ (s < [1,K+4,2,K+6,4] ∨
  indexY s < stopY s ∧ spanY s ≠ s.length)

def CoreB (K : ℕ) (x : Forest) := TBMS.Native.Column.nil ∉ (R4Validity.enc x).columns.tail ∧
  (x < (Nest.Power.row K 0).2 ∨ indexB x < stopB x ∧ spanB x ≠ x.cols.length)

instance (K : ℕ) (s : List ℕ) : Decidable (CoreY K s) := by unfold CoreY;infer_instance
instance (K : ℕ) (x : Forest) : Decidable (CoreB K x) := by unfold CoreB;infer_instance

theorem below_j (a : Short K s) : s.1 < [1,K+4,2,K+6,4] ↔ s.2 < (Ord.Jk (K+1)).val.val := by
  have h := a.1.lt (short_good (good_seed K 0)).1;rw [Gate.front,Gate.start] at h;exact h

theorem clean_b (a : Short K s) : Clean s.1 ↔ TBMS.Native.Column.nil ∉ (cols s).tail := by
  obtain ⟨v,z,rfl,t⟩ := real a
  change Clean v.val.val ↔ R5Global.Ordinary.Solid (R5PointAnchor.code z).columns.tail
  rw [ordinary_iff t];exact and_iff_right (R5Global.Ordinary.front t.1.info.1)

theorem test (a : Short K s) : CoreY K s.1 ↔ CoreB K s.2 := by
  have h := Gate.start K;rw [Nest.Power.zero_row] at h
  rw [CoreY,CoreB,below_j a,h,clean_b a,← Nest.Floor.wide]
  by_cases l : s.2 < (Ord.Jk (K+1)).val.val
  · simp only [l,true_or,and_true];rfl
  rw [or_iff_right l,or_iff_right l]
  apply and_congr_right;intro _
  rcases locate a (le_of_not_gt l) with g|⟨j,r,p,w⟩
  · rw [(all_indices g).1,(all_indices g).2,(all_stops g).1,(all_stops g).2];simp
  obtain ⟨x,y,b,c⟩ := w.sync a.1
  rw [x,y,b,c,offset]
  split
  · next g =>
    obtain ⟨u,v⟩ := w.complete a.1 g
    rw [ne_eq,ne_eq,u,v]
  simp

theorem classify (a : Short K s) (c : Clean s.1) (h : ¬CoreY K s.1) :
    Good K s ∨ ∃ j r p, Roof K j r p ∧ Occupied K j r p s := by
  have l : (Ord.Jk (K+1)).val.val ≤ s.2 := le_of_not_gt fun m => h ⟨c,.inl ((below_j a).mpr m)⟩
  rcases locate a l with g|⟨j,r,p,w⟩
  · exact .inl g
  refine .inr ⟨_,_,_,w.left.roof,?_⟩
  rcases Nat.eq_zero_or_pos r with rfl|g
  · exact (w.zero a.1).mpr c
  obtain ⟨i,_,b,_⟩ := w.sync a.1
  apply (w.complete a.1 g).1.mp
  by_contra z
  exact h ⟨c,.inr ⟨by rw [i,b,offset,if_pos g];omega,z⟩⟩

theorem sync (a : Index K q) (w : Roof K j r p) (l : q.2 < p.2) :
    (pack j r p q).1.length = j+q.1.length ∧ width (pack j r p q) = j+width q := by
  refine ⟨?_,width_pack w q⟩
  rcases Nat.eq_zero_or_pos r with rfl|g
  · exact (read_pack w a l).2.2.2.2.2.2.1
  exact length_pack w g a l

theorem reduced (a : Short K s) (h : ¬CoreY K s.1) :
    Good K s ∨ (∃ j r p q, Roof K j r p ∧ Short K q ∧ q.2 < p.2 ∧ s = pack j r p q ∧
      q.1.length < s.1.length ∧ width q < width s) ∨
    (∃ p q, Short K p ∧ Short K q ∧ Fits p q ∧ s = add p q ∧
      p.1.length < s.1.length ∧ q.1.length < s.1.length ∧ width p < width s ∧ width q < width s) := by
  by_cases c : Clean s.1
  · rcases classify a c h with g|⟨j,r,p,b,q,d,l,rfl⟩
    · exact .inl g
    obtain ⟨e,f⟩ := sync d b l
    have z := b.wide
    exact .inr (.inl ⟨_,_,_,_,b,⟨d,l.trans (All.double b.good).below⟩,l,rfl,by omega,by omega⟩)
  obtain ⟨_,_,u,v,f,rfl⟩ := (factor a).mp c
  exact .inr (.inr ⟨_,_,u,v,f,rfl,(sizes u v).2.2⟩)

end R5Series.Figure.Gate.Zero
