import R5ZHZYScanRead
/-! 将 R5WChangesPanel 的首差论证搬到有限块真实切。 -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5ZHZYScan.Times
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent R5WModelReview OneY.PairPTO.ACA Second
open R5WInternal R5WChanges R5WRegister
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZHZYCover.Price.Shape
open R5WChart (Rows Longer)
noncomputable section
variable {U A B K S : Type} {V : Nat → U → U → Prop} {H : HeadData V} {m b : ℕ}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B] [LinearOrder K]
  {Y : Rows H} {c : Y.Occ → Block m b (O H)} (L : Layout c) (q : Rising c)
  (T : Cut c → Fibre H K S) {u e : Cut c}

def Gate (e : Cut c) := e = first c ∨ (∃ k h, e = bare c k h true) ∨ ∃ x, e = paid c x true

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem gate_due (x : Old V) (i : Num V) : Gate (due c x i) := by
  unfold due bareDue
  split
  · exact .inr (.inr ⟨_,rfl⟩)
  split
  · exact .inr (.inl ⟨_,_,rfl⟩)
  exact .inl rfl
/-- Comparison after the root prefix. Tail coordinates are actual addition,
so a one-step deletion works even when the left index is nonstandard. -/
def rest (cell : Old V → Num V → Head H A) (e : Cut c) (r : Old V) (i : Num V) :=
  cell r (add R (L.cut q e r) i)

structure Panel (A B : Type) [LinearOrder A] [LinearOrder B] where
  names : BareRun.Named H
  cell : Old V → Num V → Head H A
  body : Old V → B
  live : ∀ t r, (T t).member r → ∀ i, i < Y.len r → cell r i ≠ ⊥
  order : ∀ t r, (T t).member r → ∀ i, L.cut q (first c) r ≤ i → i < Y.len r → cell r (R.S i) ≤ cell r i
  name : ∀ t r, (T t).member r → (T t).name r = label (cell r (L.cut q t r))
  key : ∀ t r s, (T t).member r → (T t).member s →
    ((T t).key r < (T t).key s ↔ Before (rest R L q cell t r) (rest R L q cell t s) (body r) (body s))

variable {R L q T} (d : Panel R L q T A B)

/-- Cover the reduced prefixes met on the surviving records. Before the
first positive cut a head after the paid part can be compared directly
with a bare head by comparing the complete reduced words. -/
structure Prices (d : Panel R L q T A B) (e : Cut c) where
  word : Cut c → Num V → WithBot A
  rise : ∀ i j, Gate i → Gate j → i < j → Diff (word i) (word j)
  outside : Gate e → ∀ r, (T e).member r → ∀ i, Y.len r = i →
    ∀ p : O H ×ₗ A, d.cell r i = ↑p → word e R.zero < ↑(ofLex p).2
  advance : ∀ r, (T e).member r → ∀ i, L.cut q (first c) r ≤ i → i < Y.len r →
    ∀ p : O H ×ₗ A, d.cell r i = ↑p → ∃ q k, Push q (word (due c r i)) (ofLex p).2 k ∧
      (i = R.zero → q = fun _ => ⊥) ∧ ∀ j, i = R.S j → q = word (due c r j)

namespace Panel
include d

theorem lt (i j : Num V) : (letI := numOrder H; i < j) ↔ i < j :=
  (num_lt d.names i j).symm.trans (by rw [R.less])

theorem le (i j : Num V) : (letI := numOrder H; i ≤ j) ↔ i ≤ j :=
  (@not_lt _ (numOrder H) j i).symm.trans ((not_congr (d.lt _ _)).trans not_lt)

theorem later (r : Old V) (u : Cut c) : L.cut q (first c) r ≤ L.cut q u r :=
  (d.le _ _).mp (L.mono q r (bottom c _))

theorem changed (a : Adjacent u e) (r : Old V) (ne : L.cut q u r ≠ L.cut q e r) :
    L.cut q u r < Y.len r ∧ due c r (L.cut q u r) = e ∧ Gate e ∧ L.cut q e r = R.S (L.cut q u r) := by
  obtain ⟨l,f,_,s⟩ := L.changed q a r ne
  have eq (i) : i < L.cut q e r ↔ i < R.S (L.cut q u r) := by
    rw [R5WBlocks.lt_next,← d.lt,← d.le];exact s i
  exact ⟨(d.lt _ _).mp l,f,f ▸ gate_due _ _,le_antisymm (le_of_not_gt fun h => ((eq _).mp h).false)
    (le_of_not_gt fun h => ((eq _).mpr h).false)⟩

theorem head (u : Cut c) (r : Old V) : rest R L q d.cell u r R.zero = d.cell r (L.cut q u r) := by
  rw [rest,R5WInternal.add,PA.Arithmetic.add_zero]

theorem one (a : Adjacent u e) (r : Old V) (ne : L.cut q u r ≠ L.cut q e r) :
    rest R L q d.cell e r = rest R L q d.cell u r ∘ R.S := by
  funext i
  rw [rest,(d.changed a r ne).2.2.2,add_left];rfl

def edit (a : Adjacent u e) (survive : ∀ r, (T e).member r → (T u).member r) :
    Edit R (T u) (T e) A B where
  row := rest R L q d.cell u
  new := rest R L q d.cell e
  body := d.body
  before r s m p := d.key u r s (survive r m) (survive s p)
  after := d.key e
  oldName r m := by rw [d.name _ _ (survive r m),d.head]
  name r m := by rw [d.name _ _ m,d.head]
  weak r m := by
    rw [d.head,d.head]
    by_cases h : L.cut q u r = L.cut q e r
    · rw [h]
    obtain ⟨l,_,_,f⟩ := d.changed a r h
    rw [f]; exact d.order _ _ m _ (d.later _ _) l

theorem motion (a : Adjacent u e) (survive : ∀ r, (T e).member r → (T u).member r)
    (cost : Prices d e) (b : Label H) : Change (T u) (T e) b := by
  apply (d.edit a survive).change
  by_cases moves : ∃ x, (T e).member x ∧ L.cut q u x ≠ L.cut q e x
  case neg =>
    left
    intro x h
    have eq := not_not.mp (fun l => moves ⟨x,h,l⟩)
    funext i; simp only [edit,rest,eq]
  obtain ⟨x,m,ne⟩ := moves
  obtain ⟨l,du,gate,_⟩ := d.changed a x ne
  obtain ⟨p,hp⟩ := WithBot.ne_bot_iff_exists.mp (d.live e x m _ l)
  obtain ⟨_,k,pivot,_⟩ := cost.advance x m _ (d.later x u) l p hp.symm
  rw [du] at pivot
  refine .inr ⟨cost.word e,⟨?_⟩⟩
  intro r hr
  by_cases eq : L.cut q u r = L.cut q e r
  · refine .inl ⟨by funext i; simp only [edit,rest,eq],?_⟩
    intro z hz
    simp only [edit,d.head] at hz
    have first : (⊥ : WithBot A) < cost.word e R.zero :=
      lt_of_lt_of_le (WithBot.bot_lt_coe _) ((R5WBlocks.zero_le R k).eq_or_lt.elim
        (fun h => h.symm ▸ pivot.last.ge) (pivot.low _))
    by_cases live : L.cut q u r < Y.len r
    case neg =>
      let a := (ofLex z).2
      let w := fun i : Num V => if i = R.zero then (↑a : WithBot A) else ⊥
      have low (i : Num V) (l : i < R.zero) : False := (R5WBlocks.zero_le R i).not_gt l
      refine ⟨fun _ => ⊥,w,R.zero,⟨fun _ l => (low _ l).elim,by simp [w,a],
        fun _ l => (low _ l).elim,fun _ l => if_neg l.ne'⟩,
        ⟨_,fun _ l => (low _ l).elim,first⟩,R.zero,fun _ l => (low _ l).elim,?_⟩
      simp only [w,if_pos rfl]
      have le : L.cut q u r ≤ Y.len r := le_of_not_gt fun m =>
        ((d.lt _ _).mp ((L.slot q u r _).mp ((d.lt _ _).mpr m)).1).false
      exact cost.outside gate r hr _ (le_antisymm (not_lt.mp live) le) z hz
    have late : e < due c r (L.cut q u r) := by
      apply lt_of_not_ge
      intro le
      have l0 := (L.slot q e r _).mpr ⟨(d.lt _ _).mpr live,le⟩
      exact ((d.lt _ _).mp l0).ne eq
    obtain ⟨prevWord,j,push,start,prev⟩ := cost.advance r hr _ (d.later _ _) live z hz
    refine ⟨prevWord,_,j,push,?_,cost.rise _ _ gate (gate_due ..) late⟩
    rcases R.cases_num (L.cut q u r) with empty|⟨i,w⟩
    · rw [start empty]
      exact ⟨R.zero,fun t ht => ((R5WBlocks.zero_le R t).not_gt ht).elim,
        first⟩
    rw [prev i w]
    have ii : i < L.cut q u r := by rw [w,R5WBlocks.lt_next]
    obtain ⟨sm,l0⟩ := (L.slot q u r i).mp ((d.lt _ _).mpr ii)
    exact cost.rise _ _ (gate_due ..) gate (l0.trans_lt a.1)
  obtain ⟨lr,ev,_,_⟩ := d.changed a r eq
  obtain ⟨z,headEq⟩ := WithBot.ne_bot_iff_exists.mp (d.live e r hr _ lr)
  obtain ⟨prevWord,j,push,_⟩ := cost.advance r hr _ (d.later _ _) lr z headEq.symm
  rw [ev] at push
  exact .inr ⟨d.one a r eq,z,prevWord,j,(d.head u r).trans headEq.symm,push⟩
end Panel
end
end R5ZHZYScan.Times
