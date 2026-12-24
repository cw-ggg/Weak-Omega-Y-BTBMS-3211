import R5WChangesPanel
import R5WBlocksRows

/-! Keep a height exactly when no later height of this prefix is larger. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WPrices
open R5WInternal R5WCode R5WBlocks R5WChanges OneY.PairPTO.ACA Geo Second Classical
noncomputable section
variable {N A : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {n : Nat} (D : Decoder n) {c i j k l : N}

def val (c i : N) := R.right (get R c i)

def keep (c k i : N) := ∀ j < k, i < j → ¬ W (indexOf D.compare.program) (val R c i) (val R c j)

def maxima : Scan where
  hit B z := keep B D (B.left (B.left z)) (B.right (B.left z)) (B.right z)
  test := by
    have u := Raw.PR.id.left
    have x := u.left.left
    have q := call_pr _ D.compare.bounded (get_pr x u.right).right (get_pr x Raw.PR.id.right).right
    refine (((u.right.lt Raw.PR.id.right).imp q.neg).allBound Raw.PR.id.left.right).of_iff ?_
    intro M _ _ Y B x
    simp only [keep,val,B.left_pair,B.right_pair]

theorem sees (c k i : N) : (maxima D).sees R (R.pair c k) i ↔ keep R D c k i := by
  simp only [Scan.sees,maxima,R.left_pair,R.right_pair]

def count (c k i : N) := (maxima D).count R (R.pair c k) i

theorem agree (h : ∀ t < i, keep R D c k t ↔ keep R D c l t) :
    ∀ t ≤ i, count R D c k t = count R D c l t := by
  apply induction_num R ((R.M.idFn.le (R.M.K i)).imp
    (((maxima D).admitted R (R.pair c k)).eq ((maxima D).admitted R (R.pair c l))))
  · intro; simp only [Scan.init]
  intro t ih b
  have a := (next R).mp b
  rw [Scan.step,Scan.step,ih a.le,sees,sees,h t a]

theorem pos {s : N} (h : s < count R D c k i) :
    ∃ t, t < i ∧ keep R D c k t ∧ count R D c k t = s := by
  obtain ⟨t,b,p,e⟩ := (maxima D).choose_index R h
  exact ⟨t,b,(sees ..).mp p,e⟩

theorem inc (h : keep R D c k i) (b : i < j) : count R D c k i < count R D c k j :=
  (maxima D).strict R ((sees ..).mpr h) b

theorem flat (b : i ≤ j) (h : ∀ t, i ≤ t → t < j → ¬keep R D c k t) :
    count R D c k i = count R D c k j := by
  refine le_antisymm ((maxima D).mono R _ b) (le_of_not_gt fun l => ?_)
  obtain ⟨t,a,p,e⟩ := pos R D l
  exact h _ (le_of_not_gt fun u => (inc R D p u).ne e) a p

def word (c : N) (f : N → A) (k s : N) : WithBot A :=
  if h : s < count R D c k k then ↑(f (pos R D h).choose) else ⊥

theorem at_keep (f : N → A) (b : i < k) (p : keep R D c k i) :
    word R D c f k (count R D c k i) = ↑(f i) := by
  rw [word,dif_pos (inc R D p b)]
  have u := (pos R D (inc R D p b)).choose_spec
  exact congrArg (fun t => (↑(f t) : WithBot A))
    ((maxima D).unique R ((sees ..).mpr u.2.1) ((sees ..).mpr p) u.2.2)

theorem zero_word (c : N) (f : N → A) : word R D c f R.zero = fun _ => ⊥ := by
  funext t
  rw [word,dif_neg (by rw [count,Scan.init];exact (zero_le R _).not_gt)]

variable [LinearOrder A] {f : N → A}

def Reads (c : N) (f : N → A) (k : N) := ∀ i < k, ∀ j < k,
  W (indexOf D.compare.program) (val R c i) (val R c j) ↔ f i < f j

variable {R D}

theorem Reads.iff_keep (r : Reads R D c f k) (b : i < k) :
    keep R D c k i ↔ ∀ t < k, i < t → f t ≤ f i := by
  exact forall_congr' fun t => forall_congr' fun a => forall_congr' fun _ =>
    (not_congr (r i b t a)).trans not_lt

theorem Reads.anti (r : Reads R D c f k) : Antitone (word R D c f k) := by
  intro i j h
  by_cases b : j < count R D c k k
  · obtain ⟨x,l,p,rfl⟩ := pos R D (h.trans_lt b)
    obtain ⟨y,t,q,rfl⟩ := pos R D b
    rw [at_keep R D f l p,at_keep R D f t q,WithBot.coe_le_coe]
    rcases (le_of_not_gt fun e => h.not_gt (inc R D q e)).eq_or_lt with e|e
    · rw [e]
    exact (r.iff_keep l).mp p y t e
  rw [word,dif_neg b]; exact bot_le

theorem Reads.short (r : Reads R D c f k) (b : i ≤ k) : Reads R D c f i :=
  fun _ h _ g => r _ (h.trans_le b) _ (g.trans_le b)

theorem Reads.pre (r : Reads R D c f k) (b : i ≤ k) {s : N} (l : s < count R D c k i) :
    word R D c f k s = word R D c f i s := by
  obtain ⟨x,a,u,rfl⟩ := pos R D l
  have ok : keep R D c i x := fun t h => u t (h.trans_le b)
  have eq : count R D c k x = count R D c i x := by
    refine agree R D (fun t h => ⟨fun q v y => q v (y.trans_le b),?_⟩) x le_rfl
    intro q v y tv
    by_cases d : v < i
    · exact q _ d tv
    have l1 := ((r.short b).iff_keep (h.trans a)).mp q x a h
    have l2 := (r.iff_keep (a.trans_le b)).mp u v y (a.trans_le (le_of_not_gt d))
    exact mt (r _ ((h.trans a).trans_le b) _ y).mp (not_lt.mpr (l2.trans l1))
  rw [at_keep R D f (a.trans_le b) u,eq,at_keep R D f a ok]

theorem Reads.push (r : Reads R D c f (R.S k)) :
    Push (word R D c f k) (word R D c f (R.S k)) (f k) (count R D c (R.S k) k) := by
  have l := (lt_next R (i := k)).mpr le_rfl
  have p : keep R D c (R.S k) k := fun _ a t _ => t.not_ge ((lt_next R).mp a)
  have endp := at_keep R D f l p
  refine ⟨fun _ => r.pre l.le,endp,fun _ b => endp.symm.le.trans (r.anti b.le),?_⟩
  intro s b
  have e : count R D c (R.S k) (R.S k) = R.S (count R D c (R.S k) k) := by
    unfold count; rw [Scan.step,if_pos ((sees ..).mpr p)]
  rw [word,dif_neg (not_lt.mpr (e.trans_le ((next R).mpr b)))]
end
end R5WPrices
