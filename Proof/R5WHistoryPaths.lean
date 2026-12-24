import R5WHistoryAnswers

/-! Eliminate the reachability program by least counterexample inside the
arithmetic model. For both basic queries even the reply program disappears. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WHistory
open R5WInternal R5WCode OneY.PairPTO.ACA Geo
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {a t x c k y i p : N}

def Via (t : N) (e : N → N → Prop) (i p : N) :=
  ∀ s : N → Prop, Ad R.M s → s p →
    (∀ u < t, ∀ v < u, e u v → s v → s u) → s i

def FirstEdge (x i p : N) := Parent R (get R x i) R.zero p

def OnceEdge (x i p : N) := let c := get R x i
  let bare := R.right (get R c R.zero) = R.zero
  (bare ∧ Parent R c R.one p) ∨ (¬bare ∧ Parent R c R.zero p)

theorem mark_ad (a p : N) : Ad R.M (fun i => Reaches R a i p) := by
  obtain ⟨c,_,k⟩ := lookup_pr
  have input : Fn R.M (fun i => R.pair (R.pair a p) i) := by
    rw [R.p];exact (R.M.K _).pair R.M.idFn
  exact (R.run_def c input (R.M.K R.one)).of_eq fun i =>
    (R.run_iff (k R (R.pair (R.pair a p) i))).trans eq_comm

variable {R}

theorem Correct.via (h : Correct R a t) (li : i < t) (lp : p < t)
    {e : N → N → Prop} (read : ∀ u < t, ∀ v < u, reply R a u = R.S v ↔ e u v) :
    Reaches R a i p ↔ Via R t e i p := by
  have mark := mark_ad R a p
  constructor
  · intro yes s hs init step
    by_contra miss
    obtain ⟨u,⟨l,r,n⟩,low⟩ := R.M.least ((R.M.idFn.lt (R.M.K t)).and (mark.and hs.neg)) ⟨i,li,yes,miss⟩
    rcases (h u l p lp).mp r with rfl|⟨v,b,d,g⟩
    · exact n init
    exact n (step u l v b ((read u l v b).mp d) (by
      by_contra fail
      exact b.not_ge (low v ⟨b.trans l,g,fail⟩)))
  intro yes
  exact yes _ mark ((h p lp p lp).mpr (.inl rfl)) fun u l v b d g =>
    (h u l p lp).mpr (.inr ⟨v,b,(read u l v b).mpr d,g⟩)

theorem Answer.parent (r : Answer R c k y) (p : N) : y = R.S p ↔ Parent R c k p := by
  rcases r with ⟨l,rfl⟩|⟨n,rfl⟩
  · exact (and_iff_right l).symm
  have l : R.zero < R.S p := by rw [R.z,R.s,R.M.lt_next_iff];exact R.M.zero _
  exact iff_of_false l.ne fun e => n e.1

theorem Simple.first (h : Simple R x t) (li : i ≤ t) (p : N) :
    reply R (blank R x t) i = R.S p ↔ FirstEdge R x i p := (h i li).1.parent p

theorem Simple.once (h : Simple R x t) (li : i ≤ t) (p : N) :
    reply R (R5WHistory.once R x t) i = R.S p ↔ OnceEdge R x i p := by
  by_cases e : R.right (get R (get R x i) R.zero) = R.zero
  · simpa only [OnceEdge,e,true_and,not_true,false_and,or_false] using ((h i li).2.1 e).parent p
  simpa only [OnceEdge,e,false_and,not_false_eq_true,true_and,false_or] using ((h i li).2.2 e).parent p

def Above (R : RawModel W) (x t p : N) := ∃ y < t, FirstEdge R x t y ∧ Via R t (FirstEdge R x) y p

def Old (R : RawModel W) (x t r p : N) := ∃ y < r, OnceEdge R x r y ∧ Via R t (OnceEdge R x) y p

theorem above_iff (h : Simple R x t) (a : CheckRow R x t (get R x t)) (l : p < t) :
    Below R x t p ↔ Above R x t p := by
  refine exists_congr fun y => and_congr_right fun b => and_congr_right fun _ => ?_
  exact a.1.via b l fun _ u _ _ => h.first u.le _

theorem old_iff (h : Simple R x t) (a : CheckRow R x t (get R x t)) {r : N} (le : r ≤ t) (l : p < t) :
    Prior R x t r p ↔ Old R x t r p := by
  refine exists_congr fun y => and_congr_right fun b => and_congr (h.once le _) ?_
  exact a.2.1.via (b.trans_le le) l fun _ u _ _ => h.once u.le _

def Cut (R : RawModel W) (x t k p : N) :=
  let c := get R x t
  ∃ y < t, Via R t (fun u v => reply R (args R x t c k) u = R.S v) y p ∧
    ((k = R.zero ∧ t = R.S y) ∨ ∃ j < k, k = R.S j ∧ Parent R c j y)

structure Laws (R : RawModel W) (x t k p : N) : Prop where
  lower : p < t
  parent : Parent R (get R x t) k p
  cut : Cut R x t k p
  above : Above R x t p
  root : R.zero < k ∨ R.right (get R (get R x t) R.zero) ≠ R.zero → Old R x t t p
  support : ∀ r < t, Above R x t r → p < r → Old R x t r p

variable {u b : N}

theorem Inspect.laws (a : Inspect R u) (s : Readable R u) (m : Listed R u b x)
    (lt : t < len R x) (bt : b ≤ t) (hk : k < len R (get R x t)) : ∃ p, Laws R x t k p := by
  have row := ((a.layer m).2 t lt bt).1
  have read := s.simple m lt
  obtain ⟨p,l,v,⟨correct,y,ly,path,start⟩,above,r,old⟩ := row.2.2 k hk
  exact ⟨p,l,v,⟨y,ly,(correct.via ly l (fun _ _ _ _ => Iff.rfl)).mp path,start⟩,
    (above_iff read row l).mp above,fun e => (old_iff read row le_rfl l).mp (r e),
    fun z h f g => (old_iff read row h.le l).mp (old z h ((above_iff read row h).mpr f) g)⟩

theorem Inspect.continuous (a : Inspect R u) (s : Readable R u) (m : Listed R u b x)
    (lt : t < len R x) (br : b ≤ p) (pt : p < t) (h : Above R x t p) (pi : p < i) (it : i < t) :
    Above R x i p := by
  have row := (a.layer m).2 t lt (br.trans pt.le)
  have hi := it.trans lt
  exact (above_iff (s.simple m hi) ((a.layer m).2 i hi (br.trans pi.le)).1 pi).mp
    (row.2.1 p pt br ((above_iff (s.simple m lt) row.1 pt).mpr h) i it pi)

theorem Inspect.owner (a : Inspect R u) (s : Readable R u) (m : Listed R u (R.S p) x)
    (lt : t < len R x) (bt : R.S p ≤ t) : Above R x t p := by
  have l : p < R.S p := by rw [R.s,R.M.lt_next_iff]
  have row := (a.layer m).2 t lt bt
  exact (above_iff (s.simple m lt) row.1 (l.trans_le bt)).mp (row.2.2.2 p l rfl)
end
end R5WHistory
