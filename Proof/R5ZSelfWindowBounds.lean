import R5ZSelfRank
import R5ZCantorLiftTowerExact
/-! 用第 2、3 支的分列表给零层窗口的两端定字。 -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
namespace R5ZSelfWindow
open OmegaY.Normalization Scale Table Machine OmegaY.Expansion Dynamics
open OmegaY.PTO (rho)
open R5Z.LetterRun R5Z.StrongRun
open R5ZSelfWriteY (Valid represent)
open R5ZYLiftPosition (weak b)
open R5Z.Cantor.Queries.LiftRun.Tower (image rank_all split)
open R5ZSelfRank (Local dst bracketB)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5ZChain.RankBridge (window inner_suffix)
open scoped Ordinal

def topGrid (k : ℕ) : Grid := R5ZSelfRank.grid.take 3 ++
  [[some (bare 0 1),some (bare 1 1),some (bare 2 k)]]

theorem third : b 3 = [1,3,10,37] := by
  obtain ⟨s,e,_,l,r⟩ := represent (g:=topGrid 1) (by unfold Valid;decide +kernel)
  have v := (restore_records (quickInput_ok s)).shows
  rw [r,l] at v
  have a (i j : ℕ) (k : i < j) (g : j < 4) : R5Z.Letter.Slot (code s) i j (some (bare i 1)) := by
    have h : ∀ x ∈ List.range 4, ∀ y ∈ List.range 4, x < y →
        strength ((restore (topGrid 1)).cols y) x = some (bare x 1) := by decide +kernel
    rw [← h i (List.mem_range.mpr (k.trans g)) j (List.mem_range.mpr g) k]
    exact strength_slot (v g) i
  have f : (code s).Full 4 1 := by
    intro h i j g
    exact ⟨fun u => ⟨Table.lt u,loc u,(a i j (Table.lt u) g).2 _ u⟩,
      fun ⟨k,m,t⟩ => Table.lower (a i j k g).1 m t⟩
  have q : (weak 3).val = s := code_injective (R5ZYLiftPosition.full_unique
    (R5ZYLiftPosition.saturated 1 3) f (by rw [code_n];exact (R5ZYLiftPosition.sizes 3).2) l)
  rw [b,q,e,R5ZFullWriteY.digits_eq];decide +kernel

theorem thirdStrong : strong (b 3) = [1,2,5,15,52] := by
  obtain ⟨s,e,_,_,r⟩ := represent (g:=topGrid 0) (by unfold Valid;decide +kernel)
  have p : changeLast Nat.pred (b 3) = s.val := by
    rw [third,e,R5ZFullWriteY.digits_eq];decide +kernel
  rw [b,R5ZYLiftPosition.strong_by_rows (R5ZYLiftPosition.weak_high (by decide : 1 ≤ 3))]
  change changeLast Nat.succ (R5Z.LetterRun.decode (moveTable (rows (source (b 3))))) = _
  rw [R5Z.StrongRun.source,p,show rows (feed s.val).raw.cache = topGrid 0 from r,R5ZFullWriteY.digits_eq]
  decide +kernel

def start : List ℕ := [1,4,2,5,15]

theorem tower {n : ℕ} (l : 1 ≤ n) : ∃ s, Local (image n) s ∧
    s.val.val = [1,4] ++ (strong (b n)).tail := by
  have h := R5ZYLiftPosition.epsilon l
  have r : R (image n) < R5Global.Level.root 0 := by
    rw [←rank_all];exact OmegaY.PTO.child_lt (OmegaY.PTO.root 2) (by decide) n
  have t : 0 < R (image n) := by
    rw [←rank_all];apply R5Global.positive;intro e
    have w : (weak n).val.val.length = n+1 := (R5ZYLiftPosition.sizes n).2
    rw [e] at w;simp at w
  obtain ⟨s,a,_⟩ := window t r
  have f : ω ^ R (image n) = R (image n) := by rw [←rank_all,←generated_rank];exact h.2
  obtain ⟨u,e,d,q,p⟩ := inner_suffix a f
  obtain ⟨m,j,_⟩ := output_spec h
  have z := R5Z.Letter.unique m.toThin j d.toThin q
    ((output_rank h).trans ((generated_rank _).trans ((rank_all n).trans p.symm)))
  have k : strong (b n) = 1 :: s.val.val.drop 2 := (congrArg Subtype.val z).trans e
  have y : s.val.val.take 2 = [1,4] := (R5Series.Figure.Gate.Zero.lower a.1).2.2.1
  refine ⟨_,a,?_⟩
  rw [k,List.tail_cons,←y,List.take_append_drop]

theorem lower : ∃ s, Local (image 2) s ∧ s.val.val = start := by
  obtain ⟨s,a,e⟩ := tower (by decide : 1 ≤ 2)
  have g : strong (b 2) = [1,2,5,15] := by
    rw [R5ZYLiftPosition.second.2];exact R5ZYLiftPosition.actual_strong true
  rw [g] at e;exact ⟨s,a,e⟩

theorem upper : ∃ s, Local (image 3) s ∧ s.val.val = start ++ [52] := by
  obtain ⟨s,a,e⟩ := tower (by decide : 1 ≤ 3)
  rw [thirdStrong] at e;exact ⟨s,a,e⟩

theorem interval {x : Cut} {s : GeneratedExpr} (a : Local x s) :
    (R (image 2) < R x ∧ R x < R (image 3)) ↔ start < s.val.val ∧ s.val.val < start ++ [52] := by
  obtain ⟨u,v,l⟩ := lower
  obtain ⟨t,b,h⟩ := upper
  rw [←l,show u.val.val ++ [52] = t.val.val by rw [l,h],R5TriProbe.compare,R5TriProbe.compare]
  exact and_congr (v.1.1.lt a.1.1).symm (a.1.1.lt b.1.1).symm

theorem splitHere : R (image 2) < R dst ∧ R dst < R (image 3) :=
  ⟨bracketB.1,bracketB.2.trans (split 1).2⟩

theorem between {p z : List ℕ} {b : ℕ} (l : p < z) (h : z < p ++ [b]) :
    ∃ k w, z = p ++ k :: w ∧ k < b := by
  induction p generalizing z with
  | nil =>
    cases z with
    | nil => exact (lt_irrefl _ l).elim
    | cons k w => exact ⟨k,w,rfl,(List.cons_lt_cons_iff.mp h).resolve_right fun m => List.not_lt_nil _ m.2⟩
  | cons i p ih =>
    cases z with
    | nil => exact (List.not_lt_nil _ l).elim
    | cons j z =>
      rw [List.cons_append,List.cons_lt_cons_iff] at h
      rw [List.cons_lt_cons_iff] at l
      obtain ⟨rfl,ll⟩ := l.resolve_left (by rintro lt;rcases h with h|h; exact lt.asymm h;exact lt.ne h.1.symm)
      obtain ⟨k,w,e,b⟩ := ih ll ((h.resolve_left (lt_irrefl _)).2)
      exact ⟨k,w,by rw [e];rfl,b⟩

theorem digits {x : Cut} {s : GeneratedExpr} (a : Local x s)
    (g : R (image 2) < R x ∧ R x < R (image 3)) (f : ω ^ R x = R x) :
    ∃ k w, s.val.val = start ++ k :: w ∧ 4 ≤ k ∧ k ≤ 51 := by
  have v := (interval a).mp g
  obtain ⟨k,w,e,h⟩ := between v.1 v.2
  obtain ⟨t,d,m,_⟩ := inner_suffix a f
  rw [e] at d
  have z : t.val = [1,2,5,15] ++ k :: w := d
  have u := m.high (i:=4) (by decide) (by simp [len,z])
  simp [z] at u
  exact ⟨k,w,e,u,Nat.le_of_lt_succ h⟩
end R5ZSelfWindow
