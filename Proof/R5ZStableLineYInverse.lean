import R5ZStableLineYRecover
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZStableLineY
open R5Z R5Z.Outer R5Z.OY R5Z.Fee R5Z.Failure R5ZStableScanY
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {x i j d : ℕ}

variable {xs pre : List ℕ}
open R5Z.Fee.Pieces R5Z.Failure.FeeStar
variable {w : Y} {t : YTree}
variable {ts : List YTree} {n : ℕ}

def Visit (s : Expr) (w : Y) (x : ℕ) :=
  x < len s → OY.Direct (code s) 2 x ∧ ¬omitRoot w x

theorem next_visit (a : Input s) (e : s.val = fullHead w) (r : Root s x)
    (p : Restored s x t) : Visit s w (ystop s.val x) := by
  intro l
  refine ⟨(next_root a r.direct).2 l,?_⟩
  intro cut
  unfold omitRoot at cut
  have h := of_decide_eq_true cut
  rw [←e] at h
  obtain ⟨_,_,_,k,j,m,v,b,z⟩ := h
  have u := ((roots_spec a e).2 _).mp m
  have c := r.bounds
  rcases lt_trichotomy j x with y|rfl|y
  · exact (next_root a u).1 _ y (by omega) r.direct
  · exact p.keep v (by omega) k
  exact (next_root a r.direct).1 _ y (by omega) u

def visit (s : Expr) (w : Y) (x n : ℕ) :=
  ((scanRoots s.val x n).filter fun i => !(omitRoot w i)).mapM (child s.val)

theorem recover_tail (a : Input s) (e : s.val = fullHead w)
    (r : ∀ i ∈ roots w, Root s i) (l : len s ≤ x+n) (v : Visit s w x)
    (u : visit s w x n = some ts) : emit ts x = some (s.val.drop x) := by
  induction n generalizing x ts with
  | zero =>
    have h : ts = [] := (Option.some.inj u).symm
    rw [h,List.drop_eq_nil_of_le (show len s ≤ x by omega)];rfl
  | succ n ih =>
    change (((if x < len s then x :: scanRoots s.val (ystop s.val x) n else
      []).filter (fun i => !(omitRoot w i))).mapM (child s.val)) = _ at u
    split at u
    next b =>
      obtain ⟨y,z⟩ := v b
      have q := r _ (((roots_spec a e).2 _).mpr y)
      rw [List.filter_cons,if_pos (by simp [Bool.eq_false_iff.mpr z]),List.mapM_cons] at u
      simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at u
      obtain ⟨t,h,rest,k,rfl⟩ := u
      have p := restored a q h
      have w := q.bounds
      have tail := ih (x:=ystop s.val x) (ts:=rest) (by omega) (next_visit a e q p) k
      obtain ⟨xs,g,m,j⟩ := p.run
      rw [emit_cons,g,Option.bind_some,m,tail,Option.bind_some,j]
    next b =>
      have h : ts = [] := (Option.some.inj u).symm
      rw [h,List.drop_eq_nil_of_le (le_of_not_gt b)];rfl

/-- 上游部分扫描的整个成功域，无额外根数、私价或可见性假设。 -/
theorem inverse (f : yFace.Fin w) (h : stable w = true) (u : read w = some ts) :
    writeY ts = some w := by
  obtain ⟨s,e,_,a,_,_,_,_,_,r⟩ := R5ZStableEntryY.readY f h
  have v : Visit s w 3 := by
    intro b
    refine ⟨first_root a b,?_⟩
    intro cut
    unfold omitRoot at cut
    obtain ⟨_,_,_,_,j,m,_,k,_⟩ := of_decide_eq_true cut
    have := ((r j).mp m).direct.1.left;omega
  have l : len s ≤ 3+w.length := by simp [len,e,fullHead];omega
  have run : visit s w 3 w.length = some ts := by rw [visit,e];exact u
  have k := recover_tail a e (fun i => (r i).mp) l v run
  rw [writeY,k,e]
  obtain ⟨xs,rfl,_⟩ := f.1.2
  rfl

theorem read_unique {v : Y} (f : yFace.Fin w) (h : stable w = true) (u : read w = some ts)
    (b : yFace.Fin v) (k : stable v = true) (t : read v = some ts) : w = v :=
  Option.some.inj ((inverse f h u).symm.trans (inverse b k t))
end R5ZStableLineY
