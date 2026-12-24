import R5WRebaseFrame

/-! No intermediate physical parent can occur, even in an attached height. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WRebase
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WBodies R5WMixed
noncomputable section
variable {E : Forest} {a t c : ColAddr} {i q : Nat}

theorem early (src : InL E) (step : up E t = some a)
    (m : c ∈ blockCols E t) (par : (parents E c)[i]? = some q) (lt : q < t.num 0) :
    q ≤ a.num 0 := by
  obtain ⟨p,hp,res⟩ := Option.bind_eq_some_iff.mp step
  have path : Path E (actualKeys E) t one p q := by
    by_cases eq : c = t
    · subst c
      exact row_path src one_noninc (Nat.zero_le _) hp par (fun _ => first_cut hp)
    obtain ⟨r,reply,path⟩ := support src m par lt (fun h => (eq h).elim)
    rw [Scan.resp_eq_parents] at reply
    exact (row_path src one_noninc (Nat.zero_le _) hp reply (fun _ => first_cut hp)).trans path
  rw [ColAddr.resolve_num res]
  exact path_le src.1 path

theorem support_slice (src : InL E) (step : up E t = some a)
    (e : EntryAddr) (x : Cell) (h : (slice E t).entryAt e = some x) :
    x.1 < t.num 0 → x.1 ≤ a.num 0 := by
  have bound (c : ColAddr) (n : Nat) (mem : c ∈ blockCols E t)
      (atC : E.entryAt ⟨c,n⟩ = some x) : x.1 < t.num 0 → x.1 ≤ a.num 0 :=
    early src step mem (i := n) (by rw [parents_getElem?,atC];rfl)
  obtain ⟨⟨ρ,j⟩,n⟩ := e
  have eq : slice E t = .node (slice E t).cols := by cases slice E t; rfl
  rw [eq] at h
  cases ρ with
  | nil =>
    rw [entryAt_nil_D3] at h
    obtain ⟨c,ht,slot⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨mem,atC⟩ := (slice_row src _ _).mp ht
    exact bound _ n mem
      (by rw [Tree.entryAt];simp only [atC,Option.bind_some];exact slot)
  | cons z ρ =>
    obtain ⟨r,s⟩ := z
    rw [entryAt_cons_D3] at h
    obtain ⟨_,ht,sub⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,slot⟩ := Option.bind_eq_some_iff.mp ht
    obtain ⟨mem,atC⟩ := (slice_row src _ _).mp hu
    let c : ColAddr := ⟨t.path ++ (t.col+r,s)::ρ,j⟩
    have atX : E.entryAt ⟨c,n⟩ = some x := by
      unfold Tree.colAt at atC
      obtain ⟨⟨cs⟩,w,d⟩ := Option.bind_eq_some_iff.mp atC
      simp only [Tree.entryAt,Tree.colAt,c,Tree.forestAt_append,w,Option.bind_some]
      change (Tree.node cs).entryAt ⟨⟨(t.col+r,s)::ρ,j⟩,n⟩ = some x
      change cs[t.col+r]? = some u at d
      rw [entryAt_cons_D3,d,Option.bind_some,slot,Option.bind_some];exact sub
    obtain ⟨_,hv,_⟩ := Tree.colAt_of_entryAt atX
    have mc := (Tree.mem_colAddrs_iff E c).mpr (by rw [hv];rfl)
    exact bound c n ((inner_iff (a := t) (j := t.col+r) (m := s) (xs := ρ) src rfl mc).mpr
      ((row_iff src).mp mem)) atX

open R5WInternal
open R5WMixedRows (map_twice)

def full (E : Forest) (t : ColAddr) (f b : Nat) :=
  (slice E t).map (freeze (spec f (b+1) (t.num 0)))

theorem reflect {f : Nat → Nat} (mono : StrictMono f) (X Y : Forest) :
    X.map f < Y.map f ↔ X < Y := by
  have cmp (i j : Nat) : compare (f i) (f j) = compare i j := by
    simp only [Nat.compare_eq_ite_lt,mono.lt_iff_lt]
  rw [Forest.lt_iff_cmp,Forest.lt_iff_cmp,Tree.cmp_map cmp]

def liftBy (b d p : Nat) := if p ≤ b then p else p+d

theorem lift_lt (b d : Nat) (X Y : Forest) :
    X.map (liftBy b d) < Y.map (liftBy b d) ↔ X < Y := by
  have mono : StrictMono (liftBy b d) := by
    intro i j h; unfold liftBy; split_ifs <;> omega
  exact reflect mono X Y

theorem align (src : InL E) (step : up E t = some a) (f b : Nat)
    (eq : get StdM f (a.num 0) = b) (low : ∀ p < a.num 0, get StdM f p ≤ b) :
    (full E t f b).map (liftBy b (t.num 0 - (a.num 0+1))) =
      (slice E t).map (freeze (spec f b (a.num 0))) := by
  apply map_twice
  intro e x h
  have s := support_slice src step e x h
  have l := up_lt step
  rw [freeze_spec,freeze_spec]
  rcases lt_trichotomy x.1 (a.num 0) with k|k|k
  · rw [if_pos (k.trans l),if_pos k,liftBy,if_pos (low _ k)]
  · rw [k,if_pos l,eq,liftBy,if_pos le_rfl,if_neg (lt_irrefl _),Nat.sub_self,Nat.add_zero]
  unfold liftBy;split_ifs <;> omega

def convertName (m f b p : Nat) := if p ≤ m then get StdM f p else b+(p-m)

theorem convert_mono {m f b : Nat} (eq : get StdM f m = b)
    (o : ∀ j ≤ m, ∀ i < j, get StdM f i < get StdM f j) : StrictMono (convertName m f b) := by
  intro i j l
  unfold convertName
  split_ifs with a h
  · exact o j h i l
  · rcases a.eq_or_lt with rfl|a
    · omega
    have := o m le_rfl _ a;omega
  · omega
  omega

def basic (E : Forest) (t : ColAddr) (m : Nat) :=
  (slice E t).map (fun p => if p < t.num 0 then p else m+1+(p-t.num 0))

theorem convert_eq (src : InL E) (step : up E t = some a) (f b : Nat) :
    (basic E t (a.num 0)).map (convertName (a.num 0) f b) = full E t f b := by
  apply map_twice
  intro e x h
  have s := support_slice src step e x h
  rw [freeze_spec];unfold convertName;split_ifs <;> omega

theorem basic_eq (src : InL E) (step : up E t = some a) {b : Nat} (l : t.num 0 ≤ b) :
    (basic E t (a.num 0)).map (liftBy (a.num 0) (b-(a.num 0+1))) =
      shift (t.num 0) (b-t.num 0) (slice E t) := by
  apply map_twice
  intro e x h
  have s := support_slice src step e x h
  have := up_lt step
  unfold liftBy shiftVal; split_ifs <;> omega

theorem weak_full (s : IsStd E) (mt : t ∈ E.colAddrs)
    (mc : c ∈ E.colAddrs) (p : up E t = some a) (q : up E c = some a)
    (path : c.path = t.path) (le : t.col ≤ c.col) {f b : Nat} (eq : get StdM f (a.num 0) = b)
    (o : ∀ j ≤ a.num 0, ∀ i < j, get StdM f i < get StdM f j) : ¬ full E t f b < full E c f b := by
  let d := t.num 0 + c.num 0
  have ht : t.num 0 ≤ d := Nat.le_add_right _ _
  have hc : c.num 0 ≤ d := Nat.le_add_left _ _
  rw [← convert_eq (std_inL s) p,← convert_eq (std_inL s) q,reflect (convert_mono eq o),
    ← lift_lt (a.num 0) (d-(a.num 0+1)),basic_eq (std_inL s) p ht,basic_eq (std_inL s) q hc,
    ← relKey_lt_iff d,R5WSiblings.moved ht,R5WSiblings.moved hc]
  exact (sameParent s mt mc p q path le).not_gt
end
end R5WRebase
