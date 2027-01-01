import R5ZSupportYMember
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}

/-! 不设步数上限的两个循环图。扫描遇到无较小前驱时无步可走。 -/
inductive Sweep : Word → Word → List (ℕ × Word) → Prop where
  | done (p : Word) : Sweep p [] []
  | skip {p t : Word} {x m : ℕ} {z : List (ℕ × Word)} (o : owner p x = some m) (y : x ≠ m+1) (g : Sweep (p ++ [x]) t z) :
      Sweep p (x :: t) z
  | weak {p t : Word} {x m : ℕ} {z : List (ℕ × Word)} (o : owner p x = some m) (y : x = m+1)
      (g : Sweep (p ++ x :: t.takeWhile (· > m)) (t.dropWhile (· > m)) z) :
      Sweep p (x :: t) ((m,t.takeWhile (· > m)) :: z)

inductive Trimming (d : Word) : Word → Word → Prop where
  | done : Trimming d [] []
  | stop {x : ℕ} {t : Word} (e : x :: t.takeWhile (· > x) < d) : Trimming d (x :: t) []
  | keep {x : ℕ} {t z : Word} (e : ¬x :: t.takeWhile (· > x) < d) (g : Trimming d (t.dropWhile (· > x)) z) :
      Trimming d (x :: t) ((x :: t.takeWhile (· > x)) ++ z)

theorem remaining (m : ℕ) (t : Word) : (t.dropWhile (· > m)).length ≤ t.length := by
  have e := congrArg List.length (List.takeWhile_append_dropWhile (l:=t) (p:=(· > m)))
  rw [List.length_append] at e;omega

theorem sweep_total {pre : Word} (z : 4 ∈ pre) (h : OverFour w) (b : w.length ≤ n) :
    Sweep pre w (zones n pre w) := by
  induction n generalizing w pre with
  | zero => obtain rfl := List.eq_nil_of_length_eq_zero (by omega : w.length = 0);exact .done _
  | succ n ih =>
    rw [zones_succ];cases w with
    | nil => exact .done _
    | cons x t =>
      have g : OverFour t := fun _ y => h _ (List.mem_cons_of_mem _ y)
      have u := Nat.le_of_succ_le_succ b
      rw [zoneStep]
      cases o : owner pre x with
      | none => exact (List.find?_eq_none.mp o 4 (List.mem_reverse.mpr z) (decide_eq_true (h _ List.mem_cons_self))).elim
      | some m =>
        by_cases y : x = m+1
        · simp only [if_pos y]
          exact .weak o y (ih (List.mem_append_left _ z) (fun _ a => g _ (List.dropWhile_subset _ a)) ((remaining m t).trans u))
        simp only [if_neg y];exact .skip o y (ih (List.mem_append_left _ z) g u)

theorem sweep_eq {pre : Word} {z} (h : Sweep pre w z) (b : w.length ≤ n) : z = zones n pre w := by
  induction h generalizing n with
  | done => cases n with | zero => rfl | succ => rw [zones_succ];rfl
  | skip o y _ ih =>
    cases n with
    | zero => contradiction
    | succ n => rw [zones_succ,zoneStep,o];simp only [if_neg y];exact ih (Nat.le_of_succ_le_succ b)
  | weak o y _ ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [zones_succ,zoneStep,o];simp only [if_pos y]
      exact congrArg (List.cons _) (ih ((remaining _ _).trans (Nat.le_of_succ_le_succ b)))

theorem scan_iff (h : Double d) {z} : Sweep (d.take 1) d.tail z ↔ z = scan d := by
  refine ⟨fun g => sweep_eq g (by rw [List.length_tail];omega),?_⟩
  rintro rfl;obtain ⟨_,rfl,a⟩ := h
  exact sweep_total List.mem_cons_self a (Nat.le_succ _)

theorem trim_iff (b : w.length ≤ n) : Trimming d w v ↔ v = clip d n w := by
  constructor
  · intro h
    induction h generalizing n with
    | done => cases n with | zero => rfl | succ => rw [clip_succ];rfl
    | stop e =>
      cases n with
      | zero => contradiction
      | succ => rw [clip_succ,clipStep];simp only [if_pos e]
    | keep e _ ih =>
      cases n with
      | zero => contradiction
      | succ =>
        rw [clip_succ,clipStep];simp only [if_neg e]
        exact congrArg (_ ++ ·) (ih ((remaining _ _).trans (Nat.le_of_succ_le_succ b)))
  rintro rfl
  induction n generalizing w with
  | zero => obtain rfl := List.eq_nil_of_length_eq_zero (by omega : w.length = 0);exact .done
  | succ n ih =>
    rw [clip_succ];cases w with
    | nil => exact .done
    | cons x t =>
      simp only [clipStep];split
      · exact .stop (by assumption)
      exact .keep (by assumption) (ih ((remaining _ _).trans (Nat.le_of_succ_le_succ b)))

def Trace (d : Word) (s : Expr) := ∃ (r : Expr) (z : List (ℕ × Word)) (v : Word), AnchorY d r ∧ Sweep (d.take 1) d.tail z ∧
  Trimming d (((z.map material).foldl max r.val).drop 2) v ∧ s.val = 1 :: 2 :: v

theorem trace_iff (h : Double d) : Trace d s ↔ RunSupport d s := by
  refine ⟨?_,?_⟩
  · rintro ⟨r,z,v,a,b,c,y⟩
    obtain rfl := (scan_iff h).mp b
    have e := (trim_iff (n:=(best d r.val).length) (by rw [List.length_drop];unfold best;omega)).mp c
    exact ⟨_,a,by rw [y,e];rfl⟩
  rintro ⟨r,a,y⟩
  exact ⟨_,_,_,a,(scan_iff h).mpr rfl,(trim_iff (n:=(best d r.val).length)
    (by rw [List.length_drop];unfold best;omega)).mpr rfl,y⟩

theorem trace_level {bs : Blocks} (p : Admissible (d :: bs)) : Trace d s ↔ Level d s :=
  (trace_iff p.1.head).trans (actual_level p)
end R5Z.Letter.SupportY
