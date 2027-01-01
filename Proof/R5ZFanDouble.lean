import R5ZFanFuel

/-! 双裸后继、ε 极限判别与有限下标。 -/
set_option maxHeartbeats 1300000
namespace R5ZFan
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5PointAnchor (code duo bare)
open R5Global R5Global.Layers
open R5Series.Figure.Gate.Anchor (eq_rank)
open BTBMS (Forest Tree)
open Ordinal
open OneY.PairPTO (epsilonAbove epsilonAbove_lt epsilonAbove_fixed epsilonAbove_le)
open scoped Ordinal
variable {a x v b t : Cut}

def double (f : Forest) : Forest := .node (f.cols ++ [doubleRoot])

theorem col_double : R4Validity.col doubleRoot = duo := by
  rw [doubleRoot,show lowRoot ++ lowRoot = lowRoot ++ [(0,.empty)] from rfl,R4Validity.col_snoc,
    (col_low _).mpr rfl,R4Validity.enc_empty];rfl

theorem enc_double (f : Forest) : R4Validity.enc (double f) = (R4Validity.enc f).snoc duo := by
  cases f;rw [double,R4Validity.enc_snoc,col_double];rfl

theorem successor (h : Strong a.val.val) : ∃ z : Cut,
    double a.val.val = z.val.val ∧ R z = epsilonAbove (R a) ∧ leaf z.val.val := by
  obtain ⟨z,e,r⟩ := jump ((strong_raw _).mp h)
  exact ⟨_,R4Validity.enc_injective ((enc_double _).trans e.symm),r,
    (leaf_iff _).mpr (by rw [r];exact epsilonAbove_fixed _)⟩

theorem prefix_cut {cs ds : List BTBMS.Column} (e : x.val.val.cols = cs ++ ds) :
    ∃ a : Cut, a.val.val = Tree.node cs ∧ R a ≤ R x := by
  have z : (R4Validity.enc (.node cs)).columns <+: (code x).columns := by
    rw [R4Validity.columns,Tree.cols,code,R4Validity.columns,e,List.map_append]
    exact List.prefix_append _ _
  obtain ⟨a,f,l⟩ := R5PointAnchor.of_path (x:=x) (R4Prefix.columns (R5PointAnchor.gen x) z)
  exact ⟨_,R4Validity.enc_injective f,l⟩

theorem strong_prefix {cs ds : List BTBMS.Column} (h : Strong x.val.val)
    (e : x.val.val.cols = cs ++ ds) (n : cs ≠ []) :
    ∃ a : Cut, a.val.val = Tree.node cs ∧ Strong a.val.val ∧ R a ≤ R x := by
  obtain ⟨a,f,l⟩ := prefix_cut e
  obtain ⟨_,k,u⟩ := clean_cols ((strong_raw _).mp h).1
  have d := h.2
  rw [e] at d k
  refine ⟨_,f,⟨Level.clean.mpr ?_,by rw [f,Tree.cols];exact fun m => d (List.mem_append_left _ m)⟩,l⟩
  cases cs with
  | nil => contradiction
  | cons c cs =>
    rw [List.cons_append,List.cons.injEq] at k
    rw [← k.2] at u
    rw [Ordinary.Clean,code,f,R4Validity.columns,Tree.cols,List.map_cons,k.1,List.tail_cons]
    refine ⟨⟨_,rfl⟩,fun m => ?_⟩
    obtain ⟨b,g,t⟩ := List.mem_map.mp m
    exact u (List.mem_append_left _ ((R4Validity.col_nil b).mp t ▸ g))

theorem predecessor (h : leaf x.val.val) (d : x.val.val.cols.getLast? = some doubleRoot) :
    ∃ a : Cut, Strong a.val.val ∧ double a.val.val = x.val.val ∧ R a < R x ∧
      R x = epsilonAbove (R a) := by
  obtain ⟨cs,e⟩ := List.getLast?_eq_some_iff.mp d
  have n : cs ≠ [] := by
    obtain ⟨_,k⟩ := start (Ordinary.positive ((strong_raw _).mp h.1).1)
    intro r; rw [r,List.nil_append,k] at e;cases e
  obtain ⟨a,f,u,_⟩ := strong_prefix h.1 e n
  have z : double a.val.val = x.val.val := by
    rw [double,f,Tree.cols,← e];cases x.val.val;rfl
  obtain ⟨b,j,r,_⟩ := successor u
  obtain rfl : b = x := raw_injective (j.symm.trans z)
  exact ⟨_,u,z,(epsilonAbove_lt _).trans_eq r.symm,r⟩

theorem limit_iff (x : Cut) : leaf x.val.val ∧ x.val.val.cols.getLast? ≠ some doubleRoot ↔
    Eps.Limit (R x) := by
  constructor
  · rintro ⟨h,n⟩
    have k := (leaf_iff x).mp h
    by_contra b
    obtain ⟨u,f,l,r⟩ := Eps.predecessor (fixed_gt k) k b
    obtain ⟨a,rfl⟩ := R5Series.lowerAt l
    obtain ⟨z,e,t,_⟩ := successor ((strong_raw _).mpr ((strong a).mpr f))
    obtain rfl := eq_rank (t.trans r)
    exact n (by simp [← e,double,Tree.cols])
  intro b
  have h := (leaf_iff x).mpr b.2.1
  refine ⟨h,fun d => ?_⟩
  obtain ⟨a,_,_,l,r⟩ := predecessor h d
  exact (b.2.2 _ l).ne r.symm

def nextE (f : Forest) : Forest :=
  match R5ZCheck.Outer.components f with
  | [] => double rootBT
  | b :: _ => double (separate b).1

theorem next_rank (x : Cut) : ∃ y : Cut, nextE x.val.val = y.val.val ∧ R y = epsilonAbove (R x) := by
  obtain ⟨a,h,l,u⟩ : ∃ a : Cut, Strong a.val.val ∧ nextE x.val.val = double a.val.val ∧
      R x < epsilonAbove (R a) ∧ (R a ≤ R x ∨ R a = 1) := by
    rcases (zero_le : 0 ≤ R x).eq_or_lt with r|p
    · obtain ⟨b,_,e,_⟩ := R5Series.Figure.Nest.Floor.one_exists 0
      refine ⟨b,(strong_raw _).mpr ((strong b).mpr (.inl e)),?_,
        r.symm.trans_lt (zero_le.trans_lt (epsilonAbove_lt _)),.inr e⟩
      rw [nextE,(components_empty x).mpr r.symm,unit.mpr e]
    obtain ⟨b,t,f⟩ := first p
    obtain ⟨a,v,j⟩ := split f.clean
    exact ⟨a,(strong_raw _).mpr j.base,by simp only [nextE,f.head,j.scan],f.upper j,.inl (j.left.trans f.left)⟩
  obtain ⟨y,e,k,_⟩ := successor h
  refine ⟨_,l.trans e,k.trans (le_antisymm (epsilonAbove_le ?_ (epsilonAbove_fixed _))
    (epsilonAbove_le u.1 (epsilonAbove_fixed _)))⟩
  exact u.2.elim (fun b => b.trans_lt (epsilonAbove_lt _))
    (fun b => b.trans_lt (fixed_gt (epsilonAbove_fixed _)))

def finite (n : ℕ) : Forest := .node ([] :: List.replicate (n+1) doubleRoot)

theorem finite_rank (n : ℕ) : ∃ x : Cut, finite n = x.val.val ∧ leaf x.val.val ∧
    R x = Eps.stage 1 (n+1) := by
  induction n with
  | zero =>
    obtain ⟨a,_,e,_⟩ := R5Series.Figure.Nest.Floor.one_exists 0
    obtain ⟨x,h,g,k⟩ := successor ((strong_raw _).mpr ((strong a).mpr (.inl e)))
    rw [unit.mpr e] at h
    exact ⟨_,h,k,by rw [g,e];rfl⟩
  | succ n ih =>
    obtain ⟨x,k,h,r⟩ := ih
    obtain ⟨y,f,t,q⟩ := successor h.1
    rw [← k] at f
    refine ⟨_,?_,q,by rw [Eps.stage_succ,t,r]⟩
    rw [← f,double,finite,finite,Tree.cols,List.replicate_succ' (n:=n+1)];rfl
end R5ZFan
