import R5BeyondRun
/-! 非空局部首项的尾部判据。两侧都以本层符号读取。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Layers.Beyond
open R5Series
open R5Series.Figure (Data raw tierB width)
open R5Series.Figure.Gate (Short Index Roof pack Occupied)
open R5Global.Level (J place unplace)
open R5Global.Power (tag Window low Can)
open R5Global.Exponents (index)
open R5Global.Exponents.Tier (changeY massY massB)
open R5Series.Figure.Gate.Zero (Clean Fits add)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Translator (Translation EqualRank chambers)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {K j r n : ℕ} {s t : GeneratedExpr} {x y : Cut} {p q : Data} {w : List ℕ} {f : Forest}

def CoreY (w : List ℕ) := Clean w ∧ w.getLast? ≠ some 3

def CoreB (f : Forest) := Level.RawClean f ∧ (R4Validity.enc f).columns.getLast? ≠ some (.snoc .nil 1 .nil)

instance (w : List ℕ) : Decidable (CoreY w) := by unfold CoreY;infer_instance
instance (f : Forest) : Decidable (CoreB f) := by unfold CoreB;infer_instance

theorem last_three (a : Inner K (raw s x)) (c : Clean s.val.val) (h : s.val.val.getLast? = some 3) :
    ∃ p, Inner K p ∧ Clean p.1 ∧ raw s x = times p := by
  obtain ⟨w,e⟩ := List.getLast?_eq_some_iff.mp h
  have l : 2 < w.length := by
    have l : 2 < s.val.val.length := (Figure.Gate.Zero.lower a.1).1
    rw [e,List.length_append,List.length_singleton] at l
    have m : Figure.Affine.num s.val.val 2 = 2 := (Figure.Gate.Zero.lower a.1).2.1
    by_contra! v
    rw [e,Figure.Affine.num,show (2:ℕ) = w.length by omega,List.getElem?_concat_length] at m
    change 3 = w.length at m;omega
  obtain ⟨t,y,b,f,d⟩ := Figure.Gate.Zero.prefix_short a.1 l (by rw [e,List.length_append];omega)
  rw [e,List.take_left] at f
  have u : Inner K (raw t y) := (inner b).mpr (d.trans_lt ((inner a.1).mp a))
  have v : Clean t.val.val := by
    rw [Clean,f];rw [Clean,e,List.drop_append_of_le_length l] at c
    exact fun i => c (List.mem_append_left _ i)
  have m : s.val.val = (times (raw t y)).1 := by rw [e,← f];rfl
  exact ⟨_,u,v,Prod.ext m ((a.1.1.equal (times_inner u v).1.1).mp m)⟩

theorem core_y (a : Inner K (raw s x)) : CoreY s.val.val ↔
    IsPrincipal (· + ·) (R x) ∧ ∀ b, R x ≠ b * ω := by
  rw [CoreY,← Figure.Gate.Zero.principal_iff a.1]
  apply and_congr_right;intro c
  constructor
  · intro h o e
    obtain ⟨p,_,_,t⟩ := peel a e
    have l : s.val.val = p.1 ++ [3] := congrArg Prod.fst t
    exact h (by simp [l])
  intro h d
  obtain ⟨p,b,v,t⟩ := last_three a c d
  obtain ⟨u,z,rfl,_⟩ := Figure.Gate.Zero.real b.1
  obtain ⟨_,_,e,_,m⟩ := times_rank b v
  obtain ⟨rfl,rfl⟩ := Figure.Nest.raw_inj (t.trans e)
  exact h _ m

theorem core_b (a : Inner K (raw s x)) : CoreB x.val.val ↔ CoreY s.val.val := by
  rw [CoreB,Level.clean,← Figure.Gate.Zero.ordinary_iff a.1,CoreY]
  apply and_congr_right;intro c
  constructor
  · intro h e
    obtain ⟨p,b,v,t⟩ := last_three a c e
    have y : x.val.val = .node (p.2.cols ++ [[(0,.empty)]]) := congrArg Prod.snd t
    apply h;rw [y,R4Validity.enc_snoc,TBMS.Native.Expr.columns];simp [R4Validity.col,R4Validity.cell,R4Validity.enc_empty];rfl
  intro h t
  have z : IsPrincipal (· + ·) (R x) ∧ ∀ b, R x ≠ b * ω := (core_y a).mp ⟨c,h⟩
  have v : 1 ≤ R x := by simpa using Order.succ_le_iff.mpr a.1.1.info.1
  rcases v.eq_or_lt with e|e
  · obtain ⟨y,d,u⟩ := Figure.Gate.unit_value K
    obtain rfl := Figure.Gate.Anchor.eq_rank (u.trans e)
    rw [← d] at t;simp [Figure.Gate.unit,R4Validity.columns,BTBMS.Tree.cols,R4Validity.col] at t;contradiction
  exact ((Level.last _).mp ((Closure.coreB_iff.mpr ⟨e,z⟩).2.2)) t

def Rest (w : List ℕ) := Higher.Rest w ∧ (Can w → CoreY w)

def Left (w : List ℕ) := Higher.Left w ∧ (Can w → CoreY w)

def Visible (f : Forest) := Level.RawClean f ∧ (stamp (tierB f)).2 ≤ f ∧ f < Jump.front (tierB f)

def Right (f : Forest) := Higher.Right f ∧ (Visible f → CoreB (unplace f))

instance (w : List ℕ) : Decidable (Left w) := by unfold Left;infer_instance
instance (f : Forest) : Decidable (Right f) := by unfold Right Visible;infer_instance

theorem left (s : GeneratedExpr) : Rest s.val.val ↔ Left s.val.val := by rw [Rest,Left,Higher.left]

theorem visible (e : rho s = R x) : Can s.val.val ↔ Visible x.val.val := by
  unfold Visible;rw [← seed_eq,← Level.testB,← Power.window_iff e]
  constructor
  · intro a;rw [Level.tier ((Power.window_iff e).mp a)];exact a
  intro a;unfold Can tag;rw [Power.tier a];exact a

theorem checked_rest (h : Higher.Rest w) (a : Can w) : Check (tag w) w :=
  ⟨a,a.2.1.lt_of_ne (Ne.symm h.1.1.1.2.2)⟩

theorem right (e : rho s = R x) : Rest s.val.val ↔ Right x.val.val := by
  rw [Rest,Right,← Higher.right e,← visible e]
  apply and_congr_right;intro h
  apply forall_congr';intro a
  have d := (extract (p:=raw s x) ⟨s,x,rfl,rfl,e⟩ (checked_rest h a)).1
  obtain ⟨t,y,z,_⟩ := Figure.Gate.Zero.real d.1
  change CoreY (strip (raw s x)).1 ↔ CoreB (strip (raw s x)).2
  rw [z] at d ⊢;exact (core_b d).symm

end R5Global.Layers.Beyond
