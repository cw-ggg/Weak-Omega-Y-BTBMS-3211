import R5ZLetterPrimitiveRun

/-! 直接像读尽时，末列的最大标严格超过 B 才能省去回接。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
variable {s t r v : Expr} {x i : ℕ} {h : Addr}

structure ExactCopy (s t : Expr) (x : ℕ) : Prop where
  source : NoTwo s
  target : Strong t
  left : len s = x+1
  right : len t = x+1+1
  slide : (code s).Slide (code t) 0 1 (x+1)

def AboveB (t : Expr) (j : ℕ) := ∃ h i, (code t) h i j ∧ second < h

theorem ExactCopy.peak (u : ExactCopy s t x) (p : (code s).Peak x h i) :
    (code t).Peak (x+1) (h.map (push 0 1)) (i+1) :=
  u.slide.peak (Single.push (Nat.zero_le i |>.trans_lt p.left) 1) p

theorem ExactCopy.above (u : ExactCopy s t x) (p : (code s).Peak x h i) :
    AboveB t (x+1) ↔ G < h := by
  have y := u.peak p
  constructor
  · rintro ⟨_,_,v,l⟩
    exact (Addr.strict u.slide.strict).lt_iff_lt.mp (l.trans_le (y.high v).1)
  exact fun l => ⟨_,_,y.bit,Addr.strict u.slide.strict l⟩

theorem ExactCopy.large (u : ExactCopy s t x) (p : (code s).Peak x h i) (b : G < h) :
    OpenRoot s t := by
  have l : 0 < x := by have := p.left;omega
  have e := u.target.pre
  have c := (base_peak 0)
  have z : StopBelow (code s) (code t) (push 0 1) i h := by
    rcases Nat.eq_zero_or_pos i with rfl|y
    · apply u.slide.below_of_early (Nat.zero_lt_succ _)
      intro g i _ v
      obtain rfl : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (lt v))
      exact ((c.high ((e (by decide : 1 < 2)).mp v)).1).trans_lt b
    exact Slide.stop_of_ne _ _ y.ne'
  have k : OpenBelow (code s) (code t) (push 0 1) i h := by
    intro g v w
    obtain ⟨a,y,f,m⟩ := (u.slide.round (Nat.lt_succ_of_lt p.left)).iff_le u.slide.strict v (valid p.bit) w.le
    refine ⟨_,y,m.lt_of_ne ?_,f.cap⟩
    rintro rfl
    have q := (f.at_cut v.valid w.ne).1
    have d := (f.new w.ne).2
    have r := root p.bit
    rw [q] at r
    rcases low_or_own (cross_zero _ _) r with ⟨n,rfl⟩|rfl
    · change n = 0 at d;subst n;exact lt_irrefl _ b
    exact lt_irrefl _ b
  refine ⟨x,l,(code_n _).trans u.left,(code_n _).trans u.right,code_order _,roof_pre _ _,
    (e (by decide : 1 < 2)).mpr c.bit,fun y => (c.high ((e (by decide : 1 < 2)).mp y)).1,
    fun l => (Nat.not_lt_zero _ l).elim,_,_,_,_,p,u.peak p,?_⟩
  exact u.slide.down (Single.push l 1) p (u.peak p) z k

theorem ExactCopy.small (u : ExactCopy s t x) (p : (code s).Peak x G i) : ¬OpenRoot s t := by
  rintro ⟨n,d⟩
  obtain rfl := Nat.succ.inj (d.left.symm.trans ((code_n _).trans u.left))
  obtain ⟨_,_,_,_,r,q,m⟩ := d.lower
  obtain ⟨rfl,rfl⟩ := p.unique r
  obtain ⟨rfl,rfl⟩ := (u.peak p).unique q
  have f : (code t) G 0 (i+1) := u.target.link (by omega) (q.left.trans q.bound)
  have g : q.down G (i+1) (n+1) := q.edge_iff.mpr ⟨Loc.of_bit f,gap⟩
  obtain ⟨h,b,_⟩ := (m.back (Nat.lt_succ_self n) p.left (Scale.Group.last m.strict i) g).2
  exact ((p.edge_iff.mp b).2.not_ge (minG b))

theorem ExactCopy.terminal (u : ExactCopy s t x) : OpenRoot s t ↔ AboveB t (x+1) := by
  have v := u.source.tall (i:=x) (by have := u.left;have := u.source.wide;omega) (by rw [u.left];omega)
  obtain ⟨_,y⟩ := v.path
  obtain ⟨_,_,p⟩ := (split_last (code s) x).resolve_left (fun b => b y)
  rw [u.above p]
  refine ⟨fun f => (minG p.bit).lt_of_ne ?_,u.large p⟩
  rintro rfl
  exact u.small p f
end R5Z.Letter
