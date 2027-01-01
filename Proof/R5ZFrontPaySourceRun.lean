import R5ZFrontPaySourceRoute
import R5ZFullRealY
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontPaySource
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Positive
open R5ZFrontYReturn (Live Written)
open R5ZFrontRetreat
open OneY.Normalization (push)
variable {A : Table} {x q d m i j n : ℕ} {g h H : Addr} {σ : Atlas}

/-- Direct payment to the preceding column, or a public grant followed by a
    residual degree at the anchor. Zero residual means that the grant ends. -/
inductive Grant where
  | own (k : ℕ)
  | back (k : ℕ)
  deriving DecidableEq

namespace Grant

def emit (i : ℕ) : Grant → Symbol
  | .own n => [entry i (Table.bare i n)]
  | .back 0 => [entry i publicRow]
  | .back (n+1) => [entry i publicRow,entry 2 (Table.bare 2 (n+1))]

def Falls : Grant → Grant → Prop
  | .own n, .own k | .back n, .back k => k ≤ n
  | .own _, .back _ => True
  | .back _, .own _ => False

theorem trans {a b c : Grant} (l : Falls a b) (r : Falls b c) : Falls a c := by
  cases a <;> cases b <;> cases c <;> simp only [Falls] at * <;> first | trivial | omega

variable {b : Grant} (e : records A (i+1) = b.emit i)
include e

theorem slot (l : 2 ≤ i) : ∃ h, SlotMax A (i+1) i h ∧ publicRow ≤ h := by
  have start {h : Addr} (w : entry i h ∈ records A (i+1)) : SlotMax A (i+1) i h :=
    ⟨((has _).mp w).bit,fun ⦃_⦄ y => ((has _).mp w).top y⟩
  cases b with
  | own n =>
    refine ⟨Table.bare i n,start (by rw [e];exact .head _),?_⟩
    rcases l.eq_or_lt with rfl|t
    · exact (bare_mono 2).monotone (Nat.zero_le _)
    exact (Addr.tip_left .sky t _ _).le
  | back n => exact ⟨publicRow,start (by rw [e];cases n <;> exact .head _),le_rfl⟩

theorem end_at : ∃ j r k, LastPaid A (i+1) j (Table.bare r k) := by
  cases b with
  | own n =>
    have w := (has (entry i (Table.bare i n))).mp (by rw [e];exact .head _)
    exact ⟨i,i,n,one_end ⟨w.bit,fun ⦃_⦄ y => w.top y⟩ e⟩
  | back n =>
    cases n with
    | zero =>
      have w := (has (entry i publicRow)).mp (by rw [e];exact .head _)
      exact ⟨i,2,0,one_end ⟨w.bit,fun ⦃_⦄ y => w.top y⟩ e⟩
    | succ n =>
      have w := (has (entry 2 (Table.bare 2 (n+1)))).mp (by rw [e];exact .tail _ (.head _))
      refine ⟨2,2,n+1,(pays_iff (A.fits _)).mpr ⟨w.bit,w.later⟩,?_⟩
      intro j h y
      obtain ⟨t,k,_,u⟩ := cell_above y
      rw [e,emit] at k
      simp only [List.mem_cons,List.not_mem_nil,or_false] at k
      rcases k with rfl|rfl
      · exact u.trans ((bare_mono 2).monotone (Nat.zero_le _))
      exact u

theorem across (p : LastPaid A i m H) (v : 0 < H.deg) (y : 2 < i) (l : A publicRow 2 i) :
    (∃ g, H < g ∧ A g i (i+1)) ∨ Miss A i H := by
  cases b with
  | own k =>
    have a := (has (entry i (Table.bare i k))).mp (by rw [e];exact .head _)
    exact .inl ⟨_,Addr.lt_tip (Table.valid p.paid.1) ((Table.size p.paid.1).trans (Table.lt p.paid.1)) (Addr.lt_sky (Table.pos p.paid.1)) _,a.bit⟩
  | back k =>
    have a := (has (entry i publicRow)).mp (by rw [e];cases k <;> exact .head _)
    have t := (p.high l).lt_of_ne (fun eq => by rw [←eq] at v;exact (Nat.lt_irrefl _ v))
    exact .inr (fun ⦃_⦄ w => (a.top w).trans_lt (Addr.lt_tip (Table.valid l)
      ((Table.size l).trans y) t _))

end Grant

/-- No ordering of grants is needed for retention or for access to issuers. -/
structure Run (A : Table) (f : ℕ → Grant) : Prop where
  rows : ∀ ⦃i⦄, 2 ≤ i → i+1 < A.n → records A (i+1) = (f i).emit i

def Step (A : Table) (f : ℕ → Grant) := ∀ ⦃i⦄, 2 ≤ i → i+2 < A.n → Grant.Falls (f i) (f (i+1))

namespace Run
variable {f : ℕ → Grant} (r : Run A f) (s : Anchors A) (o : A.Ordered)
include r

theorem next (k : 2 ≤ i) (l : i+1 < A.n) : ∃ h, SlotMax A (i+1) i h ∧ publicRow ≤ h :=
  Grant.slot (r.rows k l) k

theorem unequal (k : 2 ≤ i) (l : i < j) (u : j < A.n) : col A i ≠ col A j := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨h,p,_⟩ := r.next (by omega) u
  intro e
  have h : col A i h j := by rw [e];exact p.bit
  have := Table.lt h;omega

include o in
theorem siblings : Neighbours A ∧ EqualSorted A := by
  refine ⟨fun ⦃_ _⦄ l t u _ e => (r.unequal l (by omega) u e).elim,?_⟩
  intro x y m k a b h e
  have v := (block o (Table.bound a.1.choose_spec)).nonempty
  exact (r.unequal (k.trans a.1.left.le) (v.trans_eq h) (Table.bound b.1.choose_spec) e).elim

include s o

theorem pub (l : 2 < x) (v : x < A.n) : A publicRow 2 x := by
  induction x with
  | zero => omega
  | succ x ih =>
    obtain ⟨h,p,u⟩ := r.next (by omega) v
    rcases (show 2 ≤ x by omega).eq_or_lt with rfl|y
    · exact Table.lower p.bit (Loc.head _ _ _) u
    exact s.enter o (ih y (by omega)) p.bit (public_lt.trans_le u)

theorem access (v : n+1 < A.n) : OpenAt A q n := by
  intro j m h _ k a
  have l := (s.positive o a.last.paid.1 a.positive).2.trans_lt (Table.lt a.last.paid.1)
  obtain ⟨_,b,u⟩ := r.next l.le (by omega)
  exact (s.supplied o (r.pub s o (by omega) (by omega)) b.bit (public_lt.trans_le u)).1

theorem no_turn (p : LastPaid A x m H) (v : 0 < H.deg) : NoTurn A x H := by
  intro g b
  have y := (s.positive o p.paid.1 v).2.trans_lt (Table.lt p.paid.1)
  have l := Table.bound b.max.bit
  exfalso
  rcases Grant.across (r.rows y.le l) p v y (r.pub s o y (by omega)) with ⟨_,h,c⟩|h
  · apply h.not_ge
    exact (b.max.high c).trans (by cases b with | top _ => exact le_rfl | mid _ _ w => exact w.le)
  exact (h b.max.bit).not_ge b.reach

theorem ord : TreeOrder A := ordered s o (r.siblings o).1 (r.siblings o).2

theorem kept (σ : Atlas) : Fee.Retained (priceBook A (Relative.cost σ A)) A := by
  have ec := (closed_iff o).mpr (r.ord s o)
  have rt := regular s o ec
  exact retained (twin_siblings o (quote_at_source s o rt σ).accepted (Boundary.twins s o rt ec σ))
    (fun ⦃_ _ _⦄ p v => r.no_turn s o p v)

theorem paid (v : A.Slide A q d x) (t : Trim A q d x) (l : 2 < x+d) (b : x+d < A.n)
    (σ : Atlas) : Supply σ A q d x := by
  have z := r.pub s o l b
  obtain ⟨_,_,p,_⟩ := lastPaid z
  exact supply s o (r.ord s o) v t z p (r.no_turn s o p) σ

end Run
end R5ZFrontPaySource
