import R5ZFullPairRankDigits
/-! 1-Y 的原字 (1,4) 在弱侧恰为 (1,3,10)，其下整个开段同字。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFullPairRank
open R5ZYLiftPosition (point point_word sourceAt one a one_values)
open OmegaY.Expansion Dynamics OmegaY.Normalization
open OmegaY.PTO (rho child)
open R5ZChain.HZY (Common shared_path)
open Ordinal
noncomputable section

abbrev y (p : Bool) (n : ℕ) := child (point p) n

theorem steps (p : Bool) : StrictMono (fun n => rho (y p n)) ∧
    (⨆ n, rho (y p n)) = rho (point p) :=
  R5PointWeak.children (s:=point p) (u:=[3]) (t:=9+p.toNat) (point_word p) (by omega)

theorem shift (n : ℕ) : (y true n).val.val = a (n+1) := by
  rw [y,Copy.weak,one_values];rfl

theorem one_step : y true 1 = point false := by
  apply Subtype.ext;apply Subtype.ext;rw [shift,R5ZYLiftPosition.second.1,point_word];rfl

theorem low (p : Bool) : KeyDimension (point p).val 1 :=
  (Bridge.small_standard _ (point p).property).mpr (by
    change (point p).val.val < [1,4];rw [point_word];cases p <;> decide)

theorem common {s : GeneratedExpr} (l : rho s < rho (point true)) : Common s := by
  rw [←(steps true).2] at l
  obtain ⟨n,k⟩ := Ordinal.lt_iSup_iff.mp l
  have g : OneY.Numeric.Generated (Bridge.read (y true n).val) := by
    rw [show Bridge.read (y true n).val = (one (n+1)).val from ZeroY.Expr.ext (shift n)]
    exact (one _).property
  have m := (Dynamics.Path.single (point true).val n).key_dimension (low true)
  have h : Dynamics.Path (y true n).val s.val :=
    .of_desc ((OmegaY.PTO.before_iff s _).mp ((R5Global.less _ _).mp k))
  obtain ⟨j,t⟩ := g
  have v : OneY.Numeric.Generated (Bridge.read s.val) :=
    ⟨j,t.trans (shared_path (Low.low_shared _ m) h)⟩
  have q := Low.low_shared _ (h.key_dimension m)
  have r := (Bridge.shared_rank s.val q).trans (generated_rank s)
  refine ⟨v,q,r,(Bridge.y_pos ⟨_,v⟩).trans r,?_⟩
  rw [Bridge.encode_eq,← Bridge.shared_normal _ q];exact (fixed _).mpr s.property

theorem shifted_rank (n : ℕ) : Bridge.ry (one (n+1)).val = rho (y true n) := by
  rw [←show Bridge.read (y true n).val = (one (n+1)).val from ZeroY.Expr.ext (shift n)]
  exact (Bridge.low_rank _ ((Dynamics.Path.single _ n).key_dimension (low true))).trans (generated_rank (y true n))

def sourceOne (p : Bool) : Bridge.Y := if p then ⟨ZeroY.Expr.seed 3,3,.refl _⟩ else one 2

theorem hzy (p : Bool) : Bridge.ry (sourceOne p).val = rho (point p) := by
  cases p
  · exact (shifted_rank 1).trans (congrArg rho one_step)
  apply le_antisymm
  · apply OneY.Normalization.rank_le_of_children
    intro t d
    obtain ⟨_,n,rfl⟩ := OneY.Numeric.step_iff_nonempty.mp d
    have a : Bridge.ry (one n).val < Bridge.ry (one (n+1)).val := by
      rw [← Bridge.y_pos,← Bridge.y_pos]
      exact (Ordinal.typein_lt_typein _).mpr (R5ZYLiftPosition.one_strict (Nat.lt_succ_self n))
    rw [shifted_rank] at a
    exact a.trans_le ((Ordinal.le_iSup (fun i => rho (y true i)) n).trans (steps true).2.le)
  rw [← (steps true).2]
  apply Ordinal.iSup_le
  intro n
  rw [← shifted_rank]
  exact (OneY.Normalization.step_lt (OneY.Numeric.step_iff_nonempty.mpr
    ⟨show (ZeroY.Expr.seed 3).values ≠ [] by decide,n+1,rfl⟩)).le

theorem index (p : Bool) : Ordinal.typein Bridge.ltY (sourceOne p) = rho (point p) :=
  (Bridge.y_pos _).trans (hzy p)

theorem encode (p : Bool) : (Bridge.encode (sourceOne p).val).val = (point p).val := by
  let u : Bridge.Initial := ⟨(point p).val,(Bridge.in_interval _).mpr
    ⟨(point p).property,(Bridge.small_standard _ (point p).property).mp (low p)⟩⟩
  rw [Bridge.encode_eq,show Bridge.toOmega (sourceOne p).val = u from
    (Bridge.toOmega_iff _ u).mpr ((generated_rank (point p)).trans (hzy p).symm)]

theorem domain (v : ZeroY.Expr) (h : v.values < [1,3,10]) : OneY.Numeric.Generated v ↔
    ∃ s : GeneratedExpr, s.val.val = v.values := by
  constructor
  · intro g
    let t : Bridge.Y := ⟨v,g⟩
    let x := Bridge.encode v
    let s : GeneratedExpr := ⟨x.val,((Bridge.in_interval _).mp x.property).1⟩
    have b : Bridge.ltY t (sourceOne true) :=
      R5ZYLiftPosition.to_one (h.trans (show [1,3,10] < [1,4] by decide))
    have l : rho s < rho (point true) := by
      rw [← index,← generated_rank s]
      change rank (Bridge.encode t.val).val < _
      rw [Bridge.encode_rank,← Bridge.y_pos]
      exact (Ordinal.typein_lt_typein _).mpr b
    have a := (common l).generated
    have e : Bridge.ry (Bridge.read s.val) = Bridge.ry v := by
      rw [(common l).rank,← generated_rank s];exact Bridge.encode_rank _
    have q : (⟨Bridge.read s.val,a⟩ : Bridge.Y) = t :=
      (Ordinal.typein_inj Bridge.ltY).mp (by rw [Bridge.y_pos,Bridge.y_pos];exact e)
    exact ⟨s,congrArg (fun z : Bridge.Y => z.val.values) q⟩
  rintro ⟨s,e⟩
  have l : rho s < rho (point true) := by rw [R5Global.less,e,point_word];exact h
  rw [←show Bridge.read s.val = v from ZeroY.Expr.ext e]
  exact (common l).generated
end
end R5ZFullPairRank
