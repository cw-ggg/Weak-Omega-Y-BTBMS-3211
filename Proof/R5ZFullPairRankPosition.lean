import R5ZFullPairRankInteger
/-! 1-Y 整数点与无提取弱 ω-Y 的转换程序及严格初段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZFullPairRank.Height
open OmegaY.Normalization OmegaY.Expansion.Dynamics
open OmegaY.PTO (rho)
open R5ZYLiftPosition (weak b)
open OneY.PairPTO (seedWord seedRank)
open R5TriProbe (R)
noncomputable section

def delta (n : ℕ) : Bridge.Initial :=
  ⟨(weak n).val,(Bridge.in_interval _).mpr ⟨(weak n).property,
     next_lex (s:=(OmegaY.PTO.root 2).val) (by decide) _⟩⟩

theorem convert (n : ℕ) :
    Bridge.encode (ZeroY.Expr.seed (n+2)) = delta (n+1) ∧
    Bridge.decode (delta (n+1)) = seedWord (n+2) ∧
    OneY.Normalization.Machine.normalizeLarge (Bridge.read (weak (n+1)).val) = ZeroY.Expr.seed (n+2) ∧
    Bridge.check (ZeroY.Expr.seed (n+2)) (weak (n+1)).val = true := by
  have v := (generated_rank (weak (n+1))).trans (calibration n)
  have t : Bridge.toOmega (ZeroY.Expr.seed (n+2)) = delta (n+1) :=
    (Bridge.toOmega_iff _ _).mpr v
  have j : Bridge.decode (delta (n+1)) = seedWord (n+2) := by
    rw [Bridge.decode_eq];exact (Bridge.toOne_iff _ _).mpr v.symm
  exact ⟨(Bridge.encode_eq _).trans t,j,congrArg Subtype.val j,
    (Bridge.checked _ _).mpr (congrArg Subtype.val t.symm)⟩

theorem position (n : ℕ) : rho (weak (n+1)) = seedRank (n+2) :=
  (calibration n).trans (Bridge.y_pos (seedWord (n+2))).symm

theorem diagonal_iff (k : ℕ) (p : Bool) : R5Translator.EqualRank (b (k+2)) (target k p) ↔
    seedRank (k+3) = R (dst k p) := by
  rw [eq_iff (s:=weak (k+2)) rfl (raw k p),position]

open OmegaY Geometry Geometry.Frame Normalization.Low

theorem physical {x : Expr} (l : KeyDimension x 1) (n : ℕ) :
    rank x < seedRank (n+2) ↔ ∀ u : (Frame.ofMountain (diagram x)).Node,
      Real u → ((Frame.ofMountain (diagram x)).height u).coeff 1 ≤ n := by
  have s : seedRank (n+2) = Bridge.ry (ZeroY.Expr.seed (n+2)) := Bridge.y_pos (seedWord _)
  rw [s,← Bridge.low_rank _ l]
  change OneY.Normalization.rank _ < OneY.Normalization.rank _ ↔ _
  rw [← OneY.Normalization.Table.code_rank,below,← physical_code x l]
  have f := diagram_normal x
  constructor
  · intro g u r
    rcases (one_le_height f.toOrdered r).eq_or_lt with e|t
    · rw [←e,show (1:Row).coeff 1 = 0 by decide];omega
    obtain ⟨_,p⟩ := father f (show PTO.Occurs _ u.1 _ from ⟨u,rfl,r,rfl⟩) t
    obtain ⟨_,v⟩ := trace_of_path f (.one p)
    exact Nat.le_of_lt_succ (g (v.bit (l u)))
  rintro h k q i j ⟨_,_,_,_,_,_,_,_,rfl,t⟩
  obtain ⟨u,_,r,rfl⟩ := t.right.occurs f
  exact Nat.lt_succ_of_le (h u r)

theorem test {x : GeneratedExpr} (l : x.val.val < [1,4]) (n : ℕ) :
    x.val.val < b (n+1) ↔ ∀ u : (Frame.ofMountain (diagram x.val)).Node,
      Real u → ((Frame.ofMountain (diagram x.val)).height u).coeff 1 ≤ n := by
  rw [←physical ((Bridge.small_standard _ x.property).mpr l),generated_rank,←position,R5Global.less]
end
end R5ZFullPairRank.Height
