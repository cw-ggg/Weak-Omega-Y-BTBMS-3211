import R5ZEvenLowBT
import R5ZEvenLowScan
import R5LowRun

/-! 从普通 311 闭段的父号表和 1-Y 扫描表分别计算严格前驱秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5ZEvenLow
open TBMSY
open OmegaY.Expansion.Dynamics
open OmegaY.Normalization.Bridge
open OmegaY.PTO (rho root before_iff)
open R5ZEvenBT (table)
open R5ZEvenFamily (original)

theorem transfer {s t : Expr} (a : Shared s) (d : Path s t) :
    OneY.Numeric.ExpansionPath (read s) (read t) := by
  induction d with
  | refl => exact .refl _
  | tail p n _ ih =>
    rw [show read (next _ n) = OneY.Numeric.expand _ n from ZeroY.Expr.ext (a _ p n)]
    exact ih.tail n

theorem covered (n : ℕ) {x : GeneratedExpr} (e : x.val.val = original n) :
    Reader.Covered (word n) := by
  have b : Desc x.val (seed 1) := (before_iff x (root 1)).mp (by
    change List.Lex (· < ·) x.val.val [1,3]
    rw [e];exact .cons (.rel (by decide : 2 < 3)))
  have d : Desc (seed 1) (seed 2) := (in_interval _).mpr
    ⟨(root 1).property,.cons (.rel (by decide : 3 < 4))⟩
  have p : OneY.Numeric.ExpansionPath (TowerPlacement.root false) (read (seed 1)) :=
    OneY.Numeric.path_take (TowerPlacement.root false) 2
  have t := p.trans (transfer (common ⟨_,d⟩) (Path.of_desc b))
  rw [show read x.val = word n from ZeroY.Expr.ext e] at t
  apply Reader.geometry.proper (p:=false)
  apply t.eq_or_strictDescent.resolve_left
  intro eq
  have g := congrArg (fun y : ZeroY.Expr => y.values[1]?) eq
  exact (by decide : (some 2 : Option ℕ) ≠ some 3) g

theorem height_eq (n : ℕ) (c : Reader.Covered (word n)) :
    Band.mass axis (grid H 4 n) = Coordinate.height (word n) := by
  have q := Reader.geometry.valid _ c
  have p : Band.Presents axis (grid H 4 n) (Reader.raw (word n)) := by
    rw [raw_word];exact presented_digits n
  have l := (Carrier.smaller q).choose
  exact (Band.faithful q p l).trans (Reader.geometry.equal c l)

theorem forward (n : ℕ) : Reader.forward Machine.normalize (word n) = parents n := by
  obtain ⟨x,e⟩ := (R5Z.Cantor.Weak.valid_iff _).mp (R5ZEvenFamily.external n).2.1
  have c := covered n (x:=x) e
  obtain ⟨s,h⟩ := Machine.verified.correct Reader.geometry c
  obtain ⟨m,_,p⟩ := ordinary_matrix n
  exact Principal.unique s m (h.trans ((height_eq n c).symm.trans
    ((mass_eq axis enough atom n).symm.trans (Band.genuine p m))))

theorem weak_rank (n : ℕ) {x : GeneratedExpr} (e : x.val.val = original n) :
    rho x = Band.mass axis (grid H 4 n) := by
  have d : Desc x.val (seed 2) := (in_interval _).mpr ⟨x.property,by
    change List.Lex (· < ·) x.val.val [1,4]
    rw [e];exact .cons (.rel (by decide : 2 < 4))⟩
  rw [← OmegaY.Normalization.generated_rank,← low_rank x.val (small ⟨_,d⟩),
    show read x.val = word n from ZeroY.Expr.ext e,height_eq n (covered n e)]
  rfl

theorem ordinary_rank (n : ℕ) {b : R5WReselectReview.Cut} (e : b.val.val = table n) :
    R5TriProbe.R b = Band.mass axis (grid H 2 n) := by
  obtain ⟨s,g,p⟩ := ordinary_matrix n
  let m : TBMS.Native.StandardExpr := ⟨parents n,s⟩
  rw [←e] at g
  exact (R5Low.matrix (m:=m) g).trans ((OrderTypes.source m).symm.trans (Band.genuine p m.property).symm)

theorem equalRank (n : ℕ) : R5Translator.EqualRank (original n) (table n) := by
  obtain ⟨x,e⟩ := (R5Z.Cantor.Weak.valid_iff _).mp (R5ZEvenFamily.external n).2.1
  obtain ⟨b,f⟩ := R5ZEvenBT.native n
  exact ⟨x,b,e,f.symm,(weak_rank n (x:=x) e).trans ((mass_eq axis enough atom n).symm.trans
    (ordinary_rank n (b:=b) f.symm).symm)⟩

theorem all (n : ℕ) : R5Translator.EqualRank ([1,2,4,8] ++ List.replicate n 13) (table n) :=
  equalRank n

theorem both (n : ℕ) : R5Low.toWeak (table n) = some (original n) ∧
    R5Low.toOrdinary (original n) = some (table n) := by
  have d : R5Low.Domain (original n) (table n) := ⟨equalRank n,(below n).le⟩
  exact ⟨R5Low.graph_back.mpr d,R5Low.graph.mpr d⟩
end R5ZEvenLow
