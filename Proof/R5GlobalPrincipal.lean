import R5GlobalOrdinary

/-! 加法主项在两侧分别由内 1 与内空列刻画。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Global.Ordinary
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code bare child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open Ordinal
open scoped Ordinal
variable {x y z : Cut} {s : GeneratedExpr}

theorem front (l : 0 < R x) : ∃ cs, (code x).columns = .nil :: cs := by
  cases h : (code x).columns with
  | nil => exact (l.ne (R5PointAnchor.rank_nil (Scope.cols_inj h)).symm).elim
  | cons c cs =>
    have e : (Expr.nil.snoc c).columns <+: (code x).columns := ⟨cs,h.symm⟩
    have g := R5PointAnchor.gen x
    have u := Scope.generated_ok (R4Prefix.generated g (R4Prefix.columns g e))
    cases c with
    | nil => exact ⟨_,rfl⟩
    | snoc c p a =>
      have w := Scope.last_fits (Scope.ok_snoc.mp u).2
      have i : 0 < p := w.1
      have j : p < 1 := w.2.1
      omega

theorem boundary (h : RoomB y z) {t : List Column} (e : (code x).columns = (code y).columns ++ .nil :: t) :
    R y < R x ∧ R x < R z := by
  rw [R5PointAnchor.code_lt,R5PointAnchor.code_lt,h.extra,ExprLt,ExprLt,TBMS.Native.cmp,
    TBMS.Native.cmp,expr_comparators,expr_comparators,e,Expr.columns]
  generalize (code y).columns = cs
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    simp only [List.cons_append,List.map_cons,lexRun,(columnCmp_eq_iff _ _).mpr rfl];exact ih

theorem principal_le {a b : Ordinal.{0}} (l : a < b) (h : IsPrincipal (· + ·) b) : a * ω ≤ b := by
  rcases (show 0 ≤ a from bot_le).eq_or_lt with e|pos
  · rw [← e,zero_mul];exact bot_le
  rw [← Ordinal.iSup_natCast,(isNormal_mul_right pos).map_iSup bddAbove_of_small]
  apply Ordinal.iSup_le
  intro n
  apply le_of_lt
  induction n with
  | zero => rw [Nat.cast_zero,mul_zero];exact pos.trans l
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one];exact h ih l

theorem first_blank {cs : List Column} (g : .nil ∈ cs) :
    ∃ a b, cs = a ++ .nil :: b ∧ Solid a := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    by_cases v : c = .nil
    · exact ⟨[],cs,by rw [v];rfl,by simp [Solid]⟩
    obtain ⟨a,b,f,s⟩ := ih ((List.mem_cons.mp g).resolve_left (Ne.symm v))
    exact ⟨c::a,b,by rw [f];rfl,fun h => (List.mem_cons.mp h).elim (Ne.symm v) s⟩

theorem clean (l : 0 < R x) (h : IsPrincipal (· + ·) (R x)) : Clean x := by
  obtain ⟨cs,u⟩ := front l
  refine ⟨⟨cs,u⟩,?_⟩
  rw [u,List.tail_cons]
  intro g
  obtain ⟨a,b,e,w⟩ := first_blank g
  let d := Expr.ofColumns (.nil :: a)
  have eq : d.columns = .nil :: a := TBMSY.Band.list_columns _
  have k : (code x).columns = d.columns ++ .nil :: b := by rw [eq,u,e];rfl
  obtain ⟨y,v,_⟩ := R5PointAnchor.of_path (x:=x) (b:=d)
    (R4Prefix.columns (R5PointAnchor.gen x) ⟨_,k.symm⟩)
  rw [← v] at eq k
  obtain ⟨z,r⟩ := clean_room (x:=y) ⟨⟨a,eq⟩,by rw [eq];exact w⟩
  obtain ⟨lt,up⟩ := boundary r k
  exact up.not_ge (r.rank.trans_le (principal_le lt h))

theorem matched (e : rho s = R x) (a : Atom s.val.val) : Room s x := by
  have k := (atom_iff _).mp a
  rw [e] at k
  exact ⟨e,atom_room a,clean_room (clean k.1 k.2)⟩

theorem positive (a : Clean x) : 0 < R x := by
  obtain ⟨cs,h⟩ := a.1
  exact (show 0 ≤ R (child x 0) from bot_le).trans_lt
    (R5PointAnchor.smaller (fun e => by rw [e,Expr.columns] at h;contradiction) _)

theorem atom (e : rho s = R x) (a : Clean x) : Atom s.val.val := by
  have pos := (positive a).trans_eq e.symm
  obtain ⟨u,t,f⟩ := factor (y:=s) (fun g => pos.ne (OmegaY.PTO.rho_empty g).symm)
  by_cases v : t.val.val = []
  · rw [f.raw,v,List.append_nil];exact f.atom
  let z := R5WEquality.iso t
  let y := R5WEquality.iso u
  have m : rho u = R y := (R5HighIntegrate.rank R5WEquality.iso u).symm
  have q : rho t = R z := (R5HighIntegrate.rank R5WEquality.iso t).symm
  have k := (matched m f.atom).add q f.small
  have r : x.val.val = plus y.val.val z.val.val :=
    ((show R5Translator.EqualRank s.val.val x.val.val from ⟨s,x,rfl,rfl,e⟩).identify k).mp f.raw
  obtain ⟨c,h⟩ := front ((R5Global.positive f.atom.1).trans_eq m)
  obtain ⟨d,g⟩ := front ((R5Global.positive v).trans_eq q)
  have l : code x = R5PointAnchor.plus (code y) (code z) := by
    unfold code;rw [r,enc_plus]
  apply False.elim
  apply a.2
  rw [l,R5PointAnchor.plus,R5PointAnchor.join,Expr.columns_append,R5PointAnchor.Move.cols,h,g,
    List.map_cons,List.cons_append,List.tail_cons]
  exact List.mem_append_right _ (.head _)

theorem clean_iff (x : Cut) : Clean x ↔ 0 < R x ∧ IsPrincipal (· + ·) (R x) := by
  refine ⟨fun a => ?_,fun q => clean q.1 q.2⟩
  obtain ⟨y,rfl⟩ := R5WEquality.iso.surjective x
  have e := R5HighIntegrate.rank R5WEquality.iso y
  rw [e];exact (atom_iff _).mp (atom e.symm a)

end R5Global.Ordinary
