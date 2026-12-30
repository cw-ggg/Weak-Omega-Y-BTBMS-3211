import R5GlobalClosure

/-! 两侧剩余主项都是严格大于一、不能写成 β · ω 的加法主项。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Global.Closure
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data raw)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5WReselectReview (Cut)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal
variable {s t : GeneratedExpr} {x : Cut}

def Residual (a : Ordinal.{0}) := 1 < a ∧ IsPrincipal (· + ·) a ∧ ∀ b, a ≠ b * ω

theorem one_iff : rho s = 1 ↔ s.val.val = [1] := by
  let z : GeneratedExpr := ⟨_,s.property.take 0⟩
  have q : rho z = 0 := OmegaY.PTO.rho_empty rfl
  have r : Order.succ (rho z) = (1 : Ordinal.{0}) := by rw [q];simp
  refine ⟨fun h => weak_succ (s:=z) (h.trans r.symm),fun h => ?_⟩
  obtain ⟨y,k⟩ := exists_succ z
  have u : s = y := Subtype.ext (Subtype.ext (h.trans (weak_succ k).symm))
  rw [u,k,r]

theorem multiply {b : Ordinal.{0}} (p : 0 < rho s) (e : rho s = (b : Ordinal.{0}) * ω) :
    ∃ t, s.val.val = t ++ [2] := by
  have a : 0 < b := by
    by_contra! h
    have z : b = 0 := h.antisymm bot_le
    rw [z,zero_mul] at e;exact p.ne e.symm
  have l : b < rho s := by
    rw [e];simpa using (isNormal_mul_right a).strictMono one_lt_omega0
  obtain ⟨y,r,_⟩ := OmegaY.PTO.below l
  obtain ⟨u,v,f⟩ := factor (y:=y) (fun h => a.ne (r.symm.trans (OmegaY.PTO.rho_empty h)).symm)
  have w : b * ω = rho u * ω := by
    apply le_antisymm
    · exact Ordinary.principal_le (r.symm.trans_lt f.top) (cap_principal _ (positive f.atom.1))
    exact mul_le_mul_left (f.left.trans_eq r) _
  obtain ⟨t,k⟩ := atom_room f.atom
  have h : s = t := (typein_inj OmegaY.PTO.Before).mp (e.trans (w.trans k.rank.symm))
  rw [h];exact ⟨_,k.raw⟩

theorem uncap (a : Atom s.val.val) {w : List ℕ} (h : s.val.val = w ++ [2]) :
    ∃ u : GeneratedExpr, Atom u.val.val ∧ rho s = rho u * ω := by
  let t : GeneratedExpr := ⟨_,s.property.take w.length⟩
  have e : t.val.val = w := by change s.val.val.take _ = _;rw [h,List.take_left]
  have v : w ≠ [] := by
    obtain ⟨l,u⟩ := first_one a.1
    intro z;rw [z,List.nil_append,u] at h;simp at h
  rw [h,Atom,List.tail_append_of_ne_nil v] at a
  have r : Atom t.val.val := by rw [e];exact ⟨v,fun r => a.2 (List.mem_append_left _ r)⟩
  obtain ⟨y,k⟩ := atom_room r
  have q : s = y := Subtype.ext (Subtype.ext (by rw [k.raw,h,e]))
  rw [q];exact ⟨_,r,k.rank⟩

theorem core_iff : Core s.val.val ↔ Residual (rho s) := by
  constructor
  · rintro ⟨a,n,f⟩
    obtain ⟨p,q⟩ := (atom_iff _).mp a
    refine ⟨(show 1 ≤ rho s by simpa using Order.succ_le_iff.mpr p).lt_of_ne (Ne.symm (mt one_iff.mp n)),q,?_⟩
    intro b u
    obtain ⟨w,e⟩ := multiply p u;exact f w e
  rintro ⟨p,q,f⟩
  have a := (atom_iff s).mpr ⟨zero_lt_one.trans p,q⟩
  refine ⟨a,mt one_iff.mpr p.ne',?_⟩
  intro w u
  obtain ⟨b,_,e⟩ := uncap a u;exact f _ e

open R5PointAnchor (code bare)
open R5TriProbe (R)
open TBMS.Native

def CoreB (x : Cut) := Ordinary.Clean x ∧ (code x).columns ≠ [.nil] ∧
  ∀ y : Expr, code x ≠ y.snoc (bare 1)

theorem coreB_iff : CoreB x ↔ Residual (R x) := by
  obtain ⟨s,rfl⟩ := R5WEquality.iso.surjective x
  let x := R5WEquality.iso s
  have r : R x = rho s := R5HighIntegrate.rank R5WEquality.iso _
  change CoreB x ↔ Residual (R x)
  have single : s.val.val = [1] ↔ (code x).columns = [.nil] := by
    have j := (show EqualRank s.val.val x.val.val from ⟨_,_,rfl,rfl,r.symm⟩).identify (successor empty)
    change s.val.val = [1] ↔ x.val.val = .node [[]] at j
    rw [j];refine ⟨fun e => by rw [code,e,R4Validity.columns];rfl,fun e => ?_⟩
    apply R4Validity.enc_injective;apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
    rw [R4Validity.columns (.node [[]])];exact e
  constructor
  · rintro ⟨a,n,f⟩
    rw [r,← core_iff]
    have t := Ordinary.atom r.symm a
    refine ⟨t,mt single.mp n,?_⟩
    intro w h
    obtain ⟨u,z,e⟩ := uncap t h
    have m := Ordinary.matched (R5HighIntegrate.rank R5WEquality.iso u).symm z
    obtain ⟨y,g⟩ := m.ordinary
    have same : R x = R y := by rw [r,e,g.rank,m.eq]
    letI := R5WEqualityWindow.orderF
    rw [R5TriProbe.position,R5TriProbe.position] at same
    exact f _ ((congrArg code ((Ordinal.typein_inj R5WReselectReview.below).mp same)).trans g.extra)
  intro h
  have k := (Ordinary.clean_iff x).mpr ⟨zero_lt_one.trans h.1,h.2.1⟩
  refine ⟨k,fun e => h.1.ne' (r.trans (one_iff.mpr (single.mpr e))),?_⟩
  intro y e
  have m := R5PointAnchor.gen x
  obtain ⟨z,u,_⟩ := R5PointAnchor.of_path (b:=y) (x:=x)
    (R4Prefix.columns m (by rw [e,Expr.columns];exact List.prefix_append _ _))
  obtain ⟨cs,a⟩ := k.1
  rw [e,Expr.columns,← u] at a
  have t : ∃ cs, (code z).columns = .nil :: cs := by
    cases b : (code z).columns with
    | nil => rw [b,List.nil_append] at a;simp [bare] at a
    | cons c l => rw [b,List.cons_append] at a;exact ⟨_,congrArg (fun d => d :: l) (List.cons.inj a).1⟩
  have b : RoomB z x := ⟨t,by rw [e,u]⟩
  exact h.2.2 _ b.rank

end R5Global.Closure
