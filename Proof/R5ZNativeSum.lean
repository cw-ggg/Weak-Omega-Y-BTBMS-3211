import R5GlobalAtom
/-! §3.1 有限和的原生准入。分别从一侧标准性推出相同的尾界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Z.Sum
open R5Global (Head Room RoomB plus suffix join)
open R5Series.Figure (Data raw)
open R5Translator (EqualRank)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5WReselectReview (Cut below)
open R5TriProbe (R)
open BTBMS (Forest)
open Ordinal
open scoped Ordinal

variable {s : GeneratedExpr} {b : Cut} {x : Forest} {w : List ℕ}

def Y (w : List ℕ) := ∃ u : GeneratedExpr, u.val.val = w
def B (x : Forest) := ∃ v : Cut, v.val.val = x

theorem splitY (r : Room s b) (d : w < [2]) (a : Y (s.val.val ++ w)) :
    Y w ∧ w < s.val.val ++ [2] := by
  obtain ⟨t,h⟩ := a
  have lo : rho s ≤ rho t := by
    rw [R5Global.le,h]; exact le_of_not_gt (List.prefix_append _ _).le
  have hi : rho t < rho s * ω := by
    rw [r.less,h]; exact List.Lex.append_left (· < ·) d _
  obtain ⟨_,j⟩ := r.weak
  obtain ⟨u,e,k,_⟩ := j.interval lo hi
  have f : u.val.val = w := List.append_cancel_left (e.symm.trans h)
  exact ⟨⟨u,f⟩,by rw [← f]; exact (r.less u).mp k⟩

theorem splitB (r : Room s b) (e : ∃ cs, x.cols = [] :: cs) (a : B (plus b.val.val x)) :
    ∃ v : Cut, v.val.val = x ∧ R v < R b * ω := by
  letI := R5WEqualityWindow.orderF
  obtain ⟨z,h⟩ := a
  obtain ⟨p,m⟩ := r.ordinary
  have l : R b < R z ∧ R z < R p := by
    obtain ⟨cs,q⟩ := e
    have c : ∃ ds, (R5PointAnchor.code z).columns =
        (R5PointAnchor.code b).columns ++ TBMS.Native.Column.nil :: ds := by
      unfold R5PointAnchor.code
      rw [h,R5Global.enc_plus,R5PointAnchor.plus,R5PointAnchor.join,
        TBMS.Native.Expr.columns_append,R5PointAnchor.Move.cols,R4Validity.columns x,q,
        List.map_cons,List.map_cons]
      exact ⟨_,rfl⟩
    obtain ⟨_,c⟩ := c
    exact R5Global.Ordinary.boundary m c
  let d := R z - R b
  have hi : d < R p := (sub_le_self _ _).trans_lt l.2
  let k : d < type below := hi.trans ((R5TriProbe.position p).trans_lt (typein_lt_type below p))
  let v := enum below ⟨d,k⟩
  have q : R v = d := (R5TriProbe.position _).trans (typein_enum below k)
  have up : R v < R p := q.trans_lt hi
  obtain ⟨y,ey,ry⟩ := m.add up
  have hz : y = z := by
    apply (typein_inj below).mp
    rw [← R5TriProbe.position,← R5TriProbe.position,ry,q]
    exact Ordinal.add_sub_cancel_of_le l.1.le
  have u := congrArg (suffix b.val.val.cols.length) (ey.symm.trans (hz ▸ h : y.val.val = _))
  rw [R5Global.suffix_plus,R5Global.suffix_plus] at u
  exact ⟨v,u,up.trans_eq m.rank⟩

theorem y_near (t : GeneratedExpr) : t.val.val < [2] := by
  rcases t.val.property with e|⟨_,e,_⟩
  · rw [e]; exact List.Lex.nil
  rw [e];exact List.Lex.rel (by decide)

theorem b_near (v : Cut) (h : v.val.val.cols ≠ []) : ∃ cs, v.val.val.cols = [] :: cs := by
  obtain ⟨t,rfl⟩ := R5WEquality.iso.surjective v
  have ne : R5PointAnchor.code (R5WEquality.iso t) ≠ .nil := by
    intro e
    have a := congrArg TBMS.Native.Expr.columns e
    rw [R5PointAnchor.code,R4Validity.columns] at a
    exact h (List.map_eq_nil_iff.mp a)
  obtain ⟨cs,e⟩ := R5Global.Ordinary.front ((show 0 ≤ R (R5PointAnchor.child (R5WEquality.iso t) 0) from bot_le).trans_lt
    (R5PointAnchor.smaller ne 0))
  rw [R5PointAnchor.code,R4Validity.columns] at e
  cases z : (R5WEquality.iso t).val.val.cols with
  | nil => contradiction
  | cons c l =>
    rw [z,List.map_cons,List.cons.injEq] at e
    have eq := e.1
    cases c with
    | nil => exact ⟨_,rfl⟩
    | cons a c =>
      have a := congrArg TBMS.Native.Column.entries eq
      simp [R4Validity.entries,TBMS.Native.Column.entries] at a

theorem pair_iff {p q : Data} (hp : Head p) (hq : EqualRank q.1 q.2) :
    (Y (join p q).1 ↔ q.1 < p.1 ++ [2]) ∧
    (B (join p q).2 ↔ q.1 < p.1 ++ [2]) ∧
    (EqualRank (join p q).1 (join p q).2 ↔ q.1 < p.1 ++ [2]) := by
  obtain ⟨s,b,rfl,r⟩ := hp
  obtain ⟨t,v,f,g,rank⟩ := hq
  change (Y (s.val.val ++ q.1) ↔ _) ∧ (B (plus b.val.val q.2) ↔ _) ∧ _
  simp only [join,raw,← f,← g]
  have l := fun y => (splitY r (y_near t) y).2
  have fwd := fun h => r.add rank ((r.less t).mpr h)
  refine ⟨⟨l,fun h => ?_⟩,⟨?_,fun h => ?_⟩,⟨?_,?_⟩⟩
  · obtain ⟨a,_,e,_⟩ := fwd h; exact ⟨a,e⟩
  · intro h
    by_cases z : v.val.val.cols = []
    · have ww : R5PointAnchor.code v = .nil := by
        apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
        rw [R5PointAnchor.code,R4Validity.columns,z]; rfl
      rw [← r.less,rank,R5PointAnchor.rank_nil ww]
      exact mul_pos (R5Global.positive (R5Global.Head.atom
        (p:=raw s b) ⟨_,_,rfl,r⟩).1) Ordinal.omega0_pos
    obtain ⟨u,e,k⟩ := splitB r (b_near v z) h
    have eq : u = v := Subtype.ext (Subtype.ext e)
    rw [← r.less,r.eq,rank,← eq];exact k
  · obtain ⟨_,a,_,e,_⟩ := fwd h;exact ⟨a,e⟩
  · rintro ⟨a,_,e,_⟩;exact l ⟨a,e⟩
  exact fwd

end R5Z.Sum
