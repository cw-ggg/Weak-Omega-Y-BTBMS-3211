import R5GlobalPowerSpan

/-! 局部平移在原始弱词上逐位加一，附着空位由 2 变成 3。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Global.Power
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series.Figure.Affine (align num num_take reduce)
open R5Series.Figure.Nest (Real cut_map cut_flip)
open OmegaY.Expansion.Dynamics (GeneratedExpr Expr)
variable {A B : Table} {K x a d e : ℕ} {h : Addr} {s t : GeneratedExpr}

theorem lower (p : A.Peak x h a) : (term p 1).take (x+1) = p.down := by
  have w : x+1 ≤ (term p 1).n := by rw [term_n,border,one_mul];have := p.left;omega
  exact take_eq (((take_same _ _).restrict (w.trans_eq (term_n p 1))).trans (tiles p 1).start) w rfl

theorem down (v : Attached A d e) (p : A.Peak x h a) (l : e ≤ a) : Attached p.down d e := by
  rw [← lower p];exact (v.next p l 1).take _

theorem pre (p : A.Peak x h a) (l : e ≤ x) : p.down.take e = A.take e := by
  rw [← lower p,take_take _ (by omega),term_cut _ _ l]

theorem real_down (r : Real A) (w : A.n = x+1) (p : A.Peak x h a) : Real p.down := by
  rw [← lower p];exact (r.copy w p _).take _

theorem span_take (v : Span K A B) (l : 2 ≤ x) :
    Span K (A.take x) (B.take (mv 2 4 x)) := by
  have u := v.len
  exact ⟨v.real.take _,v.image.take _,by rw [take_n,take_n];unfold mv;split <;> omega,
    by rw [take_take _ l,v.base],by rw [take_take _ (mv_ge l),v.front],v.fromA.take _,
    v.fromB.take _,v.inside.take _,cut_map v.forward _,cut_flip v.back l⟩

theorem span_down (v : Span K A B) (w : A.n = x+1) (p : A.Peak x h a) (l : 2 ≤ a) :
    ∃ q : B.Peak (x+2) (h.map (mv 2 4)) (mv 2 4 a), Span K p.down q.down := by
  obtain ⟨q,u,z⟩ := align v.left v.right v.len w v.forward v.back p l
  have y := v.len
  have m := p.left
  have t : mv 2 4 x = x+2 := by unfold mv;split <;> omega
  have r : 4 ≤ mv 2 4 a := mv_ge l
  have k : Span K p.down q.down :=
    ⟨real_down v.real w p,real_down v.image (by omega) q,by rw [Peak.down_n,Peak.down_n];omega,
      by rw [pre p (by omega : 2 ≤ x),v.base],by rw [pre q (by omega : 4 ≤ mv 2 4 x),v.front],
      down v.fromA p l,down v.fromB q (by omega),down v.inside q r,u,z⟩
  exact ⟨t ▸ q,by rw [(Free.unique q _ t.symm).1];exact k⟩

theorem header (v : Span K (board s) (board t)) :
    t.val.val.take 4 = [1,K+4,2,K+6] ∧ s.val.val.take 2 = [1,K+4] := by
  have q : OmegaY.Expansion.Dynamics.take t.val 4 =
      OmegaY.Expansion.Dynamics.take (R5PointWeak.Seam.entry (K+2)).val 4 := by
    apply code_injective;rw [code_take,code_take];exact v.front
  have f : OmegaY.Expansion.Dynamics.take s.val 2 = (OmegaY.PTO.root (K+2)).val := by
    apply code_injective;rw [code_take];exact v.base
  refine ⟨(congrArg Subtype.val q).trans ?_,congrArg Subtype.val f⟩
  change (R5PointWeak.Seam.entry (K+2)).val.val.take 4 = _
  rw [R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)];rfl

theorem number (v : Span K (board s) (board t)) (w : (board s).n = x+1) (l : 2 ≤ x) :
    num t.val.val (x+2) = num s.val.val x + 1 := by
  induction s using (InvImage.wf board Table.wellFounded.transGen).induction generalizing t with
  | h s ih =>
    have m := v.len
    have z : (board t).n = x+2+1 := by omega
    have b : len s.val = x+1 := (code_n _).symm.trans w
    have c : len t.val = x+2+1 := (code_n _).symm.trans z
    rcases active_or (board s) 2 x with blank|⟨g,i,r,f⟩
    · have a : (board s).Peak x G 0 := by
        refine ⟨(v.fromA le_rfl (by decide) l (by omega)).mpr ⟨rfl,rfl⟩,?_⟩
        intro h i u
        rcases lt_or_ge i 2 with o|o
        · obtain ⟨rfl,rfl⟩ := (v.fromA (Nat.zero_le _) o l (bound u)).mp u
          exact ⟨le_rfl,fun _ => le_rfl⟩
        exact (blank o u).elim
      have o : (board t).Peak (x+2) G 2 := by
        refine ⟨(v.inside le_rfl (by decide) (by omega) (by omega)).mpr ⟨rfl,rfl⟩,?_⟩
        intro h i u
        rcases lt_or_ge i 2 with o|o
        · have y := (v.fromB (Nat.zero_le _) o (by omega) (bound u)).mp u
          exact ⟨y.1.le,fun _ => o.le⟩
        rcases lt_or_ge i 4 with y|y
        · have j := (v.inside o y (by omega) (bound u)).mp u
          exact ⟨j.1.le,fun _ => j.2.le⟩
        have d := v.back y (bound u) u
        rw [show mv 4 2 (x+2) = x by unfold mv;split <;> omega] at d
        exact (blank (mv_ge y) d).elim
      let s0 : GeneratedExpr := ⟨_,s.property.take x⟩
      have t0 : (board s0).n = x := by
        rw [board,code_n];change (s.val.val.take _).length = _
        rw [List.length_take];unfold len at b;omega
      have e : WeakRoom s0 s := ⟨by rw [t0];exact (code_take _ _).symm,
        by rw [t0,w],by rw [t0];exact a⟩
      have j : num s.val.val x = 2 := by
        have t1 : s0.val.val.length = x := (code_n _).symm.trans t0
        rw [e.raw,← t1,num,List.getElem?_concat_length];rfl
      rw [R5Series.Figure.Affine.base c (by decide : 0 < 2) o,j,
        ← num_take _ (by decide : 2 < 4),(header v).1];rfl
    obtain ⟨h,a,p⟩ := (split_last (board s) x).resolve_left fun u => u f
    obtain ⟨q,u⟩ := span_down v w p (v.left.active p r f)
    obtain ⟨s',e⟩ := u.real
    obtain ⟨t',k⟩ := u.image
    have h1 := p.desc w
    have h2 := p.down_n
    rw [← e,← k] at u
    rw [← e] at h1 h2
    have i0 := ih s' h1 u h2
    obtain ⟨s0,_,d,_,r0⟩ := reduce b p
    obtain ⟨t0,_,d',_,r1⟩ := reduce c q
    obtain rfl : s0 = s'.val := code_injective (d.trans e.symm)
    obtain rfl : t0 = t'.val := code_injective (d'.trans k.symm)
    omega

def liftY (s : List ℕ) : List ℕ := s.take 2 ++ [2,s[1]?.getD 0+2] ++ (s.drop 2).map Nat.succ

theorem word (v : Span K (board s) (board t)) : t.val.val = liftY s.val.val := by
  have m := v.len
  rw [board,code_n,board,code_n,len,len] at m
  have u := (header v).2
  have w := congrArg List.length u
  rw [List.length_take,List.length_cons,List.length_cons,List.length_nil] at w
  have g : s.val.val[1]? = some (K+4) := by
    rw [← List.getElem?_take_of_lt (by decide : 1 < 2),u];rfl
  rw [liftY,u,g,Option.getD_some]
  refine (List.take_append_drop 4 t.val.val).symm.trans (congrArg₂ List.append (header v).1 ?_)
  apply List.ext_getElem (by rw [List.length_map,List.length_drop,List.length_drop];omega)
  intro i r b
  rw [List.length_drop] at r
  have d : 2+i < s.val.val.length := by omega
  let y : GeneratedExpr := ⟨_,s.property.take (2+i+1)⟩
  let z : GeneratedExpr := ⟨_,t.property.take (2+i+2+1)⟩
  have v' : Span K (board y) (board z) := by
    have j := span_take v (by omega : 2 ≤ 2+i+1)
    rw [show mv 2 4 (2+i+1) = 2+i+2+1 by unfold mv;split <;> omega] at j
    unfold board at j;rw [← code_take,← code_take] at j;exact j
  have e := number v' (x:=2+i) (by rw [board,code_n];change (s.val.val.take _).length = _
                                   rw [List.length_take];omega) (by omega)
  change num (t.val.val.take _) _ = num (s.val.val.take _) _ + 1 at e
  rw [num_take _ (by omega),num_take _ (by omega),show 2+i+2 = 4+i by omega,
    num,num,List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem d,Option.getD_some,
    Option.getD_some] at e
  rw [List.getElem_drop,List.getElem_map,List.getElem_drop];exact e

end R5Global.Power
