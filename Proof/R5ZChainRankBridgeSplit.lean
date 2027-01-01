import R5ZChainRankBridgeCopy

/-! 给出首四位标准词的强代表的全部五位数字。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.RankBridge
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Z.Letter
open R5Series (G minG)
variable {s t : Expr} {d : ℕ}

def front (d : ℕ) := [1,d+3,H d,H d+1]

theorem front_high (e : s.val = front d) : NoTwo s := by
  have := hb d
  refine ⟨by rw [len,e];exact (by decide : 1 < 4),?_,?_⟩ <;> simp [e,front] <;> omega

theorem front_split (e : s.val = front d) (g : Generated s) (a : OpenRoot s t) :
    ∃ (r : Expr) (n : ℕ), len r = 5 ∧ r.val.take 2 = [1,2] ∧
      Stem (code r) 1 (d+1) ∧ col (code r) 3 = clip (code r) 2 (bare 1 (d+1)) (bare 1 (d+1)) ∧
      col (code r) 4 = col (code r) 3 ∧ r.val = t.val.take 4 ++ [n+1] ∧ t.val = t.val.take 4 ++ [n+2] := by
  obtain ⟨x,b⟩ := a
  obtain rfl : x = 3 := Nat.succ.inj (b.left.symm.trans ((code_n _).trans (by rw [len,e];rfl)))
  have z : (code s).Same (T d) 4 := code_front (front:=front d) (tail:=[])
    (tail':=[2,d+5,d+5+H d,Vlast d,Vlast d+d+4]) (by rw [e,List.append_nil]) rfl
  obtain ⟨_,_,_,_,p,q,f⟩ := b.lower
  have p₃ := (adjacent_peak (third d) (third_edge d)).transport (B:=code s) (z (by decide : 3 < 4)).symm
  obtain ⟨rfl,rfl⟩ := p₃.unique p
  obtain ⟨r,n,o,i,j⟩ := R5Global.last_peak ((code_n _).symm.trans b.width) q
  have pr := p₃.down_same.trans (z.restrict (by decide : 3 ≤ 4))
  have l : R5Z.Letter.Slot q.down 0 1 (some G) := ⟨(q.down_same (by decide : 1 < 4)).mpr b.link,
    fun _ k => b.cap ((q.down_same (by decide : 1 < 4)).mp k)⟩
  have h := repeat_cells (root_cells f l) (lower_copy p₃)
  have p₁ := (adjacent_peak (first d).form (first d).edge).transport (B:=p₃.down)
    (pr (by decide : 1 < 3)).symm
  have p₂ := (adjacent_peak (R5ZChain.second d) (second_edge d)).transport (B:=p₃.down)
    (pr (by decide : 2 < 3)).symm
  have a₁ : q.down.Peak 2 (bare 1 (d+1)) 1 :=
    (f.restrict (by decide : 1+1 ≤ 4)).peak (Single.push (by decide : 0 < 1) 1) p₁
  have a₂ : q.down.Peak 3 (bare 1 (d+1)) 2 :=
    (f.restrict (by decide : 2+1 ≤ 4)).peak (Single.push (by decide : 0 < 2) 1) p₂
  rw [o] at h a₁ a₂ l
  have w : len r = 5 := by rw [← code_n,← o,q.down_n]
  have u : Anchor (code r) 1 := by
    intro g k a
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Table.lt a))
    exact ⟨(l.2 _ a).antisymm (minG a),rfl⟩
  refine ⟨r,n,w,?_,⟨u,fun _ => l.1,adjacent_clip a₁⟩,adjacent_clip a₂,h,i,j⟩
  have y : (code r).Same (R5Series.base 0) 2 := by
    rw [← o];exact (q.down_same.restrict (by decide)).trans (((open_iff (front_high e) g).mp ⟨_,b⟩).1.pre)
  have k : Dynamics.take r 2 = (OmegaY.PTO.root 0).val := code_injective (by
    rw [code_take];exact take_eq y (by rw [code_n,w];decide) (by rw [code_n];rfl))
  exact congrArg Subtype.val k

theorem front_digits (e : s.val = front d) (g : Generated s) (a : OpenRoot s t) :
    t.val = [1,2,d+5,d+5+H d,d+5+H d+1] := by
  obtain ⟨r,n,w,f,k,l,m,i,j⟩ := front_split e g a
  obtain ⟨x,y,z,h⟩ : ∃ x y z, r.val = [1,2,x,y,z] := by
    change r.val.length = _ at w
    generalize r.val = b at w f ⊢
    match b with
    | [v,u,x,y,z] => simp at f;exact ⟨x,y,z,by rw [f.1,f.2]⟩
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at w
  obtain ⟨W,o⟩ := supply (code r) 5
  have t₁ := actual_fee (v:=2) (by decide : 0 < 1) (by omega : 1 < len r) (by rw [h];rfl) o (by decide)
  have t₂ := actual_fee (v:=x) (by decide : 0 < 2) (by omega : 2 < len r) (by rw [h];rfl) o (by decide)
  have t₃ := actual_fee (v:=y) (by decide : 0 < 3) (by omega : 3 < len r) (by rw [h];rfl) o (by decide)
  have t₄ := actual_fee (v:=z) (by decide : 0 < 4) (by omega : 4 < len r) (by rw [h];rfl) o (by decide)
  rw [m] at t₄
  have xx : x = d+5 := by
    rw [k.form,k.root.single k.link (code_order _) o (by decide),show shell 1 = 1 from rfl] at t₂;omega
  have yy : y = d+5+H d := by
    rw [l,k.double (code_order _) o (by decide),show shell 1 = 1 from rfl] at t₃
    change fee W (col (code r) 2) + 1 = x at t₂
    norm_num at t₃
    unfold H;omega
  have zz : z = y := by omega
  have w4 : (t.val.take 4).length = 4 := by
    have v := congrArg List.length i
    rw [h,List.length_append,List.length_singleton] at v
    change 5 = _ + 1 at v;omega
  have q := congrArg (List.take 4) i
  rw [h,List.take_append_of_le_length w4.ge,List.take_of_length_le w4.le] at q
  rw [← q] at i j
  rw [h] at i
  have b : z = n+1 := by simpa using i
  rw [j];simp only [List.take_succ_cons,List.take_zero,List.cons_append,List.nil_append]
  rw [show n+2 = y+1 by omega,xx,yy]
end R5ZChain.RankBridge
