import R5ZBareNativeBound
/-! 去掉冠内不再用的列，并在两张表间同时平移真实复制。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZBareNative
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5Series R5Z.Letter
open OneY.Normalization (push)
noncomputable section
variable {B T : Table} {k : ℕ}

theorem strip {s : GeneratedExpr} (a : Attached (board s) 0 (1+k)) (w : 1+k ≤ (board s).n) :
    ∃ u : OmegaY.Expansion.Dynamics.Expr, (code u).Ins (board s) 1 k ∧
      u.val = 1 :: s.val.val.drop (1+k) := by
  have f : (board s).Free 1 k := by
    intro g i y l t d z
    have := ((a (Nat.zero_le _) t d (bound z)).mp z).2;omega
  obtain ⟨B,p⟩ := f.omit w
  obtain ⟨u,rfl⟩ := (p.ordered (code_order s.val)).represent
  have y := ins_digits (t:=s.val) p
  have q : u.val.take 1 = [1] := single_word (s:=OmegaY.Expansion.Dynamics.take u 1)
    (List.length_take.trans (min_eq_left (by change 1 ≤ len u;rw [← code_n];exact p.size)))
  exact ⟨u,p,(List.take_append_drop 1 u.val).symm.trans (by rw [q,←y];rfl)⟩

theorem matching (g : Attached T 0 1) (a : Attached B 0 (1+k)) (h : T.Ins B 1 k) :
    Cross T 1 (1+k) ∧ Cross B (1+k) 1 ∧ Maps 1 (1+k) T B T.n ∧ Maps (1+k) 1 B T B.n := by
  have c : Cross B (1+k) 1 := fun ⦃_ _ _⦄ l d z =>
    ⟨((a (Nat.zero_le _) l d (bound z)).mp z).1,Nat.one_pos⟩
  have d : Cross T 1 (1+k) := fun ⦃_ _ _⦄ l u z =>
    ⟨((g (Nat.zero_le _) l u (bound z)).mp z).1,by omega⟩
  have l : 1 ≤ 1+k := by omega
  have e : 1+k-1 = k := by omega
  refine ⟨d,c,?_,?_⟩
  · intro g i j b t z
    rw [mv_shift l b,mv_shift l (b.trans (lt z).le),mv_slide d z b l,e]
    exact h.rel.mpr z
  intro g i j b t z
  have y := h.rel (h:=g.map (mv (1+k) 1)) (i:=mv (1+k) 1 i) (j:=mv (1+k) 1 j)
  have i0 := mv_unshift l b
  have j0 := mv_unshift l (b.trans (lt z).le)
  have a0 := mv_slide_rev c z b l
  rw [e] at i0 j0 a0
  rw [i0,j0,a0] at y;exact y.mp z

theorem moved (g : Attached T 0 1) (a : Attached B 0 (1+k)) (h : T.Ins B 1 k)
    (p : T.Peak 6 (bare 5 1) 5) (n : ℕ) :
    wt 1 (term p n) = wt (1+k) (term (h.peak (by decide) p) n) := by
  obtain ⟨c,d,l,r⟩ := matching g a h
  have q : B.Peak (6+k) (bare (5+k) 1) (5+k) := h.peak (by decide) p
  have f6 : mv 1 (1+k) 6 = 6+k := by unfold mv;split <;> omega
  have f5 : mv 1 (1+k) 5 = 5+k := by unfold mv;split <;> omega
  have b6 : mv (1+k) 1 (6+k) = 6 := by unfold mv;split <;> omega
  have b5 : mv (1+k) 1 (5+k) = 5 := by unfold mv;split <;> omega
  have u := Maps.child c l p (by decide) (show B.Peak (mv 1 (1+k) 6)
    ((bare 5 1).map (mv 1 (1+k))) (mv 1 (1+k) 5) by
    rw [bare,Addr.map_tip,f6,f5];exact q) n
  have z := Maps.child d r q (by omega) (show T.Peak (mv (1+k) 1 (6+k))
    ((bare (5+k) 1).map (mv (1+k) 1)) (mv (1+k) 1 (5+k)) by
    rw [bare,Addr.map_tip,b6,b5];exact p) n
  simp only [term,output, f5,f6,b5,b6,bare,Addr.map_tip] at u z
  change _ = wt (1+k) (term q n)
  exact shifted (c.next p (by decide) n) (d.next q (by omega) n)
    (by rw [term_n,term_n,border,border,show 6+k-(5+k)=1 by omega];omega) u z

theorem recover (h : T.Ins B 1 1)
    (q : B.Peak 7 (bare 6 1) 6) : T.Peak 6 (bare 5 1) 5 := by
  have m : T (bare 5 1) 5 6 := h.rel.mp q.bit
  obtain ⟨b,i,p⟩ := (split_last T 6).resolve_left (fun e => e m)
  obtain ⟨x,y⟩ := (h.peak (by decide) p).unique q
  have e : i = 5 := by unfold push at y;split at y <;> omega
  subst i
  have z : b = bare 5 1 := (shiftMono 1 1).injective (show b.map (push 1 1) = (bare 5 1).map (push 1 1) from x)
  rw [←z];exact p

theorem native_weight : ∃ q : (board Y).Peak 8 (bare 7 1) 7,
    ∀ n, wt 3 (term q (n+1)) = R5TriProbe.R (V (n+2)) := by
  obtain ⟨s,w,p,K,e⟩ := peak
  have a : Attached (board s) 0 2 := by
    apply R5Z.Roots.attached (x:=s) (by rw [R5Z.Roots.raw,e,R5Global.Atom];simp) (by decide)
    intro i;have u : s.val.val[2]? = some 2 := by rw [e];rfl
    rw [List.getElem?_eq_getElem i] at u;exact Option.some.inj u
  have b : Attached (board Y) 0 3 := by
    apply R5Z.Roots.attached (x:=Y) (by rw [R5Z.Roots.raw,digits,R5Global.Atom];decide) (by decide)
    intro i;have u : Y.val.val[3]? = some 2 := by rw [digits];rfl
    rw [List.getElem?_eq_getElem i] at u;exact Option.some.inj u
  obtain ⟨u,h,y⟩ := strip (k:=1) a (by rw [w.size];decide)
  obtain ⟨t,j,z⟩ := strip (k:=2) b (by rw [board,code_n,len,digits];decide)
  have m : u.val = [1,2,5,8,10,4,9] := by rw [y,e];rfl
  obtain rfl : u = t := Subtype.ext (by rw [m,z,digits];rfl)
  have g : Thin u := ⟨⟨_,m⟩,by rw [m];decide⟩
  have l := recover h p
  let v : Setup (board s) := ⟨w,p⟩
  refine ⟨j.peak (by decide) l,fun n => ?_⟩
  exact (moved g.attached b j l (n+1)).symm.trans ((moved g.attached a h l (n+1)).trans (stair_rank v n))
end
end R5ZBareNative
