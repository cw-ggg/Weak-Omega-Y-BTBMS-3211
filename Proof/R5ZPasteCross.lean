import R5ZPastePeriod

/-! 定位首次从前缀外展开到前缀内的一步。 -/
set_option maxHeartbeats 1800000
namespace R5ZPaste.Period
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (bare duo code child)
open R5WReselectReview (Cut)
open R5Global
open R5TriProbe (R)
variable {a b : Expr} {c d : Column} {p n j w i : ℕ} {cs xs ts bs ys : List Column} {x y z : Cut}

noncomputable def body (p w j : ℕ) (cs : List Column) := cs.map (raiseColumn p ((j+1)*w))

theorem wave {s : List Entry} (eq : w = cs.length+1) (l : 0 < p) (k : ∀ d ∈ cs, p ≤ Scope.headP d)
    (lim : p ≤ Scope.baseOf (c.entries ++ [(p,a)])) (h : Last xs i) (j n : ℕ)
    (t : bs.length+1 = p + (j+1)*w) (m : bs.length < xs.length)
    (e : bs ++ loop ⟨p,p+w,c,0,false⟩ ((Expr.ofColumns cs).snoc d) s j n = xs ++ ys)
    (q : ∃ c, ys.head? = some c ∧ Scope.headP c ≤ 1) : next xs i <+: ys := by
  induction n generalizing j bs with
  | zero => rw [loop,List.append_nil] at e;rw [e,List.length_append] at m;omega
  | succ n ih =>
    have u : 0 < w := by omega
    rw [loop,prepend,if_neg (by simp)] at e
    simp only [replace,raised_columns,TBMSY.Band.list_columns,Nat.add_sub_cancel_left] at e
    let f := head p w j c s
    let vs := body p w j cs
    let zs := loop ⟨p,p+w,c,0,false⟩ ((Expr.ofColumns cs).snoc d) s (j+1) n
    change bs ++ f :: (vs ++ zs) = xs ++ ys at e
    rw [← List.cons_append,← List.append_assoc] at e
    have lvs : vs.length+1 = w := by simp [vs,body,eq]
    have g : Internal vs := by
      intro b v
      obtain ⟨r,h',rfl⟩ := List.mem_map.mp v
      exact lifted (k _ h') l (Nat.mul_pos (by omega) u)
    rcases lt_trichotomy (bs ++ f :: vs).length xs.length with r|r|r
    · exact ih (j+1) (bs:=bs ++ f :: vs) (by rw [List.length_append,List.length_cons,Nat.add_mul,one_mul];omega) r e
    · have b := List.append_inj e r
      have a0 : xs = bs ++ f :: vs := b.1.symm
      have e0 : ys = zs := b.2.symm
      obtain ⟨v,hd,vh⟩ := q
      cases n with
      | zero => rw [e0] at hd;contradiction
      | succ n =>
        unfold zs at e0
        rw [loop,prepend,if_neg (by simp)] at e0
        simp only [replace,raised_columns,TBMSY.Band.list_columns,Nat.add_sub_cancel_left] at e0
        rw [e0,List.head?_cons] at hd
        obtain rfl := Option.some.inj hd
        obtain ⟨rfl,v⟩ := seam h a0 g l u lim vh
        unfold head at v
        rw [next,a0,← List.drop_drop,List.drop_left,List.length_append,List.length_cons,
          Nat.add_sub_cancel_left,lvs,t,e0,v]
        change duo :: (cs.map (raiseColumn p ((j+1)*w))).map _ <+: _
        rw [List.map_map,show raiseColumn (p+(j+1)*w) w ∘ raiseColumn p ((j+1)*w) =
          raiseColumn p ((j+1+1)*w) from by funext r;rw [Function.comp_apply,againCol,Nat.add_mul (j+1) 1,one_mul]]
        exact ⟨_,List.cons_append⟩
    obtain ⟨v,hd,vh⟩ := q
    have z : (bs ++ f :: vs)[xs.length]? = some v := by
      rw [← List.getElem?_append_left (l₂:=zs) r,e,List.getElem?_append_right le_rfl,Nat.sub_self,
        ← List.head?_eq_getElem?,hd]
    rw [List.getElem?_append_right m.le,show xs.length-bs.length = xs.length-bs.length-1+1 by omega,
      List.getElem?_cons_succ] at z
    exact (vh.not_gt (g _ (List.mem_of_getElem? z))).elim

theorem overlap (h : Last xs i) (g : Generated (b.snoc (c.snoc p a)))
    (l : ¬ xs <+: (b.snoc (c.snoc p a)).columns)
    (k : Raw.fs (b.snoc (c.snoc p a)) n = some (code y)) (e : (code y).columns = xs ++ ys)
    (q : ∃ c, ys.head? = some c ∧ Scope.headP c ≤ 1) : next xs i <+: ys := by
  have base (r : b.columns <+: (code y).columns) : b.columns.length < xs.length := by
    have u : ¬ xs <+: b.columns := fun t => l (t.trans (List.prefix_append _ _))
    have v := (List.prefix_or_prefix_of_prefix (show xs <+: (code y).columns from ⟨_,e.symm⟩) r).resolve_left u
    exact v.length_le.lt_of_ne fun t => u (by rw [v.eq_of_length t])
  have no (d : Column) (f : code y = b.snoc d) : False := by
    have v := base (by rw [f];exact List.prefix_append _ _)
    rw [f,Expr.columns] at e
    have t := congrArg List.length e
    rw [List.length_append,List.length_append,List.length_singleton] at t
    obtain ⟨_,m,_⟩ := q
    rw [List.length_eq_zero_iff.mp (show ys.length = 0 by omega)] at m;contradiction
  rw [Raw.fs,Raw.run,Nat.zero_add] at k
  cases z : locate (b.columns.length+1) a with
  | some f =>
    rw [z] at k;dsimp only at k;split at k
    · exact (no _ (Option.some.inj k).symm).elim
    split at k
    · obtain ⟨_,_,j⟩ := Option.map_eq_some_iff.mp k;exact (no _ j.symm).elim
    obtain ⟨_,j⟩ := Ordinary.limited k;exact (no _ j).elim
  | none =>
    rw [z] at k
    have t := Scope.last_fits (Scope.ok_snoc.mp (Scope.generated_ok g)).2
    have pos : 0 < p := t.1
    have lim : p ≤ b.columns.length := by have z : p < 0+b.columns.length+1 := t.2.1;omega
    let d := c.snoc p a
    have src : Expr.ofColumns ((b.snoc d).columns.drop p) = (Expr.ofColumns (b.columns.drop p)).snoc d := by
      apply Scope.cols_inj
      rw [TBMSY.Band.list_columns,Expr.columns,List.drop_append_of_le_length lim,Expr.columns,TBMSY.Band.list_columns]
    unfold splice at k
    dsimp only at k
    split at k
    · contradiction
    rw [Nat.sub_zero,src,if_neg (by simp),replace,fixed0] at k
    have a0 := congrArg Expr.columns (Option.some.inj k).symm
    rw [TBMSY.Band.list_columns] at a0
    have v := base ⟨_,a0.symm⟩
    let w := (b.columns.drop p).length+1
    have y0 : b.columns.length+1 = p+w := by unfold w;rw [List.length_drop];omega
    rw [y0] at a0
    exact wave (w:=w) rfl pos (above t.2.2.2.1) (c:=c) (a:=a) t.2.2.1 h 0 n (by simpa) v (a0.symm.trans e) q

/-- 见到更长前缀时，或者它向末块内部继续，或者已完整再抄了一份末块。 -/
theorem reach (a : Last (code x).columns i) (l : R x < R y) :
    (code x).columns <+: (code y).columns ∨ ∃ z : Cut, ∃ ys,
    (code z).columns = (code x).columns ++ ys ∧
    ((∃ c, ys.head? = some c ∧ 1 < Scope.headP c) ∨ next (code x).columns i <+: ys) := by
  induction y using R5WEqualityWindow.orderF.wf.induction with
  | h y ih =>
    by_cases v : (code x).columns <+: (code y).columns
    · exact .inl v
    right
    have ne : code y ≠ .nil := fun e => l.not_ge ((R5PointAnchor.rank_nil e).trans_le bot_le)
    obtain ⟨n,s⟩ := R5PointAnchor.cofinal l
    rcases R5PointAnchor.split_word (code y) with t|⟨b,t⟩|h
    · contradiction
    · have q := R5PointAnchor.drop _ t n
      have j : ¬ (code x).columns <+: (code (child y n)).columns := by
        rw [q];exact fun e => v (by rw [t];exact e.trans (List.prefix_append _ _))
      rcases s.eq_or_lt with e|e
      · have k : x = child y n := by
          letI := R5WEqualityWindow.orderF
          rw [R5TriProbe.position,R5TriProbe.position] at e
          exact (Ordinal.typein_inj R5WReselectReview.below).mp e
        exact (j (by rw [k])).elim
      exact (ih _ (R5PointAnchor.prior ne n) e).resolve_left j
    have q := s.trans_lt (R5PointAnchor.increasing h (Nat.lt_succ_self n))
    rcases ih _ (R5PointAnchor.prior ne (n+1)) q with j|j
    · obtain ⟨b,c,p,k,t⟩ := h
      have g := R5PointAnchor.gen y
      have u := R5PointAnchor.fs y (n+1)
      rw [t] at g u v
      obtain ⟨ys,e⟩ := j
      refine ⟨_,_,e.symm,?_⟩
      have b := Ordinary.long ⟨_,e⟩ q
      rw [← e,List.length_append] at b
      cases ys with
      | nil => simp at b
      | cons d ys =>
        rcases lt_or_ge 1 (Scope.headP d) with f|f
        · exact .inl ⟨_,rfl,f⟩
        exact .inr (overlap a g v u e.symm ⟨_,rfl,f⟩)
    exact j
end R5ZPaste.Period
