import R5ZLetterRepeat

/-! 当补写的是父数加一时，补写列的最高要求恰为父处的最低行。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {A : Table} {s t r : Expr} {i j p x : ℕ} {h : Addr}

theorem peak_at_parent (v : A.Peak x h i) (o : A.Ordered) (y : Under A p x) (k : p < x)
    (g : Loc A p G) (d : col v.down x = col A p) : i = p ∧ h = G := by
  have yes : ∀ {f j}, v.down f j x ↔ A f j p := by
    intro f j;change col v.down x f j ↔ col A p f j;rw [d]
  have b : i = p := by
    rcases lt_trichotomy i p with l|l|l
    · have v' : A.Peak (i+(x-i)) h i := by rw [Nat.add_sub_of_le v.left.le];exact v
      have u : Same v.down v'.down (i+(x-i)+1) := by
        have z : A.Peak x h i → ∀ t, x = t → ∀ b : A.Peak t h i, Same v.down b.down (t+1) := by
          rintro _ _ rfl b;exact .refl _ _
        exact z v _ (Nat.add_sub_of_le v.left.le).symm _
      refine (v'.no_cross o u l (by omega) ?_).elim
      intro j f _ w t
      rw [Nat.add_sub_of_le v.left.le]
      exact yes.mpr ((v.down_same k).mp t)
    · exact l
    obtain ⟨_,a⟩ := y l v.left
    exact (lt_irrefl _ (lt (yes.mp ((v.left_iff l).mpr a)))).elim
  subst i
  refine ⟨rfl,(minG v.bit).eq_or_lt.resolve_right (fun l => ?_) |>.symm⟩
  exact lt_irrefl _ (lt (yes.mp (v.edge_iff.mpr ⟨g,l⟩)))

theorem roof_parent (u : Roof s) (l : 0 < p) (k : p < len s) : 2 < s.val[p] := by
  obtain ⟨w,h,y⟩ := u
  apply y
  have a : s.val[p] ∈ s.val.tail := by
    have m : p-1 < s.val.tail.length := by rw [List.length_tail];unfold len at k;omega
    simpa only [List.getElem_tail,Nat.sub_add_cancel l] using List.getElem_mem m
  rwa [show w = s.val.tail by rw [h];rfl]

theorem bump (u : NoTwo s) (z : Under (code s) p (len s)) (l : 0 < p) (k : p < len s) :
    ∃ t : Expr, t.val = s.val ++ [s.val[p]+1] ∧ NoTwo t ∧
      ∃ r : Expr, r.val = s.val ++ [s.val[p]] ∧ col (code r) (len s) = col (code s) p ∧
       ∃ b : (code t).Peak (len s) G p, b.down = code r := by
  obtain ⟨r,d,a⟩ := under_copy z k
  let t := snoc s (l.trans k) s.val[p]
  have y : t.val = s.val ++ [s.val[p]+1] := rfl
  have f := roof_of (l.trans k) u.single u.high
  have b := roof_parent f l k
  have v : NoTwo t := by
    obtain ⟨w,m,q⟩ := f
    have g : Roof t := by
      refine ⟨w ++ [s.val[p]+1],y.trans (congrArg (fun l => l ++ [s.val[p]+1]) m),?_⟩
      intro i j
      rcases List.mem_append.mp j with j|j
      · exact q i j
      rw [List.mem_singleton.mp j];omega
    exact g.cases.resolve_left (by rw [y];intro b;have := congrArg List.length b;simp only [List.length_append,List.length_singleton] at this;unfold len at k;omega)
  have h := lower_code y (by omega) (t:=r) (by simpa using d)
  obtain ⟨g,i,m,e⟩ := h
  have f : (code t).Same (code s) (len s) := code_front y (tail':=[]) (List.append_nil _).symm
  have y' : Under (code t) p (len s) := by
    intro j r h;obtain ⟨_,w⟩ := z r h;exact touch ((f h).mpr w)
  obtain ⟨_,w⟩ := (u.tall l k).path
  have g' : Loc (code t) p G := Loc.of_bit ((f k).mpr (lower w (Loc.head _ _ _) (minG w)))
  obtain ⟨rfl,rfl⟩ := peak_at_parent m (code_order _) y' k g' (by rw [e];exact a.trans (f.colEq k).symm)
  exact ⟨_,y,v,_,d,a,m,e⟩
end R5Z.Letter
