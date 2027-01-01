import R5ZSelfPeakArray
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZSelfPeak
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics R5Series
open OmegaY.PTO (rho child)
open R5ZSelfWindow (ruler part word rootPeak)
open R5ZSelfRank (src)
open OneY.Normalization (push)
open scoped Ordinal
theorem rulerAtt : Attached (R5Series.board ruler) 0 2 := by
  apply R5Z.Roots.attached (by rw [R5Z.Roots.raw,word,R5Global.Atom];decide) (by decide)
  intro l
  have e : ruler.val.val[2]? = some 2 := by rw [word];rfl
  rw [List.getElem?_eq_getElem l] at e;exact Option.some.inj e

theorem omitOne {s : Expr} (u : s.val = [1,2,5,15,24,51]) : Ins (code s) (R5Series.board ruler) 1 1 := by
  have f : Table.Free (R5Series.board ruler) 1 1 := by
    intro g i j l b d v
    have := ((rulerAtt (Nat.zero_le _) b d (Table.bound v)).mp v).2;omega
  obtain ⟨A,p⟩ := f.omit (by rw [R5Series.board,code_n,len,word];decide)
  obtain ⟨t,rfl⟩ := (p.ordered (code_order _)).represent
  have z := R5Z.Letter.ins_digits p
  have a : t.val.take 1 = [1] := single_word (s:=Dynamics.take t 1)
    (List.length_take.trans (min_eq_left (by change 1 ≤ len t;rw [←code_n];exact p.size)))
  rw [word] at z
  have e : t = s := Subtype.ext (by rw [← List.take_append_drop 1 t.val,a,←z,u];rfl)
  rwa [←e]

theorem rowRank (n : ℕ) {s : Expr} (u : s.val = [1,2,5,15,24,51])
    (e : rank s = rho src) : rank (next s n) = OneY.Normalization.rank (row n) := by
  have l : KeyDimension s 1 := by
    apply (Low.rank_iff s).mpr
    have a := (Bridge.small_standard _ src.property).mpr
      (by change src.val.val < [1,4];rw [R5ZSelfRank.left];decide)
    exact ⟨_,(Bridge.low_rank _ a).trans ((generated_rank src).trans e.symm)⟩
  rw [←Bridge.low_rank _ ((Dynamics.Path.single s n).key_dimension l)]
  have y : Bridge.read s = strong := ZeroY.Expr.ext u
  have q : Bridge.read (next s n) = OneY.Numeric.expand (Bridge.read s) n :=
    ZeroY.Expr.ext (Low.low_shared _ l s (.refl _) n)
  rw [q,y]

theorem widthR : (R5Series.board ruler).n = 7 := by rw [R5Series.board,code_n,len,word];rfl

theorem peaks {s : Expr} (a : Ins (code s) (R5Series.board ruler) 1 1) :
    ∃ h, (code s).Peak 5 h 4 ∧ (R5Series.board ruler).Peak 6 (h.map (push 1 1)) 5 := by
  obtain ⟨g,t⟩ := rootPeak
  rcases split_last (code s) 5 with b|⟨h,k,p⟩
  · exact (a.blank (by decide) b t.bit).elim
  have q := a.peak (by decide) p
  have e := (q.unique t).2
  obtain rfl : k = 4 := by unfold push at e;split at e <;> omega
  exact ⟨_,p,q⟩

theorem weight {s : Expr} (a : Ins (code s) (R5Series.board ruler) 1 1)
    (u : Attached (code s) 0 1) {h : Addr} (p : (code s).Peak 5 h 4)
    (q : (R5Series.board ruler).Peak 6 (h.map (push 1 1)) 5) (n : ℕ) :
    wt 2 (term q n) = wt 1 (term p n) := by
  have c : Cross (code s) 1 2 := fun ⦃_ _ _⦄ l d v =>
    ⟨((u (Nat.zero_le _) l d (Table.bound v)).mp v).1,by decide⟩
  have b : Cross (R5Series.board ruler) 2 1 := fun ⦃_ _ _⦄ l d v =>
    ⟨((rulerAtt (Nat.zero_le _) l d (Table.bound v)).mp v).1,by decide⟩
  have toR : Maps 1 2 (code s) (R5Series.board ruler) (code s).n := by
    intro g i j l _ v
    rw [mv_shift (by decide : 1 ≤ 2) l,mv_shift (by decide : 1 ≤ 2) (l.trans (Table.lt v).le),
      mv_slide c v l (by decide)]
    exact a.rel.mpr v
  have fromR : Maps 2 1 (R5Series.board ruler) (code s) (R5Series.board ruler).n := by
    intro g i j l _ v
    apply a.rel.mp
    rw [mv_unshift (by decide : 1 ≤ 2) l,mv_unshift (by decide : 1 ≤ 2) (l.trans (Table.lt v).le),
      mv_slide_rev b v l (by decide)]
    exact v
  have s' : h.map (mv 1 2) = h.map (push 1 1) := mv_slide c p.bit (by decide) (by decide)
  have t' : (h.map (push 1 1)).map (mv 2 1) = h := by
    rw [Addr.map_map]
    apply Eq.trans _ (Addr.map_id h)
    apply c.mapEq _ _ (by decide : 1 ≤ 4) p.bit
    · intro i _;simp [mv,push,i]
    intro i l
    simp only [Function.comp_apply,push_right l,id_eq];unfold mv;split <;> omega
  apply shifted (b.next q (by decide) _) (c.next p (by decide) _) (by rw [term_n,term_n,border,border];omega)
  · have f := Maps.child b fromR q (by decide)
    rw [t'] at f;exact f p n
  have f := Maps.child c toR p (by decide)
  rw [s'] at f;exact f q n

theorem headR : (R5Series.board ruler).take 2 = base 2 := by
  rw [R5Series.board,←code_take]
  exact congrArg code (Subtype.ext (show ruler.val.val.take 2 = _ by rw [word];rfl))

theorem calibration (n : ℕ) : rho (child ruler n) = OmegaY.PTO.b 2 * OneY.Normalization.rank (row n) := by
  obtain ⟨s,u,m,_,e⟩ := R5ZSelfRank.strong
  have a := omitOne u
  obtain ⟨_,p,q⟩ := peaks a
  have c := m.toThin.attached
  have z : code (next s n) = term p n := (result_of_tiles (by rw [len,u];rfl) p (tiles p n)
    (by rw [size_out];omega)).symm
  have y : wt 0 (base 2) = OmegaY.PTO.b 2 := core _
  rw [←core,native ruler widthR q,wt_power (cross_zero _ _) (by decide : 0 < 2)
    (rulerAtt.next q (by decide) _),term_cut q n (by decide),headR,y,weight a c p q,←rowRank n u e,
    ←code_rank,z,R5Z.Letter.root_power (by rw [term_n,border];omega) (c.next p (by decide) _)]
end R5ZSelfPeak
