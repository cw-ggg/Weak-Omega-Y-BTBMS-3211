import R5SeriesFigureRaw

/-! 一步的宽度与退父公式。由此可给出逐列译码的有限步数界。 -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace R5Series.Figure
open OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr next_prefix)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open Grid (Stamp dbl)
noncomputable section
variable {K n i j r m l : ℕ} {p q : Data}

structure Released (K : ℕ) (p : Data) (j n : ℕ) : Prop where
  good : Good K (next p n)
  len : width (next p n) = j + n*(j-top p j)
  pre : cut (next p n) j = cut p j
  prior : 0 < n → top (next p n) j < top p j

theorem Good.release (g : Good K p) (w : width p = j+1) (l : 3 ≤ j) (a : 0 < top p j) (n : ℕ) :
    Released K p j n := by
  obtain ⟨y,x,rfl,t⟩ := g
  change (code x).columns.length = j+1 at w
  obtain ⟨r,m,u,b,h,e⟩ := t.atCol (j:=j) (by omega) (by omega)
  have z : top (raw y x) j = m := top_dbl e
  rw [z] at a
  have v := h.resolve_left a.ne'
  have q := lt u.high
  let cs := (code x).columns.take j
  have size : cs.length = j := by unfold cs;rw [List.length_take];omega
  have eq : (code x).columns = cs ++ [dbl r m] := by
    have k := List.take_succ_eq_append_getElem (l:=(code x).columns) (i:=j) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at e
    rw [← w,List.take_length,Option.some.inj e] at k;exact k
  have t0 : Shape K (board y) (cs ++ [dbl r m]) := by rw [← eq];exact t
  have hh : Stamp (board y) (cs.length+2) (r+2) (m+2) := by rw [size];exact u
  have y0 : (board y).n = cs.length+2+1 := by rw [t.len,w,size]
  have t1 := t0.step v hh b eq n
  have good : Good K (next (raw y x) n) := by
    rw [raw_next]
    exact ⟨_,_,rfl,by rw [native _ y0 hh.peak];exact t1⟩
  obtain ⟨k,o,s,_,_,f⟩ := t.atCol v (by omega)
  have h1 := lt s.high
  have g0 : cs[m]? = some (dbl k o) := by
    unfold cs;rw [List.getElem?_take_of_lt (by omega),f]
  have step := Grid.dbl_repetition eq g0 (by omega)
  have q0 : Good K (raw y x) := ⟨_,_,rfl,t⟩
  refine ⟨good,?_,?_,?_⟩
  · rw [raw_next,z]
    change (code (child x _)).columns.length = _
    have e0 := t1.len
    rw [term_n,border,size,show j+2-(m+2)=j-m by omega] at e0;omega
  · apply (good.pre l).of_cols (q0.pre l)
    rw [cols_cut,cols_cut,raw_next]
    change (code (child x n)).columns.take j = cs
    cases n with
    | zero => rw [step.1,List.take_of_length_le size.le]
    | succ n => rw [step.2,Grid.splice,List.take_append_of_le_length (by simp [size]),
        List.take_append_of_le_length size.ge,List.take_of_length_le size.le]
  intro d
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero d.ne'
  rw [raw_next,z]
  have e0 : (cols (raw (OmegaY.PTO.child y (n+1)) (child x (n+1))))[j]? = some (dbl r o) := by
    change (code (child x (n+1))).columns[j]? = _
    rw [step.2,Grid.splice,List.getElem?_append_left (by simp [size]),
      List.getElem?_append_right size.le,size,Nat.sub_self];rfl
  rw [top_dbl (p:=raw _ _) e0];omega

theorem Good.next_prefix (g : Good K p) {a b : ℕ} (l : a ≤ b) : (next p a).1 <+: (next p b).1 := by
  obtain ⟨y,x,rfl,_⟩ := g
  rw [raw_next,raw_next];exact OmegaY.Expansion.Dynamics.next_prefix _ l

theorem Good.next_cut (g : Good K p) {a b : ℕ} (ga : Good K (next p a)) (gb : Good K (next p b))
    (l : 3 ≤ n) (wa : n ≤ width (next p a)) (wb : n ≤ width (next p b)) :
    cut (next p a) n = cut (next p b) n := by
  wlog h : a ≤ b generalizing a b
  · exact (this gb ga wb wa (le_of_not_ge h)).symm
  apply (ga.pre l).of_word (gb.pre l)
  obtain ⟨s,e⟩ := g.next_prefix h
  change (next p a).1.take (n+2) = (next p b).1.take (n+2)
  rw [← e,List.take_append_of_le_length (by rw [ga.len];omega)]

theorem Released.long (s : Released K p j n) (d : top p j < j) : j+n ≤ width (next p n) := by
  rw [s.len];exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _

theorem Good.cut_release (g : Good K p) (h : 3 ≤ i) (l : i < width p) (a : 0 < top p i) (n : ℕ) :
    Released K (cut p (i+1)) i n := by
  apply (g.pre (by omega : 3 ≤ i+1)).release (by rw [width_cut];omega) h
  rw [top_cut p (Nat.lt_succ_self i)];exact a

end
end R5Series.Figure
