import R5SeriesFigure

/-! 后缀中任意一个位置都可截为末点。若第二个父号指向 J 或其后的列，按任意下标展开后仍为同一类。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Series.Figure
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open Grid (Stamp dbl Trace splice len_splice Roll)
open TBMSY.BTBMS.NER (bump)
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {cs ys : List TBMS.Native.Column} {j k n K r m d : ℕ} {x : Cut}

theorem Public.shift (a : Public r) (l : 2 ≤ m) : Public (bump m d r) := by
  unfold Public bump at *;split <;> omega

theorem Shape.append (s : Shape K (A.take (cs.length+2)) cs) (w : A.n = cs.length+2+1)
    (c : Cross A 2 1) (a : Attached A 0 2) (q : Stamp A (cs.length+2) (r+2) (m+2))
    (u : Public r) (v : Public m) : Shape K A (cs ++ [dbl r m]) := by
  have t := s.wide
  have g := s.beginY
  rw [take_take _ (by omega)] at g
  refine ⟨by rw [List.length_append];omega,by rw [List.length_append];simp [w],g,
    by rw [List.take_append_of_le_length t,s.beginB],c,a,?_⟩
  intro i l h;rw [List.length_append,List.length_singleton] at h
  rcases (show i ≤ cs.length by omega).eq_or_lt with rfl|b
  · exact ⟨_,_,q,u,v,by rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl⟩
  exact (s.atCol l b).change (take_same _ _ (by omega : i+2 < cs.length+2)) (List.getElem?_append_left b)

theorem Shape.splice (s : Shape K A cs) (t : Shape K (B.take (ys.length+2)) ys)
    (l : 2 ≤ m) (h : m < cs.length) (w : ys.length = m+d+1)
    (b : Roll A B (m+2) d) (c : Cross B 2 1) (a : Attached B 0 2) :
    Shape K B (Grid.splice ys cs m d) := by
  have z := t.wide
  have v := t.beginY
  rw [take_take _ (by omega)] at v
  have e := len_splice h w
  refine ⟨by rw [e];omega,by rw [b.length,s.len,e];omega,v,?_,c,a,?_⟩
  · rw [Grid.splice,List.take_append_of_le_length z,t.beginB]
  intro i g y
  rcases lt_or_ge i ys.length with o|o
  · exact (t.atCol g o).change (take_same _ _ (by omega : i+2 < ys.length+2))
      (List.getElem?_append_left o)
  rw [e] at y
  obtain ⟨r,m',q,u,v,f⟩ := s.atCol (j:=i-d) (by omega) (by omega)
  have k := b.stamp (by omega : m+2 < i-d+2) c q
  have p (j : ℕ) : push (m+2) d (j+2) = bump m d j+2 := by
    unfold push bump;split_ifs <;> omega
  rw [p,p,show i-d+2+d=i+2 by omega] at k
  refine ⟨_,_,k,u.shift l,v.shift l,?_⟩
  rw [Grid.splice,List.getElem?_append_right o,List.getElem?_map,List.getElem?_drop,
    show m+1+(i-ys.length)=i-d by omega,f,Option.map_some,Grid.new_dbl]

theorem Shape.step (s : Shape K A (cs ++ [dbl r m])) (l : 2 ≤ m)
    (q : Stamp A (cs.length+2) (r+2) (m+2)) (u : Public r)
    (e : (code x).columns = cs ++ [dbl r m]) (n : ℕ) :
    Shape K (term q.peak n) (code (child x n)).columns := by
  have o := lt q.high
  have w : 3 ≤ cs.length := by omega
  have z := s.take w
  rw [List.take_left] at z
  obtain ⟨i,b,t,_,v,f⟩ := z.atCol l (by omega)
  have w' := lt t.high
  have h := Grid.dbl_repetition e f (by omega)
  have a := q.reduce (t.same (take_same _ _ (by omega : m+2 < cs.length+2)))
  have r0 : 2 < m+2 := by omega
  induction n with
  | zero => rw [h.1,term_zero];exact z
  | succ n ih =>
    let B := term q.peak (n+1)
    have c := s.cross.next q.peak r0.le (n+1)
    have y := s.attached.next q.peak r0.le (n+1)
    have b0 := Grid.roll q.peak r0 n
    rw [show cs.length+2-(m+2)=cs.length-m by omega] at b0
    rw [h.2]
    apply ih.splice _ l _ _ b0 c y
    · rw [List.length_append,List.length_singleton]
      have uw : cs.length+2 < border (cs.length+2) (m+2) (n+1) := by
        rw [border,Nat.succ_mul];omega
      refine Shape.append ?_ (by rw [take_n,term_n];omega) (c.take _) (y.take _) ?_ u v
      · rw [take_take _ (by omega),term_cut _ _ le_rfl];exact z
      exact a.same (fun {_ _} => (((tiles q.peak _).start (Nat.lt_succ_self _)).symm.trans
        ((take_same _ _).symm uw)).trans ((take_same _ _).symm (by omega)))
    · have b := ih.len;rw [term_n,border] at b;omega
    rw [List.length_append,List.length_singleton];omega

end
end R5Series.Figure
