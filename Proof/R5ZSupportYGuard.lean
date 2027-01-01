import R5ZLetterUnpack
import R5ZThinPredict

/-! 每个实际字母内从 1 发出的全部预报。帽的最后一列允许向下修正。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
variable {A B C X : Table} {s t r : Expr} {j i m L x : ℕ} {d : Word}

def Safe (A B : Table) (L : ℕ) := ∀ ⦃i⦄, 1 < i → ∀ ⦃X⦄, A.Slide X 1 L (i+1) →
  Same X B (i+L) → ¬ X.Short (i+L) B (i+L) (i+L)

theorem safe_insert (p : B.Ins A 2 m) (v : Failure.Local A 1) (y : B G 0 1)
    (b : 0 < L) : Safe A B L := by
  intro i l X k a d
  obtain ⟨C,f,e⟩ := Ins.build ((p.same.trans (a.symm.restrict (by omega))) : Same A X 2)
    (d:=m) (by have := p.size;have := p.width;omega) (by have := bound ((a (by omega : 1 < i+L)).mpr y);omega)
  have eq := f.cmp p e a (by omega)
  have z := Slide.strict_lt (f.restricts _) (p.restricts _) (by omega : 2 < i+L) eq d
  have join := k.join (f.restricts (i+L+1)) (by intro i w;unfold push;split <;> omega)
  have h : push 2 m ∘ push 1 L = push 1 (L+m) := by
    funext i;simp only [Function.comp_apply,push];split_ifs <;> omega
  rw [h] at join
  rw [Nat.add_assoc] at eq z
  exact v le_rfl ⟨by omega,l,C,join,eq,z⟩

theorem safe_slide (v : Failure.Local A 1) (t : A.Slide B 1 1 (j+1))
    (l : 1 < i) (e : i+L = j) (k : A.Slide X 1 (L+1) (i+1)) (a : Same X B (j+1)) :
    ¬ X.Short (j+1) B (j+1) (j+1) := by
  subst j
  rcases Nat.eq_zero_or_pos L with rfl|b
  · exact fun z => z.2 ((slide_same k t l.le (a.restrict (by omega))).match_col (Nat.lt_succ_self _) _)
  have g : Span A X (push 1 1 ∘ push 1 L) (i+1) := by
    rw [shift_pair le_rfl (Nat.le_add_right _ _)];exact k
  have m : Span A B (push 1 1 ∘ push 1 L) i := by
    apply (g.restrict (Nat.le_succ _)).target a
    intro y h;exact (g.strict h).trans_eq (by simp [push];split_ifs <;> omega)
  have u := t.cancel_right m (by intro y h;unfold push;split <;> omega)
  obtain ⟨C,f⟩ := move_last u l
  have r : Span C X (push 1 1) (push 1 L i) := by
    rw [push_right l.le]
    apply ((t.restrict (Nat.le_succ _)).source f.pre).target a.symm
    intro y h;unfold push;split <;> omega
  have y := f.slide.cancel_point g r (Single.push l L)
    (by rw [push_right l.le];exact Single.push (by omega) 1)
  rw [push_right l.le] at y
  exact fun z => v le_rfl ⟨b,l,C,f.slide,f.pre,(Slide.reflect_lt y t (by omega) a z).2⟩

theorem safe_cap (h : AllHigh s) (q : Relative s) (p : Split (code s) (code t) 1 second x)
    (b : 0 < L) : Safe (code s) (code t) L := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
  intro i l X k a z
  obtain ⟨_,_,_,w,_⟩ := z.witness
  have e := bound w
  rw [p.width] at e
  obtain ⟨Y,m,u,f⟩ := p.upper_at (code_order _) (h.tall p.cut (by rw [←code_n,p.left];omega)) (by omega : i+n ≤ x)
  exact safe_slide q m l rfl k (a.trans u.symm) (z.trans_dom f)

structure Witness (s t : Expr) (d : Word) : Prop where
  strong : Strong s
  raw : t.val = 1 :: 2 :: d
  block : Double d
  wide : d.length + 1 ≤ len s
  safe : ∀ L, 0 < L → Safe (code s) (code t) L

theorem cap_witness (h : AllHigh s) (q : Relative s) (c : Cap s d) : ∃ t, Witness s t d := by
  obtain ⟨u,z,_⟩ := cap_spec h q c
  obtain ⟨t,x,p,rfl⟩ := c
  have m : t.val.take 2 = [1,2] := by simpa [List.take_take] using congrArg (List.take 2) (p.anchor h).first
  exact ⟨_,h.toStrong,(List.take_append_drop 2 t.val).symm.trans (by rw [m];rfl),u,z.le,fun _ => safe_cap h q p⟩

theorem raw_witness (h : Strong s) (q : Relative s) (c : Double d) (e : s.val = r.val ++ d)
    (l : 2 ≤ len r) : ∃ t, Witness s t d := by
  have b : 2+(len r-2) = len r := by omega
  have z : s.val.drop (2+(len r-2)) = d := by rw [b,e];exact List.drop_left
  have w : 2+(len r-2) < len s := by
    obtain ⟨v,rfl,_⟩ := c;rw [b];unfold len;rw [e];simp
  have y : s.val[2+(len r-2)] = 4 := by
    obtain ⟨v,rfl,_⟩ := c;rw [List.drop_eq_getElem_cons w] at z;exact (List.cons.inj z).1
  obtain ⟨t,p,f,_⟩ := four_suffix h q _ w y
  rw [z] at f
  exact ⟨_,h,f,c,by unfold len at *;rw [e,List.length_append];omega,fun _ => safe_insert p q
    ((p.same (by decide : 1 < 2)).mp ((h.pre (by decide : 1 < 2)).mpr (base_peak 0).bit))⟩
end R5Z.Letter.SupportY
