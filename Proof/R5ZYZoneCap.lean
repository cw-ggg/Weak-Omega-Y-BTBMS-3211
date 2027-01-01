import R5ZYZoneClip
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

theorem cap_le_min (f : Minimum t s) (y : t.val = 1 :: 2 :: w) (d₀ : Double w)
    (v₀ : u.val <+: s.val) (k : AllHigh u) (p : Letter.Cap u c) : c ≤ w := by
  obtain ⟨r,x,h,rfl⟩ := p
  have input := input_raw y d₀
  have e := (code_n _).symm.trans h.left
  have q := (code_n _).symm.trans h.width
  have l := h.cut
  obtain ⟨n,z,g,m⟩ := f.1
  have eq := f.pre g m
  have width := g.width
  have w₀ : x+1 ≤ len s := e.ge.trans v₀.length_le
  have su : Same (code u) (code s) (x+1) := by
    obtain ⟨_,a⟩ := v₀
    rw [←e];exact code_front (tail:=[]) (List.append_nil _).symm a.symm
  have rt : Same (code r) (code t) 3 := by
    apply code_front (front:=[1,2,4]) (tail:=r.val.drop 3) (tail':=t.val.drop 3)
    · exact (List.take_append_drop 3 _).symm.trans (by rw [(h.anchor k).first])
    exact (List.take_append_drop 3 _).symm.trans (by rw [input.first])
  have st := (g.slide.restrict w₀).source su
  have same : Same (code r) (code z) (x+1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
    have v := (h.division (code_order _) (k.tall h.cut (by omega))).slide
    exact slide_same v (st.restrict (by omega)) (by omega) (rt.trans g.start.symm)
  have pre := same.trans (eq.restrict w₀)
  have a : r.val.take 2 = [1,2] := by simpa [List.take_take] using congrArg (List.take 2) (h.anchor k).first
  by_contra! bad
  have tr : t.val < r.val := by
    rw [y,←List.take_append_drop 2 r.val,a]
    exact List.Lex.cons (List.Lex.cons bad)
  have lt₀ : (code t).Short (x+1) (code r) (x+1) (x+1) := by
    rcases pre.tri with b|b|b
    · exact (tr.asymm (show r.val < t.val from short_lex (by omega) (by omega) pre b)).elim
    · exact (tr.not_ge (pre_le (word_prefix (by rw [q];exact pre.column b) (by omega)))).elim
    exact b
  obtain ⟨_,_,_,_,a,b,c⟩ := h.lower
  have k₀ := b.no_between pre.symm (code_order _) lt₀
  have smaller := Slide.strict_lt c st l (b.down_same.trans same) a.lt_down
  have tz := k₀.trans_earlier smaller
  rcases w₀.eq_or_lt with j|j
  · obtain rfl : u = s := Subtype.ext (v₀.eq_of_length (e.trans j))
    have t₀ : Window u t z x := ⟨k.toStrong,input.strong,e,by omega,by omega,st,pre.symm.trans same |>.symm,f,tz,input.first⟩
    have aa := k.strict l (by omega : x < len u)
    rw [←val_num] at aa
    obtain ⟨v,_,d,_,_⟩ := Figure.Affine.reduce q b
    exact (t₀.pred aa a c (by rw [←d];exact code_order _) b.down_n (b.down_same.trans pre)).not_ge k₀
  exact tz.2 (eq.symm.match_col j _)

end R5ZYZone
