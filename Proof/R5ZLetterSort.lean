import R5ZLetterLevel

/-! 由较早 4 的原生返回证明较晚后缀较小，故块列非增。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t : Expr} {j m : ℕ} {d e : Word} {w v : Blocks}

theorem ins_less (p : (code t).Ins (code s) 2 m) (l : 0 < m)
    (q : Failure.Local (code s) 2) (b : Same (code t) (code s) 3) : Dynamics.Lex t s := by
  have r := p.width
  rw [code_n,code_n] at r
  rcases first_difference (code t) (code s) (len t) with a|⟨i,y,h,c⟩
  · exact prefix_strict (word_prefix a (by omega)) (by change len t < len s;omega)
  rcases c with c|c
  · exact short_lex y (by omega) h c
  have z : 2 < i := lt_of_not_ge fun e => c.2 (b.symm.match_col (Nat.lt_succ_of_le e) _)
  obtain ⟨B,f,g⟩ := Ins.build (Same.refl (code s) 2) (d:=m)
      (by have := p.size;rw [p.width];omega) (by rw [code_n];omega)
  have u := f.cmp p g h.symm z.le
  exact (q le_rfl ⟨l,z,B,f.restricts _,u,Slide.strict_lt (f.restricts _) (p.restricts _) z u c⟩).elim

theorem two_cuts (u : Strong s) (q : Relative s) (l : 0 < m)
    (y : 2+j+m < len s) (p : s.val[2+j]'(by change 2+j < len s;omega) = 4) (b : s.val[2+j+m] = 4) :
    Earlier (s.val.drop (2+j+m)) (s.val.drop (2+j)) := by
  have a : 2+j < len s := by omega
  obtain ⟨t,k,h,c⟩ := four_suffix u q j a p
  have r := k.width
  rw [code_n,code_n] at r
  have g : (code t).Free 2 m := by
    have z := four_free u (j+m) (by omega) (by simpa only [Nat.add_assoc] using b)
    intro h i a t w l v
    have e := k.rel.mpr v
    rw [push_right t,push_right (by omega : 2 ≤ a)] at e
    exact z (by omega : 2 ≤ i+j) (by omega) (by omega) e
  obtain ⟨B,n⟩ := g.omit (by rw [code_n];omega)
  obtain ⟨v,rfl⟩ := (n.ordered (code_order _)).represent
  have vt : v.val.take 2 = [1,2] := by
    have e := take_eq (n.same.symm.trans (k.same.symm.trans u.pre)) n.size (base_size 0)
    rw [←code_take] at e
    exact congrArg Subtype.val (code_injective e)
  have vv : v.val = 1 :: 2 :: s.val.drop (2+j+m) := by
    have e := ins_digits n
    rw [h,show 2+m=m+1+1 by omega,List.drop_succ_cons,List.drop_succ_cons,List.drop_drop] at e
    exact (List.take_append_drop 2 v.val).symm.trans (by rw [vt,←e];rfl)
  have eq := ins_less n l c (by
    apply code_front (front:=[1,2,4]) (tail:=s.val.drop (2+j+m+1)) (tail':=s.val.drop (2+j+1))
    · rw [vv,List.drop_eq_getElem_cons y,b];rfl
    rw [h,List.drop_eq_getElem_cons a,p];rfl)
  change Earlier v.val t.val at eq
  rw [vv,h] at eq;exact List.lex_cons_iff.mp (List.lex_cons_iff.mp eq)

def Sorted (w : Blocks) := w.Pairwise (fun a b => ¬Earlier a b)

theorem suffix_sorted (u : Strong s) (q : Relative s) (k : Pieces w)
    (m : s.val.drop (2+j) = w.flatten) : Sorted w := by
  induction w generalizing j with
  | nil => exact .nil
  | cons d w ih =>
    obtain ⟨b,rfl,_⟩ := k.head
    rw [List.flatten_cons] at m
    refine List.pairwise_cons.mpr ⟨?_,ih k.tail (j:=j+(4::b).length) ?_⟩
    · intro e h
      obtain ⟨r,v,rfl⟩ := List.append_of_mem h
      obtain ⟨a,rfl,_⟩ := k.tail _ h
      let n := (4::b).length + r.flatten.length
      have z : s.val.drop (2+j+n) = (4::a) ++ v.flatten := by
        rw [←List.drop_drop,m,List.flatten_append,←List.append_assoc]
        unfold n;rw [←List.length_append,List.drop_left];rfl
      have y : 2+j+n < len s := by
        have t := congrArg List.length z
        simp only [List.length_drop,List.length_append,List.length_cons] at t;unfold len;omega
      have c : 2+j < len s := by omega
      have x := two_cuts u q (m:=n) (by unfold n;simp) y
        (by rw [List.drop_eq_getElem_cons c] at m;exact (List.cons.inj m).1)
        (by rw [List.drop_eq_getElem_cons y] at z;exact (List.cons.inj z).1)
      rw [z,m] at x
      intro l
      exact Std.Asymm.asymm _ _ x (List.lex_cons_iff.mpr
        (append_strict k.tail (by obtain ⟨_,r,l⟩ := k.tail _ h;cases r;exact l) (List.lex_cons_iff.mp l) _))
    rw [←Nat.add_assoc,←List.drop_drop,m,List.drop_left]

theorem chunks_sorted (u : Strong s) (q : Relative s) : Sorted (chunks s) := by
  obtain ⟨_,p,z,_⟩ := decompose u
  obtain ⟨h,a,_⟩ := header u
  have j : (headWord s).val.length = 2+h.length := by rw [a];simp;omega
  exact suffix_sorted u q p (j:=h.length) (by rw [←j,z,List.drop_left])

theorem addCap_sorted (d : Word) (k : Sorted w) : Sorted (addCap d w) := by
  cases w with
  | nil => exact .cons (by simp) .nil
  | cons i w =>
    rw [addCap];split
    · exact k
    next h =>
      refine List.pairwise_cons.mpr ⟨?_,k⟩
      intro e t l
      rcases List.mem_cons.mp t with rfl|t
      · exact h l
      have g := (List.pairwise_cons.mp k).1 _ t
      by_cases m : Earlier i d
      · exact g (earlier_trans m l)
      obtain rfl := Std.Trichotomous.trichotomous _ _ h m
      exact g l

theorem letters_sorted (u : Strong s) (q : Relative s) (f : Letters s w) : Sorted w := by
  unfold Letters at f
  split at f
  · rw [f];exact chunks_sorted u q
  obtain ⟨_,_,rfl⟩ := f
  exact addCap_sorted _ (chunks_sorted u q)

theorem encode_sorted (e : Epsilon s) (p : Encode s w) : Sorted w := by
  obtain ⟨_,h,g⟩ := p
  obtain ⟨u,q,_⟩ := (strong_iff e).mp h
  exact letters_sorted u q g
end R5Z.Letter
