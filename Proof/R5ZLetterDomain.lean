import R5ZLetterEpsilon

/-! 原生表上强词的双向刻画。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Z.Failure (Local)
variable {s : Expr} {A : Table} {x : ℕ}

structure Domain (A : Table) : Prop where
  ordered : A.Ordered
  wide : 2 < A.n
  attached : Attached A 0 1
  upper : Upper A
  valid : Local A 1

theorem Domain.link (v : Domain A) : A G 0 1 :=
  (v.attached le_rfl Nat.one_pos le_rfl (by have := v.wide; omega)).mpr ⟨rfl,rfl⟩

theorem Domain.cross (v : Domain A) : Cross A 1 1 :=
  fun ⦃_ _ _⦄ t k z => ⟨((v.attached (Nat.zero_le _) t k (bound z)).mp z).1,Nat.one_pos⟩

theorem Domain.weight (v : Domain A) : A.rho = wt 1 A :=
  (root_power (by have := v.wide;omega) v.attached).trans
    (upper_fixed v.wide v.cross v.link v.upper)

theorem positive_last {i : ℕ} {g : Addr} (w : len s = x+1) (z : (code s) g i x) :
    ∃ n, s.val = s.val.take x ++ [n+2] := by
  obtain ⟨_,_,p⟩ := (split_last _ _).resolve_left (fun b => b z)
  obtain ⟨_,m,_,_,e⟩ := R5Global.last_peak w p
  exact ⟨m,e⟩

theorem active_last (w : len s = x+1) (z : (code s) G 1 x) (c : Cross (code s) 1 1) :
    ∃ n, s.val = s.val.take x ++ [n+3] := by
  obtain ⟨g,a,p⟩ := (split_last _ _).resolve_left (fun b => b z)
  have l := c.active p le_rfl z
  have t := (p.left_iff (by omega : 0 < a)).mpr
    (show (code s) G 0 a by
      have g' : (code s) G 0 x := root z
      exact (branch p.bit (by omega : 0 < a) (minG p.bit)).mp g')
  obtain ⟨u,m,e,r,y⟩ := R5Global.last_peak w p
  have b : len u = x+1 := by rw [← code_n,← e,p.down_n]
  rw [e] at t
  obtain ⟨n,f⟩ := positive_last b t
  have eq := congrArg List.getLast? (r.symm.trans f)
  simp at eq
  exact ⟨n,by rw [eq] at y;exact y⟩

theorem high_last (w : len s = x+1) (b : 1 < x) (v : (code s) G 0 1)
    (c : Cross (code s) 1 1) (u : Upper (code s)) : ∃ n, s.val = s.val.take x ++ [n+4] := by
  have z := one_link u v b (by rw [code_n,w];omega)
  obtain ⟨g,a,p⟩ := (split_last _ _).resolve_left (fun e => e z)
  have l := c.active p le_rfl z
  have t := one_down u v p l
  have k : Cross p.down 1 1 := by
    intro h i j y f r
    have m := bound r
    rw [p.down_n] at m
    rcases (Nat.le_of_lt_succ m).eq_or_lt with rfl|q
    · exact c y l ((p.left_iff (y.trans_le l)).mp r)
    exact c y f ((p.down_same q).mp r)
  obtain ⟨t',m,e,r,y⟩ := R5Global.last_peak w p
  have a' : len t' = x+1 := by rw [← code_n,← e,p.down_n]
  rw [e] at t k
  obtain ⟨n,f⟩ := active_last a' t k
  have eq := congrArg List.getLast? (r.symm.trans f)
  simp at eq
  exact ⟨n,by rw [eq] at y;exact y⟩

theorem Domain.strong (u : Domain (code s)) : Strong s := by
  have w := u.wide
  rw [code_n] at w
  have b : s.val.take 2 = [1,2] := by
    let t := Dynamics.take s 2
    have f : len t = 1+1 := List.length_take.trans (min_eq_left w.le)
    have z : (code t).Peak 1 G 0 := by
      unfold t;rw [code_take]
      refine ⟨take_bit.mpr ⟨by decide,u.link⟩,?_⟩
      intro g i t
      have q := lt t
      have y := (take_bit.mp t).2
      obtain ⟨rfl,rfl⟩ := (u.attached (Nat.zero_le _) q le_rfl (bound y)).mp y
      exact ⟨le_rfl,fun _ => le_rfl⟩
    change t.val = _
    rw [peak_value f z]
    have f' : len (Dynamics.take t 1) = 1 := List.length_take.trans (min_eq_left (show 1 ≤ len t by omega))
    rw [show t.val.take 1 = [1] from single_word f']
    rfl
  have e : s.val = 1 :: 2 :: s.val.drop 2 := by
    simpa only [b,List.cons_append,List.nil_append] using (List.take_append_drop 2 s.val).symm
  have high (i : ℕ) (r : 2 ≤ i) (k : i < len s) : 4 ≤ s.val[i] := by
    let t := Dynamics.take s (i+1)
    have f : len t = i+1 := List.length_take.trans (min_eq_left k)
    have a : (code t) G 0 1 ∧ Cross (code t) 1 1 ∧ Upper (code t) := by
      unfold t;rw [code_take]
      refine ⟨take_bit.mpr ⟨by omega,u.link⟩,u.cross.take _,?_⟩
      intro j q v
      rw [take_n] at v
      obtain ⟨g,m,l,y,o⟩ := u.upper q (lt_min_iff.mp v).2
      exact ⟨g,m,take_bit.mpr ⟨(lt_min_iff.mp v).1,l⟩,y,o⟩
    obtain ⟨n,d⟩ := high_last f r a.1 a.2.1 a.2.2
    change s.val.take (i+1) = (s.val.take (i+1)).take i ++ [n+4] at d
    rw [List.take_take,min_eq_left (Nat.le_succ i),List.take_succ_eq_append_getElem k] at d
    rw [(List.cons.inj (List.append_cancel_left d)).1];omega
  refine ⟨⟨⟨_,e⟩,?_⟩,w,fun ⦃i⦄ => high i⟩
  rw [e,List.tail_cons,List.mem_cons]
  rintro (h|h)
  · contradiction
  obtain ⟨i,f,k⟩ := List.getElem_of_mem h
  rw [List.getElem_drop] at k
  have := high (2+i) (by omega) (by rw [List.length_drop] at f;unfold len;omega)
  omega

theorem domain_iff : Domain (code s) ↔ Strong s ∧ Relative s :=
  ⟨fun v => ⟨v.strong,v.valid⟩,fun ⟨u,v⟩ =>
    ⟨code_order _,by rw [code_n];exact u.wide,u.attached,u.upper,v⟩⟩
end R5Z.Letter
