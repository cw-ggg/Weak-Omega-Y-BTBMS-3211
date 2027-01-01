import R5ZYZoneMaximum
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

def keep (w : Word) (bs : Blocks) := bs.takeWhile (w ≤ ·)

theorem keep_cut (w : Word) (bs : Blocks) : above w (keep w bs) = above w bs := by
  induction bs with
  | nil => rfl
  | cons c bs ih =>
    unfold above keep at *
    rcases lt_trichotomy w c with h|rfl|h
    · simp [h,h.le,ih]
    · simp
    simp [h.not_ge,h.not_gt]

theorem cap_cut (w c : Word) (bs : Blocks) :
    above w (addCap c (keep w bs)) = above w (addCap c bs) := by
  cases bs with
  | nil => rfl
  | cons z bs =>
    by_cases h : w ≤ z
    · have e : keep w (z :: bs) = z :: keep w bs := by simp [keep,h]
      rw [e,addCap,addCap]
      split
      · rw [←e,keep_cut]
      have f := keep_cut w (z :: bs)
      rw [e] at f
      unfold above at *;simp only [List.takeWhile_cons (a:=c),f]
    have k : keep w (z :: bs) = [] := by simp [keep,h]
    rw [k,addCap,addCap]
    have a := lt_of_not_ge h
    split
    next b =>
      have r : c < w := lt_trans b a
      simp [above,a.not_gt,r.not_gt]
    by_cases l : w < c <;> simp [above,a.not_gt,l]

theorem trim_blocks (p : Pieces bs) (w : Word) : Trimming w bs.flatten (keep w bs).flatten := by
  induction bs with
  | nil => exact .done
  | cons z bs ih =>
    obtain ⟨l,rfl,h⟩ := p.head
    have g : ∀ i ∈ l, decide (4 < i) = true := by simpa using h
    have k : bs.flatten = [] ∨ ∃ y b, bs.flatten = y :: b ∧ y ≤ 4 :=
      p.tail.first.imp_right (fun ⟨_,f⟩ => ⟨_,_,f,le_rfl⟩)
    obtain ⟨a,b⟩ := split_tail (h:=l) k
    have a' : l.takeWhile (· > 4) = l := by simpa using List.takeWhile_append_of_pos (l₂:=[]) g
    have b' : l.dropWhile (· > 4) = [] := by simpa using List.dropWhile_append_of_pos (l₂:=[]) g
    rw [a'] at a;rw [b',List.nil_append] at b
    rw [List.flatten_cons,List.cons_append]
    by_cases r : w ≤ 4 :: l
    · rw [show keep w ((4::l) :: bs) = (4::l) :: keep w bs by simp [keep,r],List.flatten_cons]
      have t := Trimming.keep (x:=4) (t:=l ++ bs.flatten) (d:=w)
        (by rw [a];exact r.not_gt) (z:=(keep w bs).flatten) (by rw [b];exact ih p.tail)
      rwa [a] at t
    rw [show keep w ((4::l) :: bs) = [] by simp [keep,r]]
    exact .stop (by rw [a];exact lt_of_not_ge r)

theorem trim_high (p : Pieces bs) (d₀ : Double w) (k : OverFour l) :
    Trimming w (l ++ bs.flatten) (l ++ (keep w bs).flatten) := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    cases l with
    | nil => exact trim_blocks p w
    | cons i l =>
      have a := k _ List.mem_cons_self
      have b : bs.flatten = [] ∨ ∃ y b, bs.flatten = y :: b ∧ y ≤ i :=
        p.first.imp_right (fun ⟨_,f⟩ => ⟨_,_,f,a.le⟩)
      obtain ⟨x,y⟩ := split_tail (h:=l) b
      have t := ih (l.dropWhile (· > i)) (Nat.lt_succ_of_le (remaining i l))
        (fun _ u => k _ (List.mem_cons_of_mem _ (List.dropWhile_subset _ u)))
      rw [←y] at t
      obtain ⟨_,rfl,_⟩ := d₀
      have q := Trimming.keep (x:=i) (not_lt_of_gt (List.Lex.rel a)) t
      rwa [x,List.cons_append,←List.append_assoc,List.takeWhile_append_dropWhile] at q

theorem clipped (d₀ : Double w) (h : Strong s) (eq : t.val = finish w s.val) :
    t.val = (headWord s).val ++ (keep w (chunks s)).flatten ∧ t.val <+: s.val := by
  obtain ⟨_,p,f,_⟩ := decompose h
  obtain ⟨x,k,r⟩ := header h
  rw [k] at f
  have e : s.val.drop 2 = x ++ (chunks s).flatten := by rw [f];rfl
  have a : (x ++ (chunks s).flatten).length ≤ s.val.length := by rw [← e,List.length_drop];omega
  have b := (trim_iff a).mp (trim_high p d₀ r)
  rw [k,eq,SupportY.finish,e,←b]
  refine ⟨rfl,?_⟩
  obtain ⟨v,g⟩ := List.takeWhile_prefix (l:=chunks s) (w ≤ ·)
  refine ⟨v.flatten,?_⟩
  conv => rhs;rw [f,←g,List.flatten_append]
  simp only [keep,List.nil_append,List.cons_append,List.append_assoc]

theorem prefix_relative (q : Relative s) (a : t.val <+: s.val) : Relative t := by
  have y : t = Dynamics.take s (len t) := Subtype.ext (List.prefix_iff_eq_take.mp a)
  unfold Relative;rw [y,code_take];exact trim q _

theorem keep_parts (d₀ : Double w) (h : Strong s) (e : t.val = SupportY.finish w s.val) :
    headWord t = headWord s ∧ chunks t = keep w (chunks s) := by
  obtain ⟨f,_⟩ := clipped d₀ h e
  obtain ⟨x,k,r⟩ := header h
  have y : Pieces (keep w (chunks s)) := fun _ m => (decompose h).2.1 _
    ((List.takeWhile_prefix _).subset m)
  have z : cut4 (t.val.drop 2) = (x,keep w (chunks s)) := by
    rw [f,k];exact cut4_append r (cut4_flatten y)
  refine ⟨?_,by unfold chunks;rw [z];rfl⟩
  obtain ⟨u,p,a,_⟩ := materialized (high_base (.inr h)) w
  obtain rfl := Subtype.ext (p.trans e.symm)
  rcases a with i|i
  · rw [i] at f
    have n := congrArg List.length f
    rw [k,List.length_append,List.length_cons,List.length_cons] at n
    have t₀ : x = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons,List.length_nil] at n;omega)
    apply Subtype.ext;rw [k,t₀];change u.val.take (u.val.idxOf 4) = _;rw [i];rfl
  exact Subtype.ext (by rw [(decompose i).1,z,k])

theorem kept_code (d₀ : Double w) (h : Strong s) (a : Letters s bs)
    (e : t.val = SupportY.finish w s.val) (q : Relative t) :
    ∃ cs, Code t cs ∧ above w cs = above w bs := by
  obtain ⟨f,g⟩ := keep_parts d₀ h e
  have k : ∃ cs, Letters t cs ∧ above w cs = above w bs := by
    unfold Letters at *;rw [f,g];split at a
    next y => simp only [if_pos y,a];exact ⟨_,rfl,keep_cut _ _⟩
    next y =>
      obtain ⟨c,b,rfl⟩ := a
      simp only [if_neg y];exact ⟨_,⟨c,b,rfl⟩,cap_cut _ _ _⟩
  obtain ⟨cs,p,r⟩ := k
  obtain ⟨u,k,y,_⟩ := materialized (high_base (.inr h)) w
  obtain rfl := Subtype.ext (k.trans e.symm)
  refine ⟨_,?_,r⟩
  rcases y with i|i
  · left;refine ⟨i,?_⟩
    have z : (headWord u).val = [1,2] := by change u.val.take _ = _;rw [i];rfl
    rw [Letters,if_pos z,chunks,i] at p;exact p
  exact .inr ⟨i,q,p⟩

end R5ZYZone
