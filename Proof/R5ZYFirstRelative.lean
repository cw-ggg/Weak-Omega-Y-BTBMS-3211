import R5ZYFirstMove
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZYFirst
open R5ZYZone
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
open R5Z R5Z.Letter R5Z.Letter.SupportY
open R5Z.Thin (Prediction prediction)
variable {A B X Y : Table} {e b i j r x a d L m : ℕ} {h g : Addr} {s t u v : Expr}
variable {P Q : ℕ → Prop}
variable {w z l c : Word} {bs cs : Blocks}

/-- 根在 1 以后时，消去复合映射的共同前段。 -/
theorem higher_root (m : Minimum t s) (k : Strong s) (q : Failure.Local (code t) 2)
    (l : 1 < r) (y : (code s).Over r d i) : False := by
  obtain ⟨X,p,e,z⟩ := transport m k l.le y
  obtain ⟨_,_,f,b⟩ := m.1
  have a := y.start
  have h := y.bound_end;rw [code_n] at h
  have w := y.width
  have u : (code s).Slide (code t) 1 1 (i+d) := by
    apply (f.slide.restrict h.le).target (m.pre f b)
    intro j v;unfold push;split <;> omega
  have v : (code t).Return (r+1) (r+1+d) := by
    rw [show r+1+d=r+d+1 by omega]
    have j := R5Z.Thin.over_return y
    exact (slide_pair (u.restrict (by omega : r+d+1 ≤ i+d)) l (by omega)
      (fun ⦃_ _⦄ t => (j t).symm)).symm
  have o : (code t).Slide X (r+1) d (r+1+1) := by
    apply (Failure.start (code_order _) v).target e.symm
    intro j t;unfold push;split <;> omega
  rw [commute l.le] at p
  have c := (u.restrict (by omega : i+1 ≤ i+d)).cancel_tail (s:=push (r+1) d) p
    ((linear_shift _ _).sub l.le) (by rw [push_right l.le];exact linear_shift _ _) a.le
    (by rw [push_right l.le];exact o)
  rw [push_right (by omega : 1 ≤ i)] at c
  rw [show i+d+1=i+1+d by omega] at z e
  exact q (by omega : 2 ≤ r+1) (show (code t).Over (r+1) d (i+1) from ⟨w,by omega,X,c,e,z⟩)

/-- 任意强前段接上一枚双裸块。 -/
theorem append_word (k : BaseStrong s) (b : Double w) :
    ∃ v : Expr, v.val = s.val ++ w ∧ Strong v ∧ len s < len v ∧ v.val[len s]? = some 4 := by
  obtain ⟨l,e,m⟩ := high_base k
  obtain ⟨t,rfl,h⟩ := b
  obtain ⟨v,f,g⟩ := R5Z.Thin.head_of_high (l:=l ++ 4 :: t) (by
    intro i z;rcases List.mem_append.mp z with q|q
    · exact m i q
    rcases List.mem_cons.mp q with rfl|q
    · exact le_rfl
    exact (h i q).le)
  have y : v.val = s.val ++ 4 :: t := by rw [f,e];rfl
  exact ⟨_,y,g.resolve_left (by simp [f]),by rw [len,len,y];simp,
    by rw [len,y,List.getElem?_append_right le_rfl,Nat.sub_self];rfl⟩

/-- 只考察落在新块内的根 1 返回，无须前段相对标准。 -/
theorem late_root (m : Minimum t s) (k : Strong s) (b : Internal w)
    (raw : t.val = 1 :: 2 :: w) (win : best w [1,2] < s.val) (h : Strong v)
    (eq : v.val = s.val ++ w) (wide : len s < len v) (four : v.val[len s] = 4)
    (l : len s < 1+d) (y : (code v).Over 1 d i) : False := by
  have n := k.wide
  have j := internal_safe b h (.inr k) eq
  have z : ∀ i, ¬ (code v).Over 1 (len s-1) i := by
    have low : s.val ≤ v.val := by rw [eq];exact pre_le (List.prefix_append _ _)
    have az := covers_safe m.1 low (by unfold len at *;rw [raw,eq];simp;omega)
    rw [show len s-1 = 1+(len s-2) by omega]
    exact fun _ => uncross (offset h b.1 (.inr k) eq raw) az
  have cl : Clear v (len s) := by
    intro i x r k m p
    have f : (code v).Free 2 (len s-2) := by
      apply four_free h _ (by rwa [Nat.add_sub_of_le n.le]);simpa only [Nat.add_sub_of_le n.le] using four
    rw [Table.Free,Nat.add_sub_of_le n.le] at f
    obtain ⟨_,u⟩ := p;exact (f r k m u).elim
  have c := skip_clear h cl n.le (fun k => gap.ne (k (four_at h n.le wide four).1.bit).symm)
  have ys : Sweep (w.take 1) w.tail (SupportY.scan w) := (scan_iff b.1).mpr rfl
  refine sweep_safe (z:=s.val) h ys ?_ n.le j ?_ ?_ ?_ (later h n.le wide four j z y l) y
  · rw [eq,List.append_assoc,←List.drop_one,List.take_append_drop]
  · rw [List.length_append];obtain ⟨_,rfl,_⟩ := b.1;exact c
  · intro u f
    rw [eq];exact lt_of_le_of_lt ((fold_max ((SupportY.scan w).map material) [1,2]).2
      (.inr (List.mem_map_of_mem f))) (win.trans_le (pre_le (List.prefix_append _ _)))
  rw [List.length_append];obtain ⟨_,rfl,_⟩ := b.1;exact l

/-- 根 1 失败先搬到目标，再在 4 前插回原前段，成为落在 4 以后的返回。 -/
theorem root_one (m : Minimum t s) (k : Strong s) (b : Internal w)
    (raw : t.val = 1 :: 2 :: w) (win : best w [1,2] < s.val) (y : (code s).Over 1 d i) : False := by
  obtain ⟨X,p,e,z⟩ := transport m k le_rfl y
  obtain ⟨v,eq,h,wide,four⟩ := append_word (.inr k) b.1
  rw [List.getElem?_eq_getElem wide] at four
  have a := y.start
  have l := y.width
  have n := k.wide
  have g := y.bound_end;rw [code_n] at g
  have u := offset h b.1 (.inr k) eq raw
  have t₀ := ((input_raw raw b.1).strong.pre (by decide : 1 < 2)).mpr (base_peak 0).bit
  obtain ⟨C,f,o⟩ := Ins.build ((u.same.trans (e.symm.restrict (by omega))) : Same (code v) X 2)
    (d:=len s-2) (by rw [code_n];omega) (by have := bound ((e (by omega : 1 < i+d+1)).mpr t₀);omega)
  have q := f.cmp u o e (by omega)
  have r := Slide.strict_lt (f.restricts _) (u.restricts _) (by omega : 2 < i+d+1) q z
  rw [shift_pair le_rfl (Nat.le_add_right _ _)] at p
  have same : Same (code v) (code s) (i+1) := by
    exact (code_front (front:=s.val) (tail:=w) (tail':=[]) eq (List.append_nil _).symm).restrict (by change i+1 ≤ len s;omega)
  have j := (p.source same).join (f.restricts (i+d+1+1)) (by intro i w;unfold push;split <;> omega)
  rw [shift_pair (by decide : 1 ≤ 2) (by omega)] at j
  rw [show i+d+1+(len s-2) = i+(d+1+(len s-2)) by omega] at q r
  exact late_root m k b raw win h eq wide (Option.some.inj four)
    (by omega : len s < 1+(d+1+(len s-2))) (i:=i) ⟨by omega,a,C,j,q,r⟩

/-- 直接锚严格胜出时，整份回投相对标准。 -/
theorem winner_relative (b : Internal w) (a : AnchorY w s) (win : best w [1,2] < s.val) :
    Relative s := by
  obtain ⟨_,h,t,raw,m⟩ := permitted_data (domain.mpr b) a
  have k := h.resolve_left (fun e => win.not_ge (e.le.trans ((material_max (domain.mpr b)).2 (.inl rfl))))
  obtain ⟨d₀,u,e,q⟩ := b
  obtain rfl := Subtype.ext (raw.trans e.symm)
  intro r d i l y
  rcases l.eq_or_lt with rfl|l
  · exact root_one m k ⟨d₀,_,raw,q⟩ raw win y
  exact higher_root m k q l y

end R5ZYFirst
