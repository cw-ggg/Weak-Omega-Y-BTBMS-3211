import R5ZYZoneImage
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

theorem short_strong (e : s.val = [1,2,m]) (h : 4 ≤ m) : Strong s ∧ Relative s := by
  obtain ⟨t,q,k⟩ := R5Z.Thin.head_of_high (l:=[m]) (by simpa using h)
  obtain rfl := Subtype.ext (e.trans q.symm)
  refine ⟨k.resolve_left (by simp [e]),?_⟩
  intro r d i l b
  have u := b.bound_end;rw [code_n,len,e] at u
  have := b.start;have := b.width;simp at u;omega

theorem covered (p : Input t) : ∃ v, Covers t v := by
  let a := (OmegaY.PTO.root 0).val
  have len₀ : len a = 2 := rfl
  have k : BaseStrong a := .inl rfl
  have n : 3 ≤ len t := p.strong.wide
  have y : (code a).Slide (code t) 1 1 (len a) := by
    rw [len₀]
    have r : (code t).Return 1 (1+1) := R5Z.Thin.root_agree p.strong.toThin p.strong.toThin (by decide) (by rwa [code_n])
    exact (Failure.start (code_order _) r).source (k.thin.pre.trans p.strong.pre.symm)
  rcases n.eq_or_lt with e|e
  · exact ⟨a,e.le,t,⟨k,y,e.symm,Same.refl _ _⟩,le_rfl⟩
  obtain ⟨m,h,v,b,u⟩ := slide_large y (by omega) (num t.val 3 + 1)
  let s := snoc a (by omega) m
  have z : s.val = [1,2,m+1] := rfl
  have g : len s = 3 := rfl
  have q : len v = 4 := (code_n _).symm.trans b.width
  have i : Same (code v) (code t) 3 := b.pre
  refine ⟨s,e,v,⟨.inr (short_strong z (by omega)).1,b.slide,q,i⟩,?_⟩
  exact le_of_lt (show t.val < v.val from short_lex e (by omega) i.symm (num_cmp i.symm e (by omega) u))

theorem internal_permitted (h : Internal w) : Permitted w := by
  obtain ⟨d₀,t,e,locality⟩ := h
  obtain ⟨v,b⟩ := covered (input_raw e d₀)
  obtain ⟨l,q,_⟩ := best_tail (d:=w) (high_base b.2.choose_spec.1.source)
  obtain ⟨m,k,f⟩ : ∃ m, 4 < m ∧ l < [m] := by
    cases l with
    | nil => exact ⟨5,by decide,List.Lex.nil⟩
    | cons i l => exact ⟨i+5,by omega,List.Lex.rel (by omega)⟩
  let s := snoc (OmegaY.PTO.root 0).val (by decide) (m-1)
  have a : s.val = [1,2,m] := by change [1,2,m-1+1] = _;rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
  obtain ⟨u,r⟩ := short_strong a k.le
  have p : TailBound w (s.val.drop 2) := by
    rw [a];change TailBound w [m]
    exact tail_high (l:=[m]) (z:=[]) d₀ (by simpa [OverFour] using k) (fun _ => by simp)
  have bound : best w v.val < s.val ++ w := by
    apply lt_of_lt_of_le _ (pre_le (List.prefix_append _ _))
    rw [q,a];exact List.Lex.cons (List.Lex.cons f)
  obtain ⟨y,z,i,g⟩ := attach_cover ⟨d₀,t,e,locality⟩ (.inr u) r p e b bound
  have j := (append_parts u i z d₀).2
  obtain ⟨cs,c,_⟩ := letters_total i
  refine ⟨_,close_code i g c,?_⟩
  have mem : w ∈ chunks y := by rw [j];simp
  unfold Letters at c;split at c
  · rwa [c]
  obtain ⟨_,_,rfl⟩ := c
  cases e : chunks y with
  | nil => rw [e] at mem;contradiction
  | cons => rw [e] at mem;rw [addCap];split;exact mem;exact List.mem_cons_of_mem _ mem

theorem domain : Permitted w ↔ Internal w :=
  ⟨fun ⟨_,b,m⟩ => member_internal b m,internal_permitted⟩

end R5ZYZone
