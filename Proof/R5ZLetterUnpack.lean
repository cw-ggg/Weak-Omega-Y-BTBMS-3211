import R5ZLetterProbe

/-! 逐位试帽、等帽时跳一枚、反拼、逐格回冠。正向像上不用任何返回判断。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t a : Expr} {d e h r b : Word} {w v : Blocks}

def Jump (a : Expr) (d : Word) := a.val ≠ [1,2] ∧ DirectCap a d

def Assemble (w : Blocks) (s : Expr) := ∃ d v h, ∃ a : Expr, w = d :: v ∧
  a.val = 1 :: 2 :: h ∧ FindCap d h ∧
    ((Jump a d ∧ s.val = a.val ++ v.flatten) ∨ (¬Jump a d ∧ s.val = a.val ++ w.flatten))

theorem Assemble.unique (u : Assemble w s) (g : Assemble w t) : s = t := by
  obtain ⟨d,v,h,a,rfl,e,f,p⟩ := u
  obtain ⟨_,_,_,_,k,z,b,q⟩ := g
  obtain ⟨rfl,rfl⟩ := List.cons.inj k
  obtain rfl := f.unique b
  obtain rfl := Subtype.ext (e.trans z.symm)
  rcases p with ⟨c,l⟩|⟨c,l⟩ <;> rcases q with ⟨k,v⟩|⟨k,v⟩
  · exact Subtype.ext (l.trans v.symm)
  · exact (k c).elim
  · exact (c k).elim
  exact Subtype.ext (l.trans v.symm)

theorem letters_assemble (u : Strong s) (q : Relative s) (f : Letters s w) : Assemble w s := by
  obtain ⟨d,v,a,rfl,l,y⟩ := letters_join u q f
  obtain rfl := l.unique (letters_level u q f)
  obtain ⟨_,e,r⟩ := find_head u q f
  have z : Jump (headWord s) d ↔ Skip (headWord s) d :=
    and_congr_right (fun h => direct_cap ((decompose u).2.2.2.resolve_left h))
  exact ⟨_,_,_,_,rfl,e,r,by rw [z];exact y⟩

theorem assemble_join (p : Admissible w) : Assemble w s ↔ Join w s := by
  obtain ⟨b,k,t,j,u,q⟩ := p
  have a := letters_assemble u q (join_letters u b k j)
  exact ⟨fun f => (f.unique a).symm ▸ j,fun f => (f.unique j).symm ▸ a⟩

def Unpack (w : Blocks) (s : Expr) := ∃ t, Assemble w t ∧ Loop t s

theorem Unpack.unique (p : Unpack w s) (q : Unpack w t) : s = t := by
  obtain ⟨_,b,f⟩ := p
  obtain ⟨_,c,g⟩ := q
  obtain rfl := b.unique c
  exact f.unique g

theorem entry_unpack (e : Epsilon s) (p : Entry s w) : Unpack w s := by
  obtain ⟨t,u,z⟩ := p
  obtain ⟨k,q,r⟩ := (loop_inverse e).mp u
  exact ⟨_,letters_assemble k q ((direct_letters k).mp z),r⟩

theorem unpack_iff (p : Admissible w) : Unpack w s ↔ Epsilon s ∧ Entry s w := by
  obtain ⟨t,z,_⟩ := entry_image.mp p
  exact ⟨fun u => (u.unique (entry_unpack z.1 z.2)).symm ▸ z,fun ⟨e,b⟩ => entry_unpack e b⟩

theorem unpack_total (p : Admissible w) : ∃! s, Unpack w s := by
  simp only [unpack_iff p];exact entry_image.mp p

theorem unpack_order (p : Admissible w) (q : Admissible v) (f : Unpack w s) (g : Unpack v t) :
    Before w v ↔ Dynamics.Lex s t := by
  obtain ⟨e,b⟩ := (unpack_iff p).mp f
  obtain ⟨h,c⟩ := (unpack_iff q).mp g
  exact (entry_order e h b c).symm

theorem check_cap (p : OverFour h) (b : h ≠ []) :
    ∃! e, ∃ s : Expr, s.val = 1 :: 2 :: h ∧ DirectCap s e := by
  obtain ⟨s,y,u⟩ := make_high p b
  obtain ⟨e,q,r⟩ := cap_total u
  refine ⟨_,⟨_,y,(direct_cap u).mpr q⟩,?_⟩
  rintro _ ⟨t,f,c⟩
  have eq : t = s := Subtype.ext (f.trans y.symm)
  subst t;exact r _ ((direct_cap u).mp c)

theorem FindCap.stop (p : FindCap d h) {i : ℕ} (l : 4 < i) : ¬ TryCap d (h ++ [i]) :=
  fun y => p.2.2.1 (tryCap_first y p.1 (by decide) l)

theorem Assemble.join (p : Assemble w s) (q : Relative s) : Join w s := by
  obtain ⟨d,v,h,a,rfl,y,f,k⟩ := p
  have r : Relative a := by
    have m : Dynamics.take s (len a) = a := by
      apply Subtype.ext
      change s.val.take a.val.length = _
      rcases k with ⟨_,z⟩|⟨_,z⟩ <;> rw [z,List.take_left]
    rw [←m,Relative,code_take];exact trim q _
  have b : a.val = [1,2] ∨ AllHigh a := by
    by_cases z : h = []
    · exact .inl (by rw [y,z])
    obtain ⟨t,m,u⟩ := make_high f.1 z
    have eq : a = t := Subtype.ext (y.trans m.symm)
    exact .inr (eq.symm ▸ u)
  have j : Jump a d ↔ Skip a d := and_congr_right (fun z => direct_cap (b.resolve_left z))
  refine ⟨_,_,_,rfl,⟨?_,?_⟩,by rw [←j];exact k⟩
  · rcases f.2.1 with rfl|⟨t,e,z,g,c,m⟩
    · exact .inl y
    have eq : t = a := Subtype.ext (z.trans y.symm)
    subst t;exact .inr ⟨g,r,_,(direct_cap g).mp c,m⟩
  intro t g _ l e v
  obtain ⟨m,z⟩ := g.start
  have over : OverFour m := by
    intro i b
    have a : i ∈ t.val.drop 2 := by rw [z];exact b
    obtain ⟨_,_,rfl⟩ := List.mem_drop_iff_getElem.mp a
    exact g.strict (by omega) _
  by_contra n
  apply f.bound (.inr ⟨_,_,z,g,(direct_cap g).mpr v,n⟩) over
  change Earlier a.val t.val at l;rw [y,z] at l
  exact List.lex_cons_iff.mp (List.lex_cons_iff.mp l)

theorem admissible_scan : Admissible w ↔ Pieces w ∧ Sorted w ∧ ∃ t, Assemble w t ∧ Strong t ∧ Relative t := by
  constructor
  · rintro ⟨b,k,t,j,u,q⟩
    exact ⟨b,k,t,letters_assemble u q (join_letters u b k j),u,q⟩
  rintro ⟨b,k,t,a,u,q⟩
  exact ⟨b,k,_,a.join q,u,q⟩
end R5Z.Letter
