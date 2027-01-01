import R5ZLetterSort

/-! 仅以原生全高词上的帽比较确定起点。先跳过等帽，再拼回；给出这个读法的精确像。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t a : Expr} {d e h : Word} {w v : Blocks}

theorem cut4_append (l : ∀ i ∈ h, 4 < i) (b : cut4 d = ([],w)) : cut4 (h ++ d) = (h,w) := by
  induction h with
  | nil => exact b
  | cons i h ih =>
    have y := l i List.mem_cons_self
    rw [List.cons_append,cut4_cons,ih (fun _ v => l _ (List.mem_cons_of_mem _ v)),splitDigit,if_neg y.ne']

theorem cut4_flatten (p : Pieces w) : cut4 w.flatten = ([],w) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    obtain ⟨h,rfl,b⟩ := p.head
    rw [List.flatten_cons,List.cons_append,cut4_cons,cut4_append b (ih p.tail)]
    rfl

theorem level_header (l : Level d a) : ∃ h, a.val = 1 :: 2 :: h ∧ ∀ i ∈ h, 4 < i := by
  rcases l.1 with b|⟨k,_⟩
  · exact ⟨[],b,by simp⟩
  obtain ⟨h,z⟩ := k.start
  refine ⟨_,z,?_⟩
  intro i y
  have m : i ∈ a.val.drop 2 := by rw [z];exact y
  obtain ⟨_,_,rfl⟩ := List.mem_drop_iff_getElem.mp m
  exact k.strict (by omega) _

theorem read_parts (u : Strong s) (l : Level d a) (p : Pieces w)
    (z : s.val = a.val ++ w.flatten) : headWord s = a ∧ chunks s = w := by
  obtain ⟨h,y,b⟩ := level_header l
  have k : cut4 (s.val.drop 2) = (h,w) := by
    rw [z,y];exact cut4_append b (cut4_flatten p)
  refine ⟨Subtype.ext ?_,by unfold chunks;rw [k]⟩
  rw [(decompose u).1,k,y]

theorem join_letters (u : Strong s) (p : Pieces w) (k : Sorted w) (j : Join w s) : Letters s w := by
  obtain ⟨d,v,a,rfl,l,f⟩ := j
  unfold Letters
  rcases f with ⟨⟨y,g⟩,z⟩|⟨y,z⟩
  · obtain ⟨r,b⟩ := read_parts u l p.tail z
    rw [r,b,if_neg y]
    refine ⟨d,g,?_⟩
    cases v with
    | nil => rfl
    | cons i v => rw [addCap,if_neg ((List.pairwise_cons.mp k).1 _ List.mem_cons_self)]
  obtain ⟨r,b⟩ := read_parts u l p z
  rw [r,b]
  split
  · rfl
  next g =>
    obtain ⟨_,_,e,f,t⟩ := l.1.resolve_left g
    have h : Earlier e d := by
      by_contra m
      have eq := Std.Trichotomous.trichotomous _ _ m t
      subst e;exact y ⟨g,f⟩
    exact ⟨_,f,by rw [addCap,if_pos h]⟩

def Admissible (w : Blocks) := Pieces w ∧ Sorted w ∧ ∃ t, Join w t ∧ Strong t ∧ Relative t

def Read (w : Blocks) (s : Expr) := Pieces w ∧ Sorted w ∧
  ∃ t, Join w t ∧ Strong t ∧ Relative t ∧ normal t = s

theorem read_iff : Read w s ↔ Epsilon s ∧ Encode s w := by
  constructor
  · rintro ⟨p,k,t,j,u,q,rfl⟩
    exact ⟨u.image,_,open_normal u q,join_letters u p k j⟩
  rintro ⟨e,f⟩
  obtain ⟨t,j,_⟩ := encode_join e f
  exact ⟨(encode_spec e f).1,encode_sorted e f,t,j,join_normal e f j⟩

theorem read_unique {r : Expr} (p : Read w s) (q : Read w r) : s = r := by
  obtain ⟨_,_,_,a,_,_,rfl⟩ := p
  obtain ⟨_,_,_,b,_,_,rfl⟩ := q
  rw [a.unique b]

theorem image_iff : Admissible w ↔ ∃! s, Epsilon s ∧ Encode s w := by
  constructor
  · rintro ⟨p,k,t,j,u,q⟩
    have f : Read w (normal t) := ⟨p,k,t,j,u,q,rfl⟩
    exact ⟨_,read_iff.mp f,fun _ h => read_unique (read_iff.mpr h) f⟩
  rintro ⟨s,h,_⟩
  obtain ⟨p,k,t,j,u,q,_⟩ := read_iff.mpr h
  exact ⟨p,k,t,j,u,q⟩

theorem read_total (p : Admissible w) : ∃! s, Read w s := by
  simp only [read_iff];exact image_iff.mp p

theorem read_order (p : Read w s) (q : Read v t) : Before w v ↔ Dynamics.Lex s t := by
  obtain ⟨a,b⟩ := read_iff.mp p
  obtain ⟨c,d⟩ := read_iff.mp q
  exact (encode_order a c b d).symm
end R5Z.Letter
