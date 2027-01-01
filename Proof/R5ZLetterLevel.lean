import R5ZLetterEncode

/-! 首枚字母唯一决定全高前段。只比较原生全高词的帽，不借助最小支撑公式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r a : Expr} {d e : Word} {w v : Blocks}

def Level (d : Word) (a : Expr) :=
  (a.val = [1,2] ∨ (AllHigh a ∧ Relative a ∧ ∃ e, Cap a e ∧ ¬ Earlier d e)) ∧
  ∀ r, AllHigh r → Relative r → Dynamics.Lex a r → ∀ e, Cap r e → Earlier d e

theorem Level.unique (p : Level d s) (q : Level d t) : s = t := by
  have bound : ∀ {a b}, Level d a → Level d b → ¬ Dynamics.Lex a b := by
    intro a b u h k
    rcases h.1 with z|⟨g,y,e,f,b⟩
    · rcases u.1 with x|⟨v,_⟩
      · have m : a = b := Subtype.ext (x.trans z.symm)
        subst b;exact lex_asymm k k
      obtain ⟨_,m⟩ := v.start
      change Earlier a.val b.val at k;rw [m,z] at k
      cases List.lex_cons_iff.mp (List.lex_cons_iff.mp k)
    exact b (u.2 _ g y k _ f)
  exact ((lex_trichotomy s t).resolve_left (bound p q)).resolve_right (bound q p)

theorem letters_level (u : Strong s) (q : Relative s) (f : Letters s (d :: w)) :
    Level d (headWord s) := by
  refine ⟨?_,fun r h _ l e p => letters_bound u q h p l f⟩
  unfold Letters at f
  split at f
  · next b => exact .inl b
  next b =>
    obtain ⟨a,y,z⟩ := f
    obtain ⟨_,_,g,l,_⟩ := addCap_head a (chunks s)
    rw [←z] at g
    obtain ⟨rfl,rfl⟩ := List.cons.inj g
    refine .inr ⟨(decompose u).2.2.2.resolve_left b,head_relative q,_,y,?_⟩
    rcases l with rfl|l
    · exact List.lex_irrefl lt_irrefl _
    exact Std.Asymm.asymm _ _ l

def Skip (a : Expr) (d : Word) := a.val ≠ [1,2] ∧ Cap a d

def Join (l : Blocks) (s : Expr) := ∃ d w a, l = d :: w ∧ Level d a ∧
  ((Skip a d ∧ s.val = a.val ++ w.flatten) ∨ (¬Skip a d ∧ s.val = a.val ++ l.flatten))

theorem Join.unique (p : Join v s) (q : Join v t) : s = t := by
  obtain ⟨d,w,a,rfl,z,y⟩ := p
  obtain ⟨_,_,_,e,z',y'⟩ := q
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  obtain rfl := z.unique z'
  rcases y with ⟨b,k⟩|⟨b,k⟩ <;> rcases y' with ⟨f,g⟩|⟨f,g⟩
  · exact Subtype.ext (k.trans g.symm)
  · exact (f b).elim
  · exact (b f).elim
  exact Subtype.ext (k.trans g.symm)

theorem letters_join (u : Strong s) (q : Relative s) (f : Letters s v) : Join v s := by
  cases v with
  | nil => exact ((letters_spec u q f).2 rfl).elim
  | cons d w =>
    obtain ⟨_,_,z,h⟩ := decompose u
    refine ⟨_,_,_,rfl,letters_level u q f,?_⟩
    unfold Letters at f
    split at f
    · next b => exact .inr ⟨fun y => y.1 b,by rw [f,z]⟩
    next b =>
      obtain ⟨a,y,k⟩ := f
      cases l : chunks s with
      | nil =>
        rw [l,addCap] at k
        obtain ⟨rfl,rfl⟩ := List.cons.inj k
        exact .inl ⟨⟨b,y⟩,by rw [l] at z;exact z⟩
      | cons i r =>
        rw [l,addCap] at k
        split at k
        · next z' =>
            obtain ⟨rfl,rfl⟩ := List.cons.inj k
            refine .inr ⟨fun f => ?_,by rw [l] at z;exact z⟩
            rw [(cap_total (h.resolve_left b)).unique y f.2] at z'
            exact List.lex_irrefl lt_irrefl _ z'
        obtain ⟨rfl,rfl⟩ := List.cons.inj k
        exact .inl ⟨⟨b,y⟩,by rw [l] at z;exact z⟩

theorem encode_join (e : Epsilon s) (p : Encode s w) :
    ∃! t, Join w t := by
  obtain ⟨_,h,g⟩ := p
  obtain ⟨u,q,_⟩ := (strong_iff e).mp h
  have f := letters_join u q g
  exact ⟨_,f,fun _ v => v.unique f⟩

theorem join_normal (e : Epsilon s) (p : Encode s w) (j : Join w t) :
    Strong t ∧ Relative t ∧ normal t = s := by
  obtain ⟨_,h,g⟩ := p
  obtain ⟨u,q,y⟩ := (strong_iff e).mp h
  rw [j.unique (letters_join u q g)]
  exact ⟨u,q,y⟩
end R5Z.Letter
