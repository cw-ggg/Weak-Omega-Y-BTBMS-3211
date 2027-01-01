import R5ZYZoneCross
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

theorem close_code (h : Strong s) (q : Relative s) (k : Letters s bs) : Admissible bs :=
  ⟨(letters_spec h q k).1,letters_sorted h q k,_,letters_join h q k,h,q⟩

theorem append_parts (h : Strong s) (q : Strong t) (e : t.val = s.val ++ w) (p : Double w) :
    headWord t = headWord s ∧ chunks t = chunks s ++ [w] := by
  obtain ⟨_,f,g,_⟩ := decompose h
  obtain ⟨l,b,k⟩ := header h
  have r : Pieces (chunks s ++ [w]) := by
    intro z m;rcases List.mem_append.mp m with m|m
    · exact f z m
    rwa [List.mem_singleton.mp m]
  have a : cut4 (t.val.drop 2) = (l,chunks s ++ [w]) := by
    rw [e,g,b,List.append_assoc,show (chunks s).flatten ++ w = (chunks s ++ [w]).flatten by simp]
    exact cut4_append k (cut4_flatten r)
  exact ⟨Subtype.ext (by rw [(decompose q).1,a,b]),by unfold chunks;rw [a];rfl⟩

theorem append_letters (h : Strong s) (q : Strong t) (e : t.val = s.val ++ w) (p : Double w)
    (f : Letters s bs) (l : ∀ c ∈ bs, w ≤ c) : Letters t (bs ++ [w]) := by
  obtain ⟨a,b⟩ := append_parts h q e p
  unfold Letters at *;rw [a,b];split at f
  next k => rw [if_pos k,f]
  next k =>
    obtain ⟨c,u,rfl⟩ := f
    rw [if_neg k];refine ⟨_,u,?_⟩
    cases v : chunks s with
    | nil => rw [v] at l;rw [List.nil_append,addCap,addCap,if_neg (show ¬ Letter.Earlier c w from (l _ List.mem_cons_self).not_gt)];rfl
    | cons => simp only [List.cons_append,addCap];split <;> rfl

def Start (w : Word) (s : Expr) := s.val = [1,2] ∨
  ∃ c, c ≤ w ∧ AllHigh s ∧ Relative s ∧ Letter.Cap s c

theorem single_of_start (p : Permitted w) (h : RunSupport w s) (f : Start w s) : Admissible [w] := by
  obtain ⟨v,a,g⟩ := h
  have b := (permitted_data p a).1
  have step (u : BaseStrong s) (q : Relative s) (r : Ready w s) :
      ∃ t, Strong t ∧ Relative t ∧ headWord t = s ∧ chunks t = [w] := by
    have y : TailBound w (s.val.drop 2) := by
      rcases r with r|⟨r,_⟩
      · rw [r];exact fun _ => by simp
      rw [←List.append_nil (s.val.drop 2)]
      apply tail_high b _ (fun _ => by simp)
      intro i y;obtain ⟨_,_,rfl⟩ := List.mem_drop_iff_getElem.mp y;exact r.strict (by omega) _
    obtain ⟨t,z,j,x⟩ := attach p u q y a (bound_best p a g y le_rfl)
    exact ⟨_,j,x,r.parts j (bs:=[w]) (by simpa [Pieces] using b) (by simpa using z)⟩
  rcases f with f|⟨c,l,u,q,m⟩
  · have q : Relative s := by
      intro r d j y z
      have k := z.bound_end;rw [code_n,len,f] at k
      have := z.width;have := z.start;simp at k;omega
    obtain ⟨t,j,x,r,i⟩ := step (.inl f) q (.inl f)
    exact close_code j x (by rw [Letters,r,f,i,if_pos rfl])
  have r : Ready w s := .inr ⟨u,_,(direct_cap u).mpr m,l.not_gt⟩
  have nz : s.val ≠ [1,2] := (base_min u.toStrong).ne'
  rcases l.eq_or_lt with rfl|l
  · obtain ⟨a,b⟩ := r.parts u.toStrong (bs:=[]) (by simp [Pieces]) (by simp)
    exact close_code u.toStrong q (by rw [Letters,a,b,if_neg nz];exact ⟨_,m,rfl⟩)
  obtain ⟨t,j,x,k,i⟩ := step (.inr u.toStrong) q r
  exact close_code j x (by
    rw [Letters,k,i,if_neg nz];exact ⟨_,m,by rw [addCap,if_pos (show Letter.Earlier c w from l)]⟩)

theorem single (p : Permitted w) (h : RunSupport w s)
    (k : Code s cs) (e : above w cs = []) : Admissible [w] :=
  single_of_start p h (start_of_empty p h k e)

theorem extend (p : Permitted w) (h : RunSupport w t)
    (k : Code t cs) (e : above w cs ≤ bs) (l : ∀ c ∈ bs, w ≤ c) (g : Admissible bs) :
    Admissible (bs ++ [w]) := by
  obtain ⟨m,n,s,j,u,q⟩ := g
  have f := join_letters u m n j
  have b := above_prefix p h k e u q f l
  obtain ⟨v,a,y⟩ := h
  have d₀ := (permitted_data p a).1
  have z := tail_letters u f l d₀
  obtain ⟨r,b',i,q'⟩ := attach p (.inr u) q z a (bound_best p a y z b)
  exact close_code i q' (append_letters u i b' d₀ f l)

end R5ZYZone
