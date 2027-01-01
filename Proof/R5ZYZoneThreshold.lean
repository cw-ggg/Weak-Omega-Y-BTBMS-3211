import R5ZYZoneRun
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

theorem keep_ge (m : c ∈ keep w bs) : w ≤ c := by
  unfold keep at m
  induction bs with
  | nil => contradiction
  | cons a bs ih =>
    rw [List.takeWhile_cons] at m;split at m
    · rcases List.mem_cons.mp m with rfl|m
      · exact of_decide_eq_true (by assumption)
      exact ih m
    contradiction

theorem support_chunks (p : Permitted w) (h : RunSupport w t) : ∀ c ∈ chunks t, w < c := by
  obtain ⟨bs,b,k⟩ := p
  obtain ⟨a,⟨f,_,n⟩,_⟩ := member_run b k
  obtain rfl := h.unique f
  obtain ⟨s,u,e⟩ := h
  obtain ⟨d₀,y,_⟩ := permitted_data ⟨bs,b,k⟩ u
  obtain ⟨v,g,q⟩ := best_tail (d:=w) (high_base y)
  obtain ⟨r,z,l⟩ := R5Z.Thin.head_of_high q
  rw [g,←z] at e
  intro c m
  rcases l with l|l
  · rw [l] at e;rw [chunks,e] at m;change c ∈ ([] : Blocks) at m;contradiction
  obtain ⟨_,j⟩ := keep_parts d₀ l e
  have low : w ≤ c := by rw [j] at m;exact keep_ge m
  have len₀ := flatten_length m
  obtain ⟨a,_,v,_⟩ := decompose l
  have n₀ := (clipped d₀ l e).1
  rw [a,←j] at n₀
  rw [len,n₀,List.length_append,List.length_cons,List.length_cons] at n
  exact low.lt_of_ne (by intro y;rw [y] at n;omega)

theorem above_all (h : ∀ c ∈ bs, w < c) : above w bs = bs := by
  simpa [above] using List.takeWhile_append_of_pos (l₁:=bs) (l₂:=[]) (p:=(w < ·)) (by simpa using h)

theorem thresholds (p : Permitted w) (h : RunSupport w t) (k : Code t cs) :
    above w cs = cs ∨ ∃ c, cs = [c] ∧ c ≤ w ∧ AllHigh t ∧ Relative t ∧ Letter.Cap t c := by
  rcases k with ⟨_,rfl⟩|⟨u,q,g⟩
  · exact .inl rfl
  have z := support_chunks p h
  unfold Letters at g;split at g
  · rw [g];exact .inl (above_all z)
  next v =>
    obtain ⟨c,m,rfl⟩ := g
    have a := (decompose u).2.2.2.resolve_left v
    cases f : chunks t with
    | nil =>
      have y := (decompose u).2.2.1
      rw [f,List.flatten_nil,List.append_nil] at y
      rcases lt_or_ge w c with b|b
      · left;rw [addCap];simp [above,b]
      exact .inr ⟨_,rfl,b,by rwa [Subtype.ext y],q,by rwa [Subtype.ext y]⟩
    | cons d ds =>
      rw [f] at z
      left;apply above_all;intro i k
      rw [addCap] at k;split at k
      · exact z _ k
      next e =>
        rcases List.mem_cons.mp k with rfl|k
        · exact (z _ List.mem_cons_self).trans_le (le_of_not_gt e)
        exact z _ k

theorem start_of_empty (p : Permitted w) (h : RunSupport w t) (k : Code t cs) (e : above w cs = []) :
    t.val = [1,2] ∨ ∃ c, c ≤ w ∧ AllHigh t ∧ Relative t ∧ Letter.Cap t c := by
  rcases thresholds p h k with a|⟨c,_,g⟩
  · have r := a.symm.trans e
    rcases k with ⟨y,_⟩|⟨u,q,f⟩
    · exact .inl y
    exact ((letters_spec u q f).2 r).elim
  exact .inr ⟨_,g⟩

theorem above_prefix (p : Permitted w) (h : RunSupport w t) (k : Code t cs)
    (e : above w cs ≤ bs) (u : Strong s) (q : Relative s) (f : Letters s bs)
    (l : ∀ i ∈ bs, w ≤ i) : t.val ≤ s.val := by
  have c : cs ≤ bs := by
    rcases thresholds p h k with a|⟨v,rfl,b,_⟩
    · rwa [a] at e
    cases bs with
    | nil => exact ((letters_spec u q f).2 rfl).elim
    | cons i bs =>
      rcases (b.trans (l _ List.mem_cons_self)).eq_or_lt with rfl|a
      · exact List.cons_le_cons _ (nil_low _)
      exact le_of_lt (List.Lex.rel a)
  rcases k with ⟨a,_⟩|⟨v,b,g⟩
  · rw [a];exact (base_min u).le
  exact le_of_not_gt (fun z => c.not_gt (letters_strict u q v f g z))

end R5ZYZone
