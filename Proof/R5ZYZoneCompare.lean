import R5ZYZoneResult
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

theorem attach_iff (p : Permitted w) (u : BaseStrong s) (q : Relative s)
    (tail : TailBound w (s.val.drop 2)) (a : AnchorY w v) :
    (∃ t : Expr, t.val = s.val ++ w ∧ Strong t ∧ Relative t) ↔ best w v.val < s.val ++ w := by
  refine ⟨?_,attach p u q tail a⟩
  rintro ⟨t,z,k,f⟩
  obtain ⟨r,b⟩ := raw_witness k f (permitted_data p a).1 z u.wide
  obtain ⟨x,m,l⟩ := b.minimum
  obtain rfl := a.unique (anchor_min b.input b.raw m)
  have y : len v ≤ w.length+1 := by have := b.width;have := m.1.1;omega
  obtain ⟨_,g,n⟩ := best_bound b (v:=v.val) ⟨l,y⟩
  rw [z] at g
  apply g.lt_of_ne
  intro e;rw [e,List.length_append] at n
  have a₀ := u.wide;unfold len at a₀;omega

theorem later_upper (p : Permitted w) (h : RunSupport w t) (u : Strong s) (q : Relative s)
    (f : Letters s bs) (l : ∀ c ∈ bs, w ≤ c)
    (b : ∀ v, IsGreatest {a | ActualCut w a} v → v ≤ bs) : t.val ≤ s.val := by
  obtain ⟨v,a,e⟩ := h
  rcases le_or_gt v.val (best w [1,2]) with g|g
  · obtain ⟨cs,k,m⟩ := from_material p a e g
    exact above_prefix p ⟨_,a,e⟩ k (b _ (by rw [cuts p];exact m)) u q f l
  have y := (permitted_data p a).2.1
  have r := y.resolve_left (fun k => g.not_ge (k.le.trans ((material_max p).2 (.inl rfl))))
  rw [best_split y,max_eq_left g.le] at e
  obtain ⟨_,m⟩ := List.exists_mem_of_ne_nil _ (letters_spec u q f).2
  exact (pre_le (clipped (permitted_data p a).1 r e).2).trans (anchor_prefix p a u q f m (l _ m))

theorem later_test (k : Internal w) (h : RunSupport w t) (u : Strong s) (q : Relative s)
    (f : Letters s bs) (l : ∀ c ∈ bs, w ≤ c) :
    Admissible (bs ++ [w]) ↔ t.val ≤ s.val := by
  have p := domain.mpr k
  constructor
  · intro g
    have m := (max_test (fun _ z => ⟨_,g,z⟩) g.2.1).mpr (strict_of_admissible g)
    exact later_upper p h u q f l (m (left:=bs) (right:=[]) rfl)
  intro a
  obtain ⟨_,e,g⟩ := h
  have z := tail_letters u f l k.1
  obtain ⟨_,d,i,q'⟩ := attach p (.inr u) q z e (bound_best p e g z a)
  exact close_code i q' (append_letters u i d k.1 f l)

theorem later_max (k : Internal w) (h : RunSupport w t) (u : Strong s) (q : Relative s)
    (f : Letters s bs) (l : ∀ c ∈ bs, w ≤ c) (m : IsGreatest {a | ActualCut w a} cs) :
    cs ≤ bs ↔ t.val ≤ s.val := by
  constructor
  · intro b;apply later_upper (domain.mpr k) h u q f l
    intro v y;exact (y.unique m).trans_le b
  intro b
  have g := (later_test k h u q f l).mpr b
  have z := (max_test (fun _ j => ⟨_,g,j⟩) g.2.1).mpr (strict_of_admissible g)
  exact z (left:=bs) (right:=[]) rfl cs m

end R5ZYZone
