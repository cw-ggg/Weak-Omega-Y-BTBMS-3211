import R5ZYZoneCap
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

theorem permitted_data (p : Permitted w) (a : AnchorY w s) :
    Double w ∧ BaseStrong s ∧ ∃ t, t.val = 1 :: 2 :: w ∧ Minimum t s := by
  obtain ⟨_,⟨f,k,t,j,h,q⟩,m⟩ := p
  obtain ⟨_,_,g,_⟩ := any_witness h q (join_letters h f k j) m
  obtain ⟨r,u,_⟩ := g.minimum
  obtain rfl := a.unique (anchor_min g.input g.raw u)
  exact ⟨g.block,u.1.2.choose_spec.1.source,_,g.raw,u⟩

theorem best_split (h : BaseStrong s) (w : Word) :
    best w s.val = max s.val (best w [1,2]) := by
  have k : [1,2] ≤ s.val := by obtain ⟨l,f⟩ := h.thin.start;rw [f];exact pre_le ⟨_,rfl⟩
  let xs := (SupportY.scan w).map material
  obtain ⟨a,f⟩ := fold_max xs s.val
  obtain ⟨b,g⟩ := fold_max xs [1,2]
  refine le_antisymm ?_ (max_le (f (.inl rfl)) ?_)
  · rcases a with a|a
    · exact a.le.trans (le_max_left _ _)
    exact (g (.inr a)).trans (le_max_right _ _)
  rcases b with b|b
  · exact (b.le.trans k).trans (f (.inl rfl))
  exact f (.inr b)

theorem from_material (p : Permitted w) (a : AnchorY w s)
    (eq : t.val = SupportY.finish w (best w s.val)) (y : s.val ≤ best w [1,2]) :
    ∃ cs, Code t cs ∧ IsGreatest {v | UsedCut w v} (above w cs) := by
  obtain ⟨d₀,k,_⟩ := permitted_data p a
  rw [best_split k,max_eq_right y] at eq
  obtain ⟨r,cs,e,g,m⟩ := maximum p
  rw [←e] at eq
  rcases g with ⟨b,rfl⟩|⟨h,q,g⟩
  · rw [b] at eq;exact ⟨[],.inl ⟨eq,rfl⟩,m⟩
  obtain ⟨_,u,e⟩ := kept_code d₀ h g eq (prefix_relative q (clipped d₀ h eq).2)
  exact ⟨_,u,e.symm ▸ m⟩

/-- Only the leading high prefix and the first following 4-block of a winning direct anchor. -/
def AnchorCheck (w : Word) := ∀ ⦃s : Expr⦄, AnchorY w s → best w [1,2] < s.val →
  Relative (headWord s) ∧ ∀ c cs, chunks s = c :: cs → c < w

theorem from_direct (p : Permitted w) (a : AnchorY w s)
    (eq : t.val = SupportY.finish w (best w s.val)) (y : best w [1,2] < s.val)
    (check : AnchorCheck w) :
    ∃ cs, Code t cs ∧ IsGreatest {v | UsedCut w v} (above w cs) := by
  obtain ⟨d₀,k,r,g,m⟩ := permitted_data p a
  rw [best_split k,max_eq_left y.le] at eq
  have bound := (material_max p).2
  have h := k.resolve_left (fun e => y.not_ge (e.le.trans (bound (.inl rfl))))
  obtain ⟨q,f⟩ := check a y
  have u : keep w (chunks s) = [] := by
    cases b : chunks s with
    | nil => rfl
    | cons => simp [keep,(f _ _ b).not_ge]
  have tk : t = headWord s := Subtype.ext (by rw [(clipped d₀ h eq).1,u];simp)
  obtain ⟨bs,b,_⟩ := letters_total h
  obtain ⟨cs,c,i⟩ := kept_code d₀ h b eq (tk.symm ▸ q)
  refine ⟨_,c,?_⟩
  rw [i]
  refine ⟨.inl ?_,fun _ => dominated h b (fun _ a => (bound (.inr ⟨_,a,rfl⟩)).trans y.le) _⟩
  unfold Letters at b;split at b
  · rw [b,←keep_cut w,u];rfl
  next v =>
    obtain ⟨z,d,rfl⟩ := b
    have cap := cap_le_min m g d₀ (List.take_prefix _ _) ((decompose h).2.2.2.resolve_left v) d
    rw [←cap_cut w,u,addCap];simp [above,cap.not_gt]

theorem strict_member (p : Permitted w) (h : RunSupport w t) (check : AnchorCheck w) :
    ∃ cs, Code t cs ∧ IsGreatest {v | UsedCut w v} (above w cs) := by
  obtain ⟨s,a,e⟩ := h
  rcases le_or_gt s.val (best w [1,2]) with y|y
  · exact from_material p a e y
  exact from_direct p a e y check

theorem strict_actual (p : Permitted w) (h : RunSupport w t) (check : AnchorCheck w) :
    ∃ cs, Code t cs ∧ IsGreatest {v | ActualCut w v} (above w cs) := by
  rw [cuts p];exact strict_member p h check

theorem strict_dominated (p : Permitted w) (h : RunSupport w t) (a : AnchorY w s)
    (y : s.val ≤ best w [1,2]) :
    ∃ cs, Code t cs ∧ IsGreatest {v | ActualCut w v} (above w cs) := by
  obtain ⟨r,b,f⟩ := h
  obtain rfl := a.unique b
  rw [cuts p];exact from_material p a f y

end R5ZYZone
