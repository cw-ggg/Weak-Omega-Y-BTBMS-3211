import R5ZSupportYAnchor
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5Z.Letter.SupportY
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
open R5Series.Figure.Affine (num num_take)
variable {A B C X : Table} {s t r u : Expr} {j i m L x a p n : ℕ} {d v w : Word}
variable {bs cs : Blocks}

theorem input_raw (y : t.val = 1 :: 2 :: d) (b : Double d) : Input t := by
  obtain ⟨w,z,k⟩ := b
  have a : len t = w.length+3 := by unfold len;rw [y,z];rfl
  have f : ∀ ⦃i⦄, 2 < i → i < len t → 4 < num t.val i := by
    intro i l b;rw [val_num b]
    apply k
    have h : t.val.drop 3 = w := by rw [y,z];rfl
    rw [←h];exact List.mem_drop_iff_getElem.mpr ⟨i-3,by change i-3+3 < len t;omega,by simp [Nat.add_sub_of_le l]⟩
  refine ⟨⟨⟨⟨_,y⟩,by rw [y,z];simp;exact fun h => (by decide : ¬4 < 1) (k _ h)⟩,by omega,?_⟩,by rw [y,z];rfl,f⟩
  intro i l w;rw [←val_num]
  rcases l.eq_or_lt with rfl|u
  · rw [y,z];exact le_rfl
  exact (f u w).le

def RunSupport (d : Word) (a : Expr) := ∃ r, AnchorY d r ∧ a.val = finish d (best d r.val)

theorem RunSupport.unique (p : RunSupport d s) (q : RunSupport d t) : s = t := by
  obtain ⟨a,f,y⟩ := p
  obtain ⟨b,g,z⟩ := q
  exact Subtype.ext (by rw [y,z,f.unique g])

theorem support_actual (p : Admissible (d :: bs)) : RunSupport d s ↔ Support d s := by
  have forward (a : Expr) (h : Support d a) : RunSupport d a := by
    obtain ⟨_,_,w,b,e⟩ := h
    exact ⟨_,anchor_min (input_raw w p.1.head) w b,e⟩
  obtain ⟨a,h,_⟩ := support_head p
  exact ⟨fun q => ((forward a h).unique q) ▸ h,forward s⟩

theorem actual_level (p : Admissible (d :: bs)) : RunSupport d s ↔ Level d s :=
  (support_actual p).trans (support_level p)

theorem actual_total (p : Admissible (d :: bs)) : ∃! s, RunSupport d s := by
  obtain ⟨a,b,_⟩ := support_head p
  have g := (support_actual p).mpr b
  exact ⟨a,g,fun _ q => q.unique g⟩

theorem actual_head (e : Epsilon s) (f : Entry s (d :: bs)) (h : DirectStrong s t) :
    RunSupport d (headWord t) := by
  obtain ⟨u,k,_⟩ := (loop_inverse e).mp h
  obtain ⟨r,y,z⟩ := f
  obtain rfl := (strong_total e).unique ((direct_strong e).mp h) ((direct_strong e).mp y)
  exact (actual_level (entry_spec e ⟨_,h,z⟩).2.2.2).mpr (letters_level u k ((direct_letters u).mp z))

def JoinY (bs : Blocks) (s : Expr) :=
  match bs with
  | [] => s.val = [1,2]
  | d :: tail => ∃ a, RunSupport d a ∧
      ((Jump a d ∧ s.val = a.val ++ tail.flatten) ∨ (¬Jump a d ∧ s.val = a.val ++ bs.flatten))

theorem join_actual (p : Admissible bs) : JoinY bs s ↔ Join bs s := by
  rw [←joins p]
  cases bs with
  | nil => rfl
  | cons => simp only [JoinY,JoinLetters,support_actual p]

def RestoreY (bs : Blocks) (s : Expr) := ∃ t, JoinY bs t ∧ Loop t s

theorem actual_unpack (p : Admissible bs) : RestoreY bs s ↔ Unpack bs s := by
  simp only [RestoreY,Unpack,join_actual p,assemble_join p]

theorem entry_actual (e : Epsilon s) (h : Entry s bs) : RestoreY bs s :=
  (actual_unpack (entry_spec e h).2.2.2).mpr (entry_unpack e h)

theorem actual_iff (p : Admissible bs) : RestoreY bs s ↔ Epsilon s ∧ Entry s bs :=
  (actual_unpack p).trans (unpack_iff p)

theorem actual_leaf (p : Admissible bs) : RestoreY bs s ↔ Leaf bs s :=
  (actual_iff p).trans leaf_inverse.symm

theorem actual_inverse (p : Admissible bs) : ∃! s, RestoreY bs s := by
  simp only [actual_iff p];exact entry_image.mp p

theorem actual_order (p : Admissible bs) (q : Admissible cs) (f : RestoreY bs s) (g : RestoreY cs t) :
    Before bs cs ↔ Dynamics.Lex s t :=
  unpack_order p q ((actual_unpack p).mp f) ((actual_unpack q).mp g)
end R5Z.Letter.SupportY
