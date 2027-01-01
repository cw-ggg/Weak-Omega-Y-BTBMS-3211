import R5ZPhysHistory

/-! 已定价的旧列在一次地址截断处的分解。名义前额由真行决定。
    当旧列还有实际相应时，整价前字不会消费掉截点以上的行。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan R5Z.BT R5Z.OY R5Z.OY.Physical
open OmegaY.Normalization.Scale (Table Addr Fits col last_on)
noncomputable section
variable {A : Table} {n x i m : ℕ} {fee : ℕ → Addr → Key} {ok : Addr → Prop} {h b : Addr}
  {U : OmegaY.Normalization.Scale.Column} {X Y : List ℕ} {C D P : List (Token Key)}

theorem no_after (v : Fits A n U) (a : Head U ok n i h) (lt : b < h) :
    Trace U n (fun g => ok g ∧ g ≤ b) [] := by
  refine .nil ?_
  intro j g _ k t
  obtain ⟨_,_,bit,last⟩ := last_on (P := U g) ⟨j,(v.shape t).2,t⟩
  have p := a.first v le_rfl
  exact (k.2.trans_lt lt).not_ge (p.2 k.1 ⟨bit,fun ⦃_⦄ y => last _ (v.shape y).2 y⟩)

theorem lowered (a : Head U ok n i h) (l : h ≤ b) :
    Head U (fun g => ok g ∧ g ≤ b) n i h :=
  ⟨a.lt,⟨a.allow,l⟩,a.bit,fun ⦃_ _⦄ z t => a.last z t.1,fun ⦃_⦄ z => a.least z.1⟩

theorem gross_desc (v : Fits A x U) (t : Trace U n ok X) : Desc (gross A fee ok X) := by
  induction t with
  | nil => simp [Desc,gross]
  | cons a _ ih => rw [gross_cons v a];exact credit_desc (by simp [Desc]) ih

theorem suffix_desc (s : Desc C) (e : C = credit P D) : Desc D := by
  rw [e] at s
  apply List.Pairwise.sublist _ s
  clear s e
  induction P with
  | nil => exact List.Sublist.refl _
  | cons a P ih =>
    cases D with
    | nil => exact List.nil_sublist _
    | cons y D =>
      rw [credit]
      split
      · exact List.Sublist.refl _
      exact List.Sublist.cons _ ih

def SplitAbove (A : Table) (fee : ℕ → Addr → Key) (n : ℕ) (U : OmegaY.Normalization.Scale.Column)
    (ok : Addr → Prop) (b : Addr) (C P : List (Token Key)) : Prop :=
  ∃ m X D, Trace U n (fun g => ok g ∧ b < g) (m::X) ∧
    Pricing A fee (fun g => ok g ∧ b < g) (m::X) D ∧ C = credit P D ∧
    ∀ s ∈ P, m ≤ (ofLex s).1

theorem split_first (t : Trace U n (fun g => ok g ∧ b < g) (m::X))
    (a : Head U ok n i h) : m ≤ i := by
  cases t with
  | cons w _ => exact a.last w.lt w.allow.1 w.bit

theorem nested_filter (h b : Addr) (ok : Addr → Prop) :
    (fun g => (ok g ∧ h < g) ∧ g ≤ b) = (fun g => (ok g ∧ g ≤ b) ∧ h < g) := by
  funext g; exact propext and_right_comm

theorem cut_filter (l : h ≤ b) (ok : Addr → Prop) :
    (fun g => (ok g ∧ h < g) ∧ b < g) = (fun g => ok g ∧ b < g) := by
  funext g;exact propext ⟨fun r => ⟨r.1.1,r.2⟩,fun r => ⟨⟨r.1,l.trans_lt r.2⟩,r.2⟩⟩

theorem split_start (v : Fits A n U) (a : Head U ok n i h) (lt : b < h)
    (t : Trace U n (fun g => ok g ∧ h < g) X) (p : Pricing A fee ok (i::X) C) :
    SplitAbove A fee n U ok b C [] := by
  have y : Head U (fun g => ok g ∧ b < g) n i h :=
    ⟨a.lt,⟨a.allow,lt⟩,a.bit,fun ⦃_ _⦄ l z => a.last l z.1,fun ⦃_⦄ z => a.least z.1⟩
  refine ⟨i,X,C,.cons y (by rwa [cut_filter lt.le]),?_,rfl,by simp⟩
  cases p with
  | last r g k =>
    obtain rfl := Option.some.inj (r.symm.trans (head_pick v a))
    exact .last (head_pick v y) g k
  | step r w =>
    obtain rfl := Option.some.inj (r.symm.trans (head_pick v a))
    exact .step (head_pick v y) (by rwa [cut_filter lt.le])

theorem split_gross (v : Fits A n U) (t : Trace U n ok X) (p : Pricing A fee ok X C) (b : Addr) :
    ∃ Y, Trace U n (fun g => ok g ∧ g ≤ b) Y ∧
      let P := gross A fee (fun g => ok g ∧ g ≤ b) Y
      C ≤ P ∨ SplitAbove A fee n U ok b C P := by
  induction t generalizing C with
  | nil e =>
    cases p
    exact ⟨[],.nil fun ⦃_ _⦄ l z => e l z.1,.inl le_rfl⟩
  | @cons ok i h X a t ih =>
    rcases le_or_gt h b with l|l
    · have g := lowered a l
      cases p with
      | last r _ k =>
        obtain rfl := Option.some.inj (r.symm.trans (head_pick v a))
        cases t with
        | nil e =>
          refine ⟨[i],.cons g (.nil fun ⦃_ _⦄ z y => e z ⟨y.1.1,y.2⟩),.inl ?_⟩
          rw [gross_cons v g];exact k
      | step r w =>
        obtain rfl := Option.some.inj (r.symm.trans (head_pick v a))
        obtain ⟨Y,u,e⟩ := ih w
        dsimp only at e
        rw [nested_filter] at u e
        refine ⟨i::Y,.cons g u,?_⟩
        dsimp only
        rw [gross_cons v g]
        rcases e with le|⟨m,Z,D,z,y,eq,k⟩
        · exact .inl ((credit_strict _).monotone le)
        rw [cut_filter l] at z y
        refine .inr ⟨m,Z,D,z,y,by rw [eq,credit_assoc (by simp [Desc])],?_⟩
        intro s f
        rcases credit_mem f with a'|a'
        · obtain rfl := List.mem_singleton.mp a';exact split_first z a
        exact k _ a'
    exact ⟨[],no_after v a l,.inr (split_start v a l t p)⟩

end
end R5Z.Phys
