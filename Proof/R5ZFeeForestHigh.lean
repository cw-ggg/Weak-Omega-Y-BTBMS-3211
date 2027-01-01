import R5ZFeeForestJoint
/-! 用真实付款核对内头和末低片的切口。每个高孩子带进整棵真树。 -/
set_option autoImplicit false
set_option maxHeartbeats 2450000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {u v m i j x y z k d : ℕ} {L : List ℕ} {s t : Symbol} {U V : Word}

def Elevated (A : Table) (i x : ℕ) := ∃ h, A h i x ∧ ground < h

theorem high_iff (d : Direct A i x) : fence i < records A x ↔ Elevated A i x := by
  obtain ⟨g,k⟩ := d.1
  obtain ⟨r,l,_,_⟩ := cell_above k
  obtain ⟨a,T,p⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem l)
  have t := Outer.sorted A x
  rw [p] at t ⊢
  have q := (List.pairwise_cons.mp t).1
  have b := (has a).mp (by rw [p];exact List.mem_cons_self)
  constructor
  · intro e
    have f : entry i ground < a := by
      rcases List.cons_lt_cons_iff.mp e with c|⟨rfl,h⟩
      · exact c
      cases T with
      | nil => exact ((List.nil_lt_cons _ _).not_gt h).elim
      | cons b V => exact ((q b List.mem_cons_self).not_ge
          ((List.cons_lt_cons_iff.mp h).elim le_of_lt (fun z => z.1.le))).elim
    obtain ⟨r,w⟩ := (Prod.Lex.lt_iff.mp f).resolve_left (d.2 ⟨_,b.bit⟩).not_gt
    change i = (ofLex a).1 at r
    exact ⟨_,r.symm ▸ b.bit,w⟩
  rintro ⟨h,t,g⟩
  obtain ⟨z,e,c,f⟩ := cell_above t
  have y : entry i ground < z := Prod.Lex.lt_iff.mpr (c.lt_or_eq.imp_right (fun v => ⟨v,g.trans_le f⟩))
  rw [p] at e
  exact .rel (y.trans_le ((List.mem_cons.mp e).elim Eq.le (fun v => (q _ v).le)))

theorem Partition.high_end (o : A.Ordered) (p : Partition A u v i L) :
    ∃ z, i ≤ z ∧ z ≤ v ∧ (∀ a ∈ rows A i z, fence u < a) ∧ Exit (fence u) (rows A z v) ∧
      ∀ x ∈ L, Elevated A u x ↔ x < z := by
  induction p with
  | nil =>
    refine ⟨_,le_rfl,le_rfl,?_,?_,fun _ y => by contradiction⟩
    · simp [rows]
    intro _ _ e;simp [rows] at e
  | @cons i j L d r p ih =>
    have l := r.nonempty
    have y := l.trans_le p.bound
    by_cases h : fence u < records A i
    · obtain ⟨z,a,b,c,e,f⟩ := ih
      refine ⟨z,l.le.trans a,b,?_,e,?_⟩
      · rw [rows_split A l.le a,rows_cons l]
        intro x t
        rcases List.mem_append.mp t with v|v
        · exact (List.mem_cons.mp v).elim (fun a => a.symm ▸ h) (fun a => h.trans (rows_internal r _ a))
        exact c _ v
      intro x t
      rcases List.mem_cons.mp t with rfl|t
      · exact iff_of_true ((high_iff d).mp h) (l.trans_le a)
      exact f _ t
    refine ⟨i,le_rfl,y.le,by simp [rows],?_,?_⟩
    · intro _ _ e
      rw [rows_cons y] at e
      exact (List.cons.inj e).1 ▸ le_of_not_gt h
    intro x t
    rcases List.mem_cons.mp t with rfl|t
    · exact iff_of_false (mt (high_iff d).mpr h) (lt_irrefl _)
    rw [← p.list] at t
    obtain ⟨l0,_,f⟩ := roots_mem.mp t
    have v := l.trans_le l0
    have e := record_before o v (fun ⦃_ _⦄ y => (f.2 ⟨_,y⟩).trans_lt d.1.left)
    exact iff_of_false (fun a => h (((high_iff f).mpr a).trans_le e)) v.not_gt

theorem actual_cut (o : A.Ordered) (p : RootRange A (records A i) i j) :
    ∃ z, i < z ∧ z ≤ j ∧ (∀ a ∈ rows A (i+1) z, fence i < a) ∧ Exit (fence i) (rows A z j) ∧
      ∀ x, Direct A i x → x < j → (Elevated A i x ↔ x < z) := by
  obtain ⟨z,a,b,c,e,f⟩ := (partition o p).high_end o
  exact ⟨z,a,b,c,e,fun _ k y => f _ (roots_mem.mpr ⟨k.1.left,y,k⟩)⟩

theorem separate (a : ∀ x ∈ U, s < x) (b : Exit s V) (t : Symbol) :
    splitAt s (t :: (U ++ V)) = toLex (t::U,V) := by
  have h : high s (U++V) = U ∧ lowEnd s (U++V) = V := by
    induction U with
    | nil =>
      cases V with
      | nil => exact ⟨rfl,rfl⟩
      | cons z V => simp [high,lowEnd,(b _ _ rfl).not_gt]
    | cons z U ih =>
      have y := ih (fun _ t => a _ (List.mem_cons_of_mem _ t))
      unfold high lowEnd at *
      simp [a _ List.mem_cons_self,y]
  rw [splitAt,h.1,h.2]
end
end R5Z.Fee.Pieces.Forest
