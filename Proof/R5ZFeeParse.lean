import R5ZFeeLocate
/-! 不取外部私段切口，直接从原表与主发出高度求出唯一的各份副列记录。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
noncomputable section
variable {A : Table} {q r d j x i m : ℕ} {H h g : Addr}
  {S T : List Word} {X U V Y : Word} {s : Symbol}

theorem copy_bound (p : LastPaid A r m H) (a : 0 < H.deg)
    (v : Quiet A q r ground (initial H r)) : records A (r+2) ≤ sep H r := by
  let L := entry (r+1) ground
  let K := entry r (initial H r)
  have c : ∀ u ∈ records A (r+2), u ≤ L := by
    intro u b
    have t := ((has u).mp b).bit
    have z := Table.lt t
    exact Prod.Lex.le_iff.mpr ((Nat.lt_succ_iff.mp z).lt_or_eq.imp_right
      (fun e => ⟨e,v.bottom (by change (ofLex u).1 = r+1 at e; rw [← e]; exact t)⟩))
  have l := sorted A (r+2)
  cases e : records A (r+2) with
  | nil => exact Projection.nilLe _
  | cons i T =>
    have m : i ∈ records A (r+2) := by rw [e];exact List.mem_cons_self
    rcases (c _ m).lt_or_eq with b|b
    · exact (show i::T < sep H r from List.Lex.rel b).le
    subst i
    have groundPaid : A ground (r+1) (r+2) := ((has _).mp m).bit
    apply List.cons_le_cons
    cases T with
    | nil => exact Projection.nilLe _
    | cons u V =>
      have y : u ∈ records A (r+2) := by rw [e];simp
      have b := (has u).mp y
      have f : (ofLex u).1 ≤ r := by
        by_contra! z
        have i : (ofLex u).1 = r+1 := by have := Table.lt b.bit;omega
        rw [e] at l
        exact ((List.pairwise_cons.mp l).1 _ List.mem_cons_self).not_ge
          (Prod.Lex.le_iff.mpr (.inr ⟨i.symm,ground_le (Table.valid b.bit)⟩))
      rcases f.lt_or_eq with t|t
      · exact (show u :: V < [K] from List.Lex.rel (Prod.Lex.lt_iff.mpr (.inl t))).le
      have t' : A (ofLex u).2 r (r+2) := by exact (t ▸ b.bit : col A (r+2) (ofLex u).2 r)
      have h : Loc A r (initial H r) := by
        rw [initial];split
        · exact Table.dest p.paid.1
        next f => exact Loc.after (Table.root p.paid.1) ((Addr.permits_iff (Table.pos p.paid.1)).mpr (by omega))
      rcases lt_or_ge (ofLex u).2 (initial H r) with z|z
      · exact (show u :: V < [K] from List.Lex.rel (Prod.Lex.lt_iff.mpr (.inr ⟨t,z⟩))).le
      have i := Table.lower t' h z
      have eq := le_antisymm (v.ended groundPaid i t') z
      have un : u = K := by unfold K entry;rw [← eq,← t,toLex_ofLex]
      have nil : V = [] := by
        cases V with
        | nil => rfl
        | cons j W =>
          have e' := (has j).mp (show j ∈ records A (r+2) by rw [e];simp)
          rw [e] at l
          have l' := (List.pairwise_cons.mp (List.pairwise_cons.mp l).2).1 _ List.mem_cons_self
          have y : (ofLex j).1 < r := by
            rcases Prod.Lex.lt_iff.mp l' with w|⟨w,k⟩
            · exact w.trans_eq t
            exact (k.not_ge (e'.top (by rw [w];exact b.bit))).elim
          exact ((e'.later y i).not_ge (v.ended groundPaid i e'.bit)).elim
      rw [nil,un]

theorem divide (s : Symbol) (U : Word) : ∃ V W, U = V ++ W ∧ (∀ a ∈ V, s < a) ∧
    ∀ b Z, W = b :: Z → b ≤ s := by
  induction U with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons a U ih =>
    rcases le_or_gt a s with l|l
    · exact ⟨[],_,rfl,by simp,by simp [l]⟩
    obtain ⟨V,W,rfl,v,w⟩ := ih
    exact ⟨a::V,W,rfl,List.forall_mem_cons.mpr ⟨l,v⟩,w⟩

theorem parse (a : ∀ b Z, U = b :: Z → b ≤ s) : ∃ S X, U = splice s S X ∧ Spread s S X := by
  suffices ∀ n, U.length ≤ n → ∃ S X, U = splice s S X ∧ Spread s S X from this _ le_rfl
  intro n
  induction n generalizing U with
  | zero => intro z;have : U = [] := by simpa using z
            exact ⟨[],U,rfl,⟨by simp,by simp [this]⟩⟩
  | succ n ih =>
    intro z
    cases U with
    | nil => exact ⟨[],[],rfl,⟨by simp,by simp⟩⟩
    | cons b W =>
      rcases (a b W rfl).eq_or_lt with rfl|f
      · obtain ⟨V,Y,rfl,v,w⟩ := divide b W
        obtain ⟨T,X,y,t⟩ := ih w (by simp at z;omega)
        exact ⟨V::T,X,by rw [splice_cons,y],⟨List.forall_mem_cons.mpr ⟨v,t.body⟩,t.exit⟩⟩
      exact ⟨[],_,rfl,⟨by simp,by simp [f]⟩⟩

theorem segment (p : LastPaid A r m H) (a : 0 < H.deg) (v : Quiet A q r ground (initial H r)) :
    ∃ S X, Segment A r H S X := by
  have e : ∀ b Z, after A (r+1) = b :: Z → b ≤ sep H r := by
    intro b Z y
    have l : 0 < (after A (r+1)).length := by rw [y];simp
    have t := real l
    simp only [y,List.getElem_cons_zero] at t
    exact t.trans_le (copy_bound p a v)
  obtain ⟨S,X,f,k⟩ := parse e
  exact ⟨S,X,f,k⟩

theorem Segment.unique (l : Segment A r H S X) (v : Segment A r H T Y) : S = T ∧ X = Y := by
  have e := l.split.symm.trans v.split
  have f := (l.well.unpack v.well).not.mp e.not_lt
  have g := (v.well.unpack l.well).not.mp e.not_gt
  have eq := le_antisymm (le_of_not_gt (not_or.mp g).1) (le_of_not_gt (not_or.mp f).1)
  exact ⟨eq,le_antisymm (le_of_not_gt fun y => g (.inr ⟨eq.symm,y⟩))
    (le_of_not_gt fun y => f (.inr ⟨eq,y⟩))⟩

/-- 未到组顶时实际取不到首副列的列，允许空片。 -/
def sections (A : Table) (r : ℕ) (H : Addr) : List Word := by
  classical
  exact if e : ∃ S X, Segment A r H S X then e.choose else []

theorem sections_spec (p : LastPaid A r m H) (a : 0 < H.deg) (v : Quiet A q r ground (initial H r)) :
    ∃ X, Segment A r H (sections A r H) X := by
  have e := segment p a v
  rw [sections,dif_pos e];exact e.choose_spec
end
end R5Z.Fee
