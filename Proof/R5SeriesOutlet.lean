import R5SeriesExitRun

/-! 把任一普通标准词接到双裸头后，所有空列的出口指向双裸头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5Series.Outlet
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw TBMSY.BTBMS.NER.Raw.Scope
open R5PointAnchor R5WReselectReview
open R5TriProbe (R)
noncomputable section
variable {a b x y t : Cut} {u : Exit}

def ext (p : Expr) := p.snoc duo
def attach (p s : Expr) : Expr := (ext p).append ((Exit.mk (p.columns.length+1)).word s)

theorem size (p : Expr) : (ext p).columns.length = p.columns.length+1 := by
  simp [ext,Expr.columns]

theorem step (z : Live (code x)) (eq : code y = attach (code a) (code x)) (n : ℕ) :
    code (child y n) = attach (code a) (code (child x n)) := by
  apply next_code
  rw [eq]
  exact (Exit.mk _).transport (spine_std x.val.property (live_std z).1 (live_std z).2)
    (Exit.ok_good (generated_ok (gen _))) z.ne (size _) (fs x n)

theorem live (z : Live (code x)) (eq : code y = attach (code a) (code x)) : Live (code y) := by
  obtain ⟨s,c,v,t,d⟩ := z
  rw [eq,d,attach,Exit.word,Exit.column,Expr.append_snoc]
  exact ⟨_,_,_,_,rfl⟩

theorem realized (z : Live (code x)) (eq : code y = attach (code a) (code x))
    (l : R t < R x) : ∃ b, R b < R y ∧ code b = attach (code a) (code t) := by
  obtain ⟨n,v⟩ := cofinal l
  have walk {k : Cut} (s : R t ≤ R k) (g : Generated (attach (code a) (code k))) :
      R4Prefix.Path (attach (code a) (code t)) (attach (code a) (code k)) := by
    induction k using R5WEqualityWindow.orderF.wf.induction with
    | h k ih =>
      rcases s.eq_or_lt with same|lt
      · have q : t = k := by
          letI := R5WEqualityWindow.orderF
          apply Ordinal.typein_injective below;rw [← R5TriProbe.position,← R5TriProbe.position,same]
        subst t;exact .refl
      have ne : code k ≠ .nil := fun e => by rw [rank_nil e] at lt; exact (not_lt_of_ge bot_le) lt
      obtain ⟨m,l⟩ := cofinal lt
      have p : R4Prefix.Path (attach (code a) (code (child k m))) (attach (code a) (code k)) := by
        rcases split_word (code k) with blank|⟨c,last⟩|h
        · contradiction
        · apply R4Prefix.columns g
          rw [drop _ last,last,attach,attach,Exit.word,Expr.append_snoc,Expr.columns]
          exact List.prefix_append _ _
        refine .single ⟨?_,m,?_⟩
        · obtain ⟨_,_,_,_,w⟩ := h
          simp [attach,w,Exit.word]
        exact (Exit.mk _).transport (spine_std k.val.property (live_std h).1 (live_std h).2)
          (Exit.ok_good (generated_ok (gen _))) h.ne (size _) (fs k m)
      exact (ih _ (prior ne _) l (R4Prefix.generated g p)).trans p
  have u := walk v (by rw [← step z eq n];exact gen _)
  rw [← step z eq n] at u
  obtain ⟨b,h,c⟩ := of_path u
  exact ⟨b,c.trans_lt (smaller (live z eq).ne _),h⟩

theorem no_empty (p : Expr) (w : Ready p.columns) (s : Expr) :
    ∃ a, (attach p s).columns = .nil :: a ∧ ∀ c ∈ a, c ≠ .nil := by
  obtain ⟨l,cs,h,k⟩ := w
  rw [attach,Expr.columns_append,ext,Expr.columns,Exit.cols,h]
  refine ⟨(cs ++ [duo]) ++ s.columns.map (Exit.mk _).column,rfl,?_⟩
  intro c m
  simp only [List.mem_append,List.mem_singleton,List.mem_map] at m
  rcases m with (m|rfl)|⟨a,_,rfl⟩
  · intro f;subst c
    have bad := k _ m 0 2 (by decide)
    contradiction
  · simp [duo]
  cases a <;> simp [Exit.column,Exit.z,bare]

theorem raised (j : ℕ) (f : Move) {x : Expr} {A i k} (g : OK A k i x) (l : 0 < k) :
    f.word (raise 1 j x) = raise 1 f.d (raise 1 j x) := by
  induction g with
  | nil => rfl
  | @snoc A k i b c _ host cells _ ih sub =>
    have ne : c ≠ .nil := by intro e;subst c;exact (not_le.mpr l) host
    have eq : f.column (raiseColumn 1 j c) = f.cells (raiseColumn 1 j c) := by
      cases c <;> first | contradiction | rfl
    rw [raise,Move.word,raise,ih l,eq]
    apply congrArg (Expr.snoc _);apply f.cells_map
    intro e h
    rw [raised_entries] at h
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    exact ⟨by have := (cells _ m).1;unfold Raw.raised bump;dsimp;split <;> omega,
      sub a m (Nat.succ_pos _)⟩

theorem clear {c : Column} (h : c ∈ (code y).columns) (ne : c ≠ .nil) : Clear c := by
  intro j w l
  have eq : (hook w l).column (raiseColumn 1 j c) = (hook w l).cells (raiseColumn 1 j c) := by
    cases c <;> first | contradiction | rfl
  rw [eq]
  apply Move.cells_map
  intro e t
  rw [raised_entries] at t
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp t
  obtain ⟨A,k,i,g,s⟩ := Exit.ok_good (generated_ok (gen y)) c h a m
  refine ⟨?_,raised _ _ g s⟩
  have pos : 0 < a.1 := by
    have p {A k i x} (q : OK A k i x) : c ∈ x.columns → 0 < a.1 := by
      induction q with
      | nil => simp [Expr.columns]
      | snoc _ _ f _ ih _ =>
        rw [Expr.columns,List.mem_append,List.mem_singleton]
        rintro (u|rfl)
        · exact ih u
        exact (f a m).1
    exact p (generated_ok (gen y)) h
  unfold Raw.raised bump;dsimp;split <;> omega

theorem ready (h : Ready (code a).columns) (e : code y = attach (code a) (code x)) :
    Ready (code y).columns := by
  obtain ⟨cs,q,f⟩ := no_empty _ h (code x)
  refine ⟨?_,cs,e ▸ q,fun c m => clear (y:=y) (by rw [e,q];simp [m]) (f _ m)⟩
  rw [e,attach,Expr.columns_append,List.length_append,size]
  have := h.1;omega

end
end R5Series.Outlet
