import R5EpsColumn

/-! 普通侧首列后无空列和单裸头 1 的任意标准点可补同根双头。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global.Layers.Eps
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw
open R5PointAnchor (code bare duo child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
variable {x y z : Cut}

theorem enterB (a : DeepB x) (l : R x < R z) (e : (code x).columns <+: (code z).columns)
    (k : Dense (code z).columns.tail) : ∃ t, code t = (code x).snoc duo := by
  have b := Ordinary.long e l
  obtain ⟨_,u⟩ := a.1.1
  obtain ⟨r,h⟩ := e
  rw [← h,List.length_append] at b
  cases r with
  | nil => simp at b
  | cons d r =>
    rw [← h,List.tail_append_of_ne_nil (by rw [u];simp)] at k
    have f : ((code x).snoc d).columns <+: (code z).columns :=
      ⟨r,by rw [← h,Expr.columns,List.append_assoc];rfl⟩
    have j := R4Prefix.columns (R5PointAnchor.gen z) f
    obtain ⟨t,p,_⟩ := R5PointAnchor.of_path ((back a.2 (R4Prefix.generated (R5PointAnchor.gen z) j)
      (k d (List.mem_append_right _ (by simp)))).trans j)
    exact ⟨_,p⟩

theorem cross (a : DeepB x) (l : R x < R z) (e : (code x).columns <+: (code z).columns)
    (b : Expr) (d : Column) (n : ℕ) (v : Raw.fs (b.snoc d) n = some (code z))
    (gen : Generated (b.snoc d)) (ne : ¬ (code x).columns <+: (b.snoc d).columns) : ∃ t, code t = (code x).snoc duo := by
  have nope : ¬ (code x).columns <+: b.columns := fun k => ne (k.trans (List.prefix_append _ _))
  cases d with
  | nil => have q : b = code z := Option.some.inj v;rw [q] at nope;contradiction
  | snoc c p h =>
    obtain ⟨t,f,g⟩ := separate v
    have o : b.columns <+: (code z).columns := ⟨t,f.symm⟩
    have m := (List.prefix_or_prefix_of_prefix e o).resolve_left nope
    have d : b.columns ≠ [] := by
      intro emp
      have t := Scope.last_fits (Scope.ok_snoc.mp (Scope.generated_ok gen)).2
      have a0 : 0 < p := t.1
      have b0 : p < 0 + b.columns.length + 1 := t.2.1
      rw [emp,List.length_nil] at b0;omega
    obtain ⟨r,w⟩ := m
    have so := a.2
    rw [← w,List.tail_append_of_ne_nil d] at so
    have ok : Dense b.columns.tail := fun _ j => so _ (List.mem_append_left _ j)
    rcases g ok with u|u
    · apply enterB a l e
      rw [f,List.tail_append_of_ne_nil d]
      exact fun c v => (List.mem_append.mp v).elim (ok c) (u c)
    cases r with
    | nil => rw [List.append_nil] at w;exact (nope (by rw [w])).elim
    | cons j r =>
      obtain ⟨s,v⟩ := e
      rw [← w,List.append_assoc] at v
      have k := List.append_cancel_left (f.symm.trans v.symm)
      rw [k,List.cons_append,List.head?_cons] at u
      obtain ⟨c,eq,bad⟩ := u
      exact (bad (so c (List.mem_append_right _ (by simp [Option.some.inj eq])))).elim

theorem descend (a : DeepB x) (l : R x < R y) :
    (code x).columns <+: (code y).columns ∨ ∃ t, code t = (code x).snoc duo := by
  induction y using R5WEqualityWindow.orderF.wf.induction with
  | h y ih =>
    by_cases v : (code x).columns <+: (code y).columns
    · exact .inl v
    right
    have ne : code y ≠ .nil := fun e => l.not_ge ((R5PointAnchor.rank_nil e).trans_le bot_le)
    obtain ⟨n,s⟩ := R5PointAnchor.cofinal l
    rcases R5PointAnchor.split_word (code y) with t|⟨b,t⟩|h
    · contradiction
    · have q := R5PointAnchor.drop _ t n
      have j : ¬ (code x).columns <+: (code (child y n)).columns := by
        rw [q];exact fun e => v (by rw [t];exact e.trans (List.prefix_append _ _))
      rcases s.eq_or_lt with e|e
      · have k : x = child y n := by
          letI := R5WEqualityWindow.orderF
          rw [R5TriProbe.position,R5TriProbe.position] at e
          exact (Ordinal.typein_inj R5WReselectReview.below).mp e
        exact (j (by rw [k])).elim
      exact (ih _ (R5PointAnchor.prior ne n) e).resolve_left j
    have q := s.trans_lt (R5PointAnchor.increasing h (Nat.lt_succ_self n))
    rcases ih _ (R5PointAnchor.prior ne (n+1)) q with j|j
    · obtain ⟨b,c,p,k,t⟩ := h
      have g := R5PointAnchor.gen y
      have u := R5PointAnchor.fs y (n+1)
      rw [t] at g u v
      exact cross a q j _ _ _ u g v
    exact j

theorem ordinary (a : DeepB x) : ∃ t, code t = (code x).snoc duo := by
  obtain ⟨u,rfl⟩ := R5WEquality.iso.surjective x
  obtain ⟨k,e⟩ := u.property
  have l : R (R5WEquality.iso u) < R (R5TriProbe.node (k+1)) := by
    rw [R5HighIntegrate.rank,← (seed_room k).eq]
    exact (OmegaY.PTO.rho_le_path (s:=OmegaY.PTO.root k) (t:=u) e).trans_lt
      (OmegaY.PTO.b_strict (by omega))
  rcases descend a l with v|v
  · apply enterB a l v;rw [R5Series.Ord.node_eq];simp [Dense,Expr.columns,one,R5Series.Ord.slot,High,bare,R5Series.Ord.H]
  exact v

end R5Global.Layers.Eps
