import R5ZFeeStarPacket
/-! 从落点所在的一个发出点判定当前组。只在新旧末价都没有开足时检查私段。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection Fee Fee.Pieces OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {x q d i j t : ℕ} {g h H P G : Addr} {a b : Row}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus : ℕ → Prop} {s : ℕ → Material γ β ν}
local notation "μ" => push q d

def Still (A B : Table) (q d : ℕ) := ∀ ⦃i⦄, q < i → B.BelowCol i (q+d) → A.BelowCol i (q+d)

theorem still_of_virtual {p : A.Peak (q+d) H q} (v : Virtual p B) : Still A B q d := by
  rintro i y ⟨g,b⟩
  exact ⟨_,((p.right_iff y.le).mp ((v.start (Nat.lt_succ_self _)).mp b)).1⟩

theorem Window.final_main (w : Window A B q d (P.tip q t)) (f : Still A B q d)
    (e : Scope B q i (q+d)) (k : i < q+d) :
    Scope B (q+d) (i+d) (q+d+d) ∧ ∃ H, main B i (P.tip q 0) = some H ∧ t < H.deg ∧
    main B (i+d) (P.tip (q+d) 0) = some (H.map (μ)) ∧
    (Continued B (i+d) (H.map (μ)) ↔ Continued B i H) := by
  have r : Direct A q i := by
    have c : ∀ j, A.BelowCol j i ↔ B.BelowCol j i := fun _ => exists_congr fun _ => w.same k
    simpa only [Direct,c] using e.1
  have b := r.1.left
  have y := Nat.lt_succ_of_lt k
  have a := (direct w.slide y b q).mpr r
  rw [push_at] at a
  have v := (below w.slide (Nat.lt_succ_self _) w.last.earlier i).mpr
    (f b (e.2.resolve_left k.ne))
  rw [push_right b.le] at v
  obtain ⟨g,u,z⟩ := w.over r k.le
  have loc := Table.loc w.top.bit
  obtain ⟨H,m,l⟩ := main_rises e.1 loc ((w.same k).mp u) z
  refine ⟨⟨a,.inr v⟩,H,m,l,?_,?_⟩
  · have n := main_move w.slide y b (h:=P.tip q 0) (by simp) rfl
    rw [Addr.map_tip,map_left loc.valid.1 loc.valid.2.1,push_at,← same_main w.same k,m] at n
    exact n
  rw [continues w.slide y b]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => w.same k

/-- 这里只列一个未开足的发出者所需的副列和末格形状。 -/
def LastPiece (B : Table) (q d : ℕ) (g : Addr) (plus : ℕ → Prop) (s : ℕ → Material γ β ν) :=
  ∀ ⦃i P t H⦄, g = Addr.tip P q t → Scope B q i (q+d) → i < q+d →
    main B i (P.tip q 0) = some H → ¬ Continued B i H → ¬ plus (i+d) →
    ¬ plus i ∧ (∀ ⦃h j⦄, q ≤ j → B h j (q+d) → h ≤ P.tip q 0) ∧ s (i+d) = extra (s i)

theorem Window.activate (w : Window A B q d (P.tip q t)) (f : Still A B q d)
    (l : x ≤ q+d) (c : CopyAt A B q d x) (r : GroupAt A B x q d a b P G)
    (endB : B.n = q+d+d+1) (e : Scope B q i (q+d)) (u : (sheet plus s).Accepted B)
    (v : (sheet plus s).Siblings B) (z : LastPiece B q d (P.tip q t) plus s) :
    let M := sheet plus s
    Current (testAfter (M.packet i)) B q d t M.name (posted M B (x+d)) P G a.2 (move q d b) := by
  let M := sheet plus s
  have live : Live M B (q+d) := fun ⦃i _ _⦄ _ _ _ _ => bill_pos (s i)
  rcases (e.2.elim Eq.le (fun h => h.left.le)).eq_or_lt with k|k
  · subst i;exact w.direct_current e.1 c l r live _
  obtain ⟨o,H,m,bnd,m',con⟩ := w.final_main f e k
  have old : M.old B (q+d) (P.tip q 0) = M.issue B i (P.tip q 0) := by
    rw [Sheet.old,Addr.q_tip,cover_some.mpr e]
  by_cases sat : Continued B (i+d) (H.map (μ)) ∨ M.plus (i+d)
  · refine w.current_open r l endB v o u c (k:=H.deg-1) (by omega) ?_ ?_ _
    · have y := Sheet.old_limit u (q+d) (P.tip q 0)
      rw [old,Sheet.issue,m] at y ⊢
      exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,y⟩)
    rw [Sheet.issue,m']
    simp only [Addr.deg_map,Addr.q_tip];rw [if_pos sat]
  obtain ⟨h1,h2⟩ := not_or.mp sat
  have n := mt con.mpr h1
  obtain ⟨off,ceil,price⟩ := z rfl e k m n h2
  refine w.current_private r l endB v o c ceil (k:=H.deg-1) ?_ (bill_grows (s i)) ?_
  · rw [old,Sheet.issue,m];simp only;rw [if_neg (not_or.mpr ⟨n,show ¬ M.plus i from off⟩)]
  rw [Sheet.issue,m']
  simp only [Addr.deg_map];rw [if_neg sat]
  change _ ≤ lowFee _ (Pieces.bill (s (i+d)))
  rw [price]
end R5Z.Failure.FeeStar
