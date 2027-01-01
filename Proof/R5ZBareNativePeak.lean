import R5ZBareNativeWindow
/-! 4 列只公开最低两行。末数 9 有紧邻峰，减峰恰好产生一条新零次行。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZBareNative
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series R5Series.Grid
open R5ZChain hiding H board
open OmegaY.Expansion.Dynamics (GeneratedExpr)
noncomputable section
open scoped Classical
variable {B : Table} {g : Addr} {W : Weight}

theorem edges (v : Window B) {i : ℕ} : B g i 6 → g = G ∨ g = H :=
  fun e => (v.stamp.limit e).imp And.left And.left

theorem local6 (v : Window B) : Loc B 6 g ↔ g = G ∨ g = H ∨ ∃ d, g = bare 6 d := by
  constructor
  · intro u
    rcases u.atCol with h|⟨P,k,rfl,rfl|h⟩
    · exact (edges v h).imp id Or.inl
    · exact .inr (.inr ⟨k,rfl⟩)
    rcases edges v h with rfl|rfl <;> exact (Nat.not_lt_zero _ u.valid.2.2).elim
  rintro (rfl|rfl|⟨d,rfl⟩)
  · exact dest v.stamp.low
  · exact dest v.stamp.high
  exact Loc.head _ _ _

theorem add_fee (v : Window B) (w : Law B W 8) (o : B.Ordered) :
    fee W (clip B 6 (bare 6 1) (bare 6 1)) = fee W (col B 6) + 5 := by
  have l : H < bare 6 0 := Addr.tip_left _ (by decide : 2 < 6) _ _
  have y : bare 6 0 < bare 6 1 := bare_mono _ (by decide)
  have z : ∀ ⦃g i⦄, B g i 6 → g ≤ H := fun ⦃_ _⦄ e => (v.stamp.peak.high e).1
  have a (g : Addr) (h : H ≤ g) : W (g,6) = 1 := by
    have b := split_fee w (by decide : 6 < 8) g
    rw [floor_all (fun ⦃_ _⦄ e => (z e).trans h)] at b;omega
  have b : W (G,6) = 2 := by
    have e : (pieces (col B 6)).filter (fun p => G < p.1) = {(H,2)} := by
      ext ⟨g,i⟩;rw [Finset.mem_filter,pieces_iff (B.fits _),Finset.mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨h,t⟩
        obtain rfl := (edges v h).resolve_left t.ne'
        exact ⟨rfl,((v.stamp.peak.high h).2 rfl).antisymm (Table.le h)⟩
      rintro ⟨rfl,rfl⟩;exact ⟨v.stamp.high,GH⟩
    have c := split_fee w (by decide : 2 < 8) H
    rw [floor_all (fun ⦃_ _⦄ r => (v.cross (Table.lt r) le_rfl r).1.trans_le GH.le)] at c
    rw [w (by decide : 6 < 8),e,Finset.sum_singleton];omega
  let s : Finset Bit := {(G,6),(H,6),(bare 6 0,6),(bare 6 1,6)}
  have mem (g : Addr) (i : ℕ) : (g,i) ∈ s ↔ i = 6 ∧ Loc B 6 g ∧ g ≤ bare 6 1 := by
    simp only [s,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,local6 v]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨rfl,.inl rfl,(GH.trans (l.trans y)).le⟩
      · exact ⟨rfl,.inr (.inl rfl),(l.trans y).le⟩
      · exact ⟨rfl,.inr (.inr ⟨_,rfl⟩),y.le⟩
      exact ⟨rfl,.inr (.inr ⟨_,rfl⟩),le_rfl⟩
    rintro ⟨rfl,rfl|rfl|⟨d,rfl⟩,b'⟩
    · exact .inl ⟨rfl,rfl⟩
    · exact .inr (.inl ⟨rfl,rfl⟩)
    have t := (bare_mono _).le_iff_le.mp b'
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> simp
  rw [clip_fee o (show Loc B 6 (bare 6 1) from Loc.head _ _ _) le_rfl s mem,
    floor_all (fun ⦃_ _⦄ e => (z e).trans (l.trans y).le)]
  have eq : s.sum W = 5 := by
    simp only [s,Finset.sum_insert (by decide : (G,6) ∉ ({(H,6),(bare 6 0,6),(bare 6 1,6)} : Finset Bit)),
      Finset.sum_insert (by decide : (H,6) ∉ ({(bare 6 0,6),(bare 6 1,6)} : Finset Bit)),
      Finset.sum_insert (by decide : (bare 6 0,6) ∉ ({(bare 6 1,6)} : Finset Bit)),
      Finset.sum_singleton,b,a H le_rfl,a _ l.le,a _ (l.trans y).le]
    rfl
  rw [eq]

theorem peak : ∃ s : GeneratedExpr, Window (board s) ∧ (board s).Peak 7 (bare 6 1) 6 ∧
    ∃ K, s.val.val = [1,K+4,2,5,8,10,4,9] := by
  obtain ⟨s,v,f,g,num⟩ := window
  obtain ⟨W,w⟩ := supply (board s) 8
  have l : len s.val = 8 := (code_n _).symm.trans v.size
  have a := actual_fee (s:=s.val) (by decide) (by omega : 6 < len s.val) f w (by decide)
  have u : Loc (board s) 6 (bare 6 1) := Loc.head _ _ _
  have h := digit (s:=s.val) (by decide) (by omega : 7 < len s.val) g w (by decide)
    (clip_ready (code_order _) u le_rfl) (by rw [add_fee (B:=code s.val) v w (code_order _),Nat.add_right_comm,a])
  refine ⟨_,v,RankBridge.adjacent_peak h ?_,num⟩
  change col (code s.val) 7 _ _;rw [h,clip_at];exact ⟨u,le_rfl⟩

theorem down (v : Window B) (p : B.Peak 7 (bare 6 1) 6) : p.down.Peak 7 (bare 6 0) 6 := by
  refine ⟨p.edge_iff.mpr ⟨Loc.head _ _ _,bare_mono _ (by decide)⟩,?_⟩
  intro g i h
  have e := Nat.le_of_lt_succ (Table.lt h)
  refine ⟨?_,fun _ => e⟩
  rcases e.eq_or_lt with rfl|e
  · obtain ⟨u,f⟩ := p.edge_iff.mp h
    rcases (local6 v).mp u with rfl|rfl|⟨d,rfl⟩
    · exact (Addr.tip_left _ (by decide : 0 < 6) _ _).le
    · exact (Addr.tip_left _ (by decide : 2 < 6) _ _).le
    exact (bare_mono _).monotone (Nat.le_of_lt_succ ((bare_mono _).lt_iff_lt.mp f))
  exact (v.stamp.peak.high ((p.left_iff e).mp h)).1.trans (Addr.tip_left _ (by decide : 2 < 6) _ _).le
end
end R5ZBareNative
