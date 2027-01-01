import R5ZChainBounds
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

variable {d : ℕ}

theorem seventh_tail : T d h 6 7 ↔ h = G := by
  obtain ⟨p,q⟩ := seventh_bounds d
  constructor
  · intro b
    have t : clip (T d) 6 .sky G h 6 := by
      by_contra v;obtain ⟨i,_,l,u,_⟩ := q (by decide) b v;omega
    exact le_antisymm ((clip_at h).mp t).2 (minG b)
  rintro rfl
  by_contra v
  obtain ⟨i,_,l,u,_⟩ := p (by decide) ((clip_at G).mpr ⟨dest (G6 d),le_rfl⟩) v;omega

theorem L6 (d : ℕ) : T d L 5 6 := Table.lower (sixth_edge d) (locL d) (LH d).le

theorem L7 (d : ℕ) : T d L 5 7 := by
  by_contra v
  obtain ⟨m,h,jm,t,s,z⟩ := (seventh_bounds d).1 (by decide : 5 < 7)
    ((clip_old (by decide : 5 < 6)).mpr ⟨L6 d,le_rfl⟩) v
  obtain rfl : m = 6 := by omega
  change T d h 6 7 at s;rw [seventh_tail] at s;subst h
  exact z ((clip_at G).mpr ⟨dest (G6 d),le_rfl⟩)

theorem seventh_low {a : Addr} (l : a ≤ L) (b : i < 6) : T d a i 7 ↔ T d a i 6 := by
  rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|y
  · exact ⟨fun p => Table.lower (L6 d) (loc p) l,fun p => Table.lower (L7 d) (loc p) l⟩
  rw [Table.branch (L6 d) y l,Table.branch (L7 d) y l]

theorem equal_floor {a : Addr} (l : a ≤ L) (v : G ≤ a) (W : Weight) :
    floorFee (T d) W 7 a = fee W (clip (T d) 6 a G) := by
  unfold floorFee fee;congr 1
  ext ⟨g,i⟩;rw [Finset.mem_filter,pieces_iff ((T d).fits _),
    pieces_iff (clip_ready (code_order _) (dest (G6 d)) v).1]
  change (T d g i 7 ∧ g ≤ a) ↔ _
  rcases lt_trichotomy i 6 with b|rfl|b
  · rw [clip_old b];exact and_congr_left fun z => seventh_low (z.trans l) b
  · rw [clip_at,seventh_tail]
    exact ⟨fun ⟨e,_⟩ => e.symm ▸ (show Loc (T d) 6 G ∧ G ≤ G from ⟨dest (G6 d),le_rfl⟩),
      fun ⟨p,y⟩ => ⟨le_antisymm y (Gmin p),y.trans v⟩⟩
  constructor
  · rintro ⟨p,_⟩;have := Table.lt p;omega
  rintro (⟨p,_⟩|⟨e,_⟩)
  · have := Table.lt p;omega
  omega

theorem G7 (d : ℕ) : T d G 6 7 := seventh_tail.mpr rfl

theorem eighth (d : ℕ) : col (T d) 8 = clip (T d) 7 L G := by
  obtain ⟨W,w⟩ := supply (T d) 9
  have v : fee W (col (T d) 7) + 1 = Vlast d := actual_fee (by decide) (by change 7 < 9;decide) rfl w (by decide)
  have g := dest (G7 d)
  have y := dest (G6 d)
  have a := split_fee w (by decide : 7 < 9) G
  rw [equal_floor GL.le le_rfl,clip_G (code_order _) y le_rfl] at a
  apply digit (v:=Vlast d+d+4) (by decide) (by change 8 < 9;decide) rfl w (by decide)
    (clip_ready (code_order _) g GL.le)
  rw [clip_G (code_order _) g GL.le,equal_floor le_rfl GL.le,clip_G (code_order _) y GL.le,narrow_fee w]
  unfold T at *;omega

theorem last_peak (d : ℕ) : (T d).Peak 8 L 5 := by
  constructor
  · change col (T d) 8 L 5;rw [eighth,clip_old (by decide : 5 < 7)]
    exact ⟨L7 d,le_rfl⟩
  intro a i b;change col (T d) 8 a i at b;rw [eighth] at b
  rcases b with ⟨p,l⟩|⟨_,_,l⟩
  · refine ⟨l,fun e => ?_⟩
    have := Table.lt p
    by_contra z;obtain rfl : i = 6 := by omega
    exact GL.ne' (e.symm.trans (seventh_tail.mp p))
  exact ⟨l.trans GL.le,fun e => ((l.trans_lt GL).ne e).elim⟩
end
end R5ZChain
