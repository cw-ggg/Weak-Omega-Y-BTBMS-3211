import R5ZChainWord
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

theorem GL : G < L := Addr.tip_left _ (by decide : 0 < 4) _ _
theorem LH (d : ℕ) : L < hi d := bare_mono 4 (Nat.succ_pos d)
theorem locL (d : ℕ) : Loc (T d) 5 L := dest (Table.lower (fifth d).edge (Loc.head _ _ _) (LH d).le)

theorem G6 (d : ℕ) : T d G 5 6 := Table.lower (sixth_edge d) ((fifth d).locG (by decide)) (GL.trans (LH d)).le

theorem narrow {a : Addr} (b : Loc (T d) 5 a) (y : a ≤ L) : a = G ∨ a = L := by
  rcases b.atCol with p|⟨P,e,rfl,h⟩
  · rcases (fifth d).slots p with ⟨rfl,_⟩|⟨k,_,rfl,_⟩
    · exact .inl rfl
    exact .inr (le_antisymm y ((bare_mono 4).monotone (Nat.zero_le _)))
  rcases h with rfl|p
  · exact ((Addr.tip_left .sky (by decide : 4 < 5) 0 e).not_ge y).elim
  rcases (fifth d).slots p with ⟨rfl,_⟩|⟨k,_,rfl,_⟩
  · exact (Nat.not_lt_zero e b.valid.2.2).elim
  have z : e < k := b.valid.2.2
  exact ((Addr.lt_tip (Loc.head 4 0 (T d)).valid le_rfl
    (bare_mono 4 (lt_of_le_of_lt (Nat.zero_le e) z)) e).not_ge y).elim

theorem narrow_fee (w : Law (T d) W 9) :
    floorFee (T d) W 6 L = floorFee (T d) W 6 G + (d+3) := by
  have f := fifth d
  have o := code_order (Z d)
  have g := f.locG (by decide)
  have z := dest (base d).bit
  have y : W (L,5) + 0 = d+1+1 := f.weight o w (by decide) (Nat.zero_le _)
  have a : ∀ h i, (h,i) ∈ ({(L,5),(G,5)} : Finset Bit) ↔ i = 5 ∧ Loc (T d) 5 h ∧ h ≤ L := by
    intro h i;rw [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,Prod.mk.injEq]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨rfl,locL _,le_rfl⟩
      exact ⟨rfl,g,GL.le⟩
    rintro ⟨rfl,b,l⟩;exact (narrow b l).symm.imp (fun u => ⟨u,rfl⟩) (fun u => ⟨u,rfl⟩)
  have m : (L,5) ∉ ({(G,5)} : Finset Bit) := by simp [GL.ne']
  rw [floor_clip o (locL d) (LH d).le (sixth d),clip_fee o (locL d) le_rfl _ a,
    Finset.sum_insert m,Finset.sum_singleton,floor_clip o g (GL.trans (LH d)).le (sixth d),
    clip_G o g le_rfl,floor_clip o (show Loc (T d) 4 L from Loc.head _ _ _) (LH d).le f.form,
    (mid d).single f.link o w (by decide),floor_clip o z (GL.trans (LH d)).le f.form,
    clip_G o z le_rfl,split_fee w (by decide),show shell 4 = 1 by rfl]
  simp only [show 4+1 = (5 : ℕ) from rfl];omega

theorem upper_fee (w : Law (T d) W 9) : W (G,6) = H d := by
  have a := split_fee w (by decide : 6 < 9) G
  have v : fee W (col (T d) 6) + 1 = d+5+H d := actual_fee (by decide) (by change 6 < 9;decide) rfl w (by decide)
  have b : fee W (col (T d) 5) + 1 = d+5 := actual_fee (by decide) (by change 5 < 9;decide) rfl w (by decide)
  have g : Loc (T d) 5 G := (fifth d).locG (by decide)
  rw [floor_clip (code_order _) g (GL.trans (LH d)).le (sixth d),
    clip_G (code_order _) g le_rfl,split_fee w (by decide)] at a
  omega

theorem seventh_bounds (d : ℕ) : Dom (clip (T d) 6 L G) (col (T d) 7) 7 ∧
    Dom (col (T d) 7) (clip (T d) 6 .sky G) 7 := by
  obtain ⟨W,w⟩ := supply (T d) 9
  have o := code_order (Z d)
  have v : fee W (col (T d) 6) + 1 = d+5+H d := actual_fee (by decide) (by change 6 < 9;decide) rfl w (by decide)
  have b : fee W (col (T d) 7) + 1 = Vlast d := actual_fee (by decide) (by change 7 < 9;decide) rfl w (by decide)
  have r : Ready (T d) 7 (col (T d) 7) := ⟨(T d).fits _,fun _ e => o e⟩
  have g := dest (G6 d)
  unfold Vlast at b
  have := hb d
  constructor
  · apply fee_dom o (by decide) (by rw [code_n];change 7 ≤ 9;decide) w (by decide) (clip_ready o g GL.le) r
    rw [clip_G o g GL.le,narrow_fee w]
    have a := split_fee w (by decide : 6 < 9) G;omega
  apply fee_dom o (by decide) (by rw [code_n];change 7 ≤ 9;decide) w (by decide) r (clip_ready o g (Addr.le_sky _))
  rw [clip_G o g (Addr.le_sky _),floor_all (fun ⦃_ _⦄ _ => Addr.le_sky _),upper_fee w]
  unfold T at v;omega
end
end R5ZChain
