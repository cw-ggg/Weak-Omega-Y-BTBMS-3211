import R5ZChainCrown
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZChain
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics
open R5Series (G minG)
noncomputable section
open scoped Classical
variable {A B : Table} {x i j r m n : ℕ} {h g : Addr} {U V : Column} {W : Weight}

def H (d : ℕ) := crown (d+1)
def Vlast (d : ℕ) := d+5+2*H d-2*d
def word (d : ℕ) := [1,d+3,H d,H d+1,2,d+5,d+5+H d,Vlast d,Vlast d+d+4]

theorem hb (d : ℕ) : 4*d+7 ≤ H d := by have z := crown_bound (d+1);unfold H;omega

def Z (d : ℕ) : Expr := ⟨word d,.inr ⟨_,rfl,by
  have := hb d
  simp [Vlast];omega⟩⟩

abbrev T (d : ℕ) := code (Z d)
abbrev hi (d : ℕ) := bare 4 (d+1)
abbrev L := bare 4 0
variable {d : ℕ}

theorem empty_fee (W : Weight) (A : Table) : fee W (col A 0) = 0 := by
  have e : pieces (col A 0) = ∅ := by
    ext p;rw [pieces_iff (A.fits _)];simp only [Finset.notMem_empty,iff_false]
    exact fun b => Nat.not_lt_zero _ (Table.lt b)
  rw [fee,e,Finset.sum_empty]

theorem zero_anchor (A : Table) : Anchor A 0 := fun ⦃_ _⦄ p => (Nat.not_lt_zero _ (Table.lt p)).elim

theorem first (d : ℕ) : Stem (T d) 0 (d+1) := by
  obtain ⟨W,w⟩ := supply (T d) 9
  have b : 0 ≠ 0 → T d G 0 0 := fun u => (u rfl).elim
  refine ⟨zero_anchor _,b,digit (v:=d+3) (by decide) (by exact Nat.succ_lt_succ (by decide : 0 < 8)) rfl w
    (by decide) (clip_ready (code_order _) (Loc.head _ _ _) le_rfl) ?_⟩
  rw [(zero_anchor _).single b (code_order _) w (by decide),empty_fee];simp [shell]

theorem second (d : ℕ) : col (T d) 2 = clip (T d) 1 (bare 0 (d+1)) (bare 0 (d+1)) := by
  obtain ⟨W,w⟩ := supply (T d) 9
  apply digit (v:=H d) (by decide) (by change 2 < 9;decide) rfl w (by decide)
    (clip_ready (code_order _) (dest (first d).edge) le_rfl)
  have a := actual_fee (x:=1) (v:=d+3) (by decide) (by change 1 < 9;decide) rfl w (by decide)
  rw [(first d).double (code_order _) w (by decide)]
  simp only [shell,if_true,Nat.zero_mul,H];change fee W (col (T d) (0+1)) + 1 = d+3 at a;omega

theorem second_edge (d : ℕ) : T d (bare 0 (d+1)) 1 2 := by
  change col (T d) 2 _ _;rw [second,clip_at];exact ⟨dest (first d).edge,le_rfl⟩

theorem third (d : ℕ) : col (T d) 3 = clip (T d) 2 G G := by
  obtain ⟨W,w⟩ := supply (T d) 9
  have b : Loc (T d) 2 G := dest (Table.lower (second_edge d)
    (dest (Table.lower (first d).edge (Loc.head _ _ _) ((bare_mono 0).monotone (Nat.zero_le _)) )) ((bare_mono 0).monotone (Nat.zero_le _)))
  apply digit (v:=H d+1) (by decide) (by change 3 < 9;decide) rfl w (by decide)
    (clip_ready (code_order _) b le_rfl)
  rw [clip_G (code_order _) b le_rfl,split_fee w (by decide)]
  exact congrArg Nat.succ (actual_fee (x:=2) (v:=H d) (by decide) (by change 2 < 9;decide) rfl w (by decide))

theorem third_edge (d : ℕ) : T d G 2 3 := by
  change col (T d) 3 _ _;rw [third,clip_at]
  exact ⟨dest (Table.lower (second_edge d)
    (dest (Table.lower (first d).edge (Loc.head _ _ _) ((bare_mono 0).monotone (Nat.zero_le _))))
    ((bare_mono 0).monotone (Nat.zero_le _))),le_rfl⟩

theorem toRoot (d : ℕ) (i : ℕ) (a : 0 < i) (b : i < 4) : T d G 0 i := by
  have p := Table.lower (first d).edge (Loc.head _ _ _) ((bare_mono 0).monotone (Nat.zero_le _))
  have q := Table.trans p (second_edge d) ((bare_mono 0).monotone (Nat.zero_le _))
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl
  · exact p
  · exact q
  exact Table.trans q (third_edge d)

theorem base (d : ℕ) : (T d).Peak 4 G 0 := by
  let U : Column := fun a i => a = G ∧ i = 0
  have dom : ∀ i, i < 4 → Dom U (col (T d) i) i := by
    rintro i l j a u ⟨rfl,rfl⟩ y;exact (y (toRoot d i u l)).elim
  have b : Ready (T d) 4 U := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,dom⟩
    · rintro a i ⟨rfl,rfl⟩;exact ⟨Loc.head _ _ _,by decide⟩
    · rintro a i g t ⟨rfl,rfl⟩ z;exact (Nat.not_lt_zero _ z).elim
    · rintro a i g ⟨rfl,rfl⟩ e z;exact ⟨le_antisymm z (Gmin e),rfl⟩
    · exact (Set.finite_singleton G).subset (fun a v => v.choose_spec.1)
    rintro a i ⟨rfl,rfl⟩;exact dom _ (by decide)
  obtain ⟨W,w⟩ := supply (T d) 9
  have f : pieces U = {(G,0)} := by
    ext ⟨a,i⟩;rw [pieces_iff b.1,Finset.mem_singleton,Prod.mk.injEq]
  have c : col (T d) 4 = U := by
    apply digit (v:=2) (by decide) (by change 4 < 9;decide) rfl w (by decide) b
    rw [fee,f,Finset.sum_singleton,(zero_anchor _).Gweight w (by decide)]
  constructor
  · change col (T d) 4 G 0;rw [c];exact ⟨rfl,rfl⟩
  intro a i p;change col (T d) 4 a i at p;rw [c] at p;exact ⟨p.1.le,fun _ => p.2.le⟩

theorem mid (d : ℕ) : Anchor (T d) 4 := by
  intro a i p;have e := le_antisymm ((base d).high p).1 (minG p)
  exact ⟨e,Nat.eq_zero_of_le_zero (((base d).high p).2 e)⟩

theorem fifth (d : ℕ) : Stem (T d) 4 (d+1) := by
  obtain ⟨W,w⟩ := supply (T d) 9
  have b : 4 ≠ 0 → T d G 0 4 := fun _ => (base d).bit
  have a : fee W (col (T d) 4) + 1 = 2 := actual_fee (by decide) (by change 4 < 9;decide) rfl w (by decide)
  refine ⟨mid _,b,digit (v:=d+5) (by decide) (by change 5 < 9;decide) rfl w
    (by decide) (clip_ready (code_order _) (Loc.head _ _ _) le_rfl) ?_⟩
  rw [(mid _).single b (code_order _) w (by decide),show shell 4 = 1 by rfl];omega

theorem sixth (d : ℕ) : col (T d) 6 = clip (T d) 5 (hi d) (hi d) := by
  obtain ⟨W,w⟩ := supply (T d) 9
  apply digit (v:=d+5+H d) (by decide) (by change 6 < 9;decide) rfl w (by decide)
    (clip_ready (code_order _) (dest (fifth d).edge) le_rfl)
  have a : fee W (col (T d) (4+1)) + 1 = d+5 :=
    actual_fee (by decide) (by change 5 < 9;decide) rfl w (by decide)
  rw [(fifth d).double (code_order _) w (by decide),show shell 4 = 1 by rfl,Nat.one_mul,H];omega

theorem sixth_edge (d : ℕ) : T d (hi d) 5 6 := by
  change col (T d) 6 _ _;rw [sixth,clip_at];exact ⟨dest (fifth d).edge,le_rfl⟩
end
end R5ZChain
