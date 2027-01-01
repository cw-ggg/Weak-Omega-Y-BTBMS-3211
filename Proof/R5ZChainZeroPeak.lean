import R5ZChainZeroJump

/-! 零支及各个空宿主的最高地址与控制根。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZChain.HZY.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series (G minG)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho child)
open Segment
noncomputable section
local notation "B" => R5Series.board
variable {v : GeneratedExpr} {a i k : ℕ}

theorem seventh : col (T 0) 7 = clip (T 0) 6 .sky G := by
  obtain ⟨W,w⟩ := supply (T 0) 9
  have o := code_order (R5ZChain.Z 0)
  have g := dest (G6 0)
  apply digit (v:=21) (by decide) (by change 7 < 9;decide) rfl w (by decide)
    (clip_ready o g (Addr.le_sky _))
  rw [clip_G o g (Addr.le_sky _),floor_all (fun ⦃_ _⦄ _ => Addr.le_sky _),upper_fee w]
  have v : fee W (col (T 0) 6) + 1 = 13 := actual_fee (by decide) (by change 6 < 9;decide) rfl w (by decide)
  change fee W (col (T 0) 6) + 8 + 1 = 21;omega

theorem peak : (T 0).Peak 7 (hi 0) 5 := by
  constructor
  · change col (T 0) 7 _ _;rw [seventh,clip_old (by decide : 5 < 6)]
    exact ⟨sixth_edge _,Addr.le_sky _⟩
  intro g r h
  change col (T 0) 7 _ _ at h;rw [seventh] at h
  rcases h with ⟨b,_⟩|⟨_,_,l⟩
  · have u := Table.lt b
    change col (T 0) 6 _ _ at b;rw [sixth] at b
    exact ⟨b.elim And.right (fun z => z.2.2),fun _ => by omega⟩
  have t := l.trans_lt (GL.trans (LH 0));exact ⟨t.le,fun e => (t.ne e).elim⟩

def Exposed (v : GeneratedExpr) (a : ℕ) := (B v).n = a+1 ∧ (B v).Peak a (hi 0) 5

theorem root : Exposed (branch 0 0) 7 := by
  rw [Exposed,R5Series.board,board,tilesAt,R5Series.term_zero]
  exact ⟨by rw [take_n,T,code_n];rfl,⟨take_bit.mpr ⟨by decide,peak.bit⟩,fun e => peak.high (take_bit.mp e).2⟩⟩

theorem endpoint (e : Drain k (row 0 (i+1)) 7 v a) : Exposed v a := by
  have c : col (B v) a = col (T 0) 7 := by
    rw [e.data.2.2.1,row,Blocks.board_eq]
    have q : (Blocks.B 0 (i+1)).take 8 = B (branch 0 0) := by
      rw [Blocks.B,R5Series.term_cut _ _ (by decide),← R5Series.term_zero (Blocks.pk 0),← Blocks.B,
        ← Blocks.board_eq]
      have u : child (left 0) 0 = branch 0 0 := Subtype.ext (Subtype.ext ((Blocks.zero 0).trans zero_words.1.symm))
      rw [u]
    rw [← (take_same (Blocks.B 0 (i+1)) 8).colEq (by decide : 7 < 8),q,R5Series.board,board,tilesAt,R5Series.term_zero]
    exact (take_same _ _).colEq (by decide)
  exact ⟨e.data.2.1,⟨show col (B v) a _ _ by rw [c];exact peak.bit,
    fun h => peak.high (show col (T 0) 7 _ _ by rw [← c];exact h)⟩⟩
end
end R5ZChain.HZY.Zero
