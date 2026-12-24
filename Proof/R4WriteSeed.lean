import R4WriteFirst

/-! The literal seed `A_D` is generated in every dimension, including zero. -/
set_option autoImplicit false
namespace WeakE.Cover.Write.Seed
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw KCheck.UnderK.Second
open LetterHeight (pile pile_succ)
open R4Prefix (generated inner_erase)

/-- All coordinates after the first, in decreasing order of level. -/
def stars (D : Nat) : List Letter := List.ofFn fun i : Fin D => star (D-(i.val+1))

theorem stars_succ (D : Nat) : stars (D+1) = star D :: stars D := by
  rw [stars,List.ofFn_succ,stars]
  simp [Nat.succ_sub_succ_eq_sub]

theorem cap_eq (D : Nat) : code (cap D) = LetterHeight.atom D 0 :: stars D := by
  rw [code,List.ofFn_succ,stars]
  congr 1

theorem star_height (D : Nat) : height 1 (star D) = pile 1 (D+1) :=
  (LetterBridge.height_eq _ _).trans (LetterHeight.star 1 D)

/-- `P` is an arbitrary earlier shell, including the rewritten first head. -/
theorem stars_split (P : Column) (D z k : Nat) (hz : z ≤ 2) (hk : 0 < k)
    (g : Generated (outer P ((pile 1 (D+1)).snoc (two 2 z)))) :
    Path (one.snoc (TBMS.Floor.refine P 1 (List.replicate k (pile 1 (D+1)))))
      (outer P ((pile 1 (D+1)).snoc (two 2 z))) := by
  have path : Steps (outer P ((pile 1 (D+1)).snoc (bare 2)))
      (outer P ((pile 1 (D+1)).snoc (two 2 z))) := by
    exact inner_erase (b:=one) (P:=P) (p:=1) (h:=pile 1 (D+1)) (c:=bare 2) (r:=z) g
      (by simp [bare]) (by simp [R4Prefix.Naked,bare,Column.entries]) hz
  exact .head' ⟨active _ _,_,LetterHeight.special one P 0 (pile 1 (D+1)) k hk⟩ path

/-- For each nonfinal star make two copies. The second copy is the input for
the next lower star. The last star is made only once. -/
theorem stars_path (P : Column) (D z : Nat) (hz : z ≤ 2)
    (g : Generated (outer P ((pile 1 (D+1)).snoc (two 2 z)))) :
    Path (one.snoc (put 1 0 P (stars (D+1))))
      (outer P ((pile 1 (D+1)).snoc (two 2 z))) := by
  induction D generalizing P z with
  | zero =>
    rw [stars_succ]
    change Path (one.snoc (P.snoc 1 (height 1 (star 0)))) _
    rw [star_height]
    exact stars_split P 0 z 1 hz (by decide) g
  | succ D ih =>
    let Q := P.snoc 1 (pile 1 (D+2))
    have step : Path (outer Q (pile 1 (D+2))) _ := stars_split P (D+1) z 2 hz (by decide) g
    conv at step => lhs; rw [pile_succ 1 (D+1)]
    rw [stars_succ,put,List.foldl_cons,star_height]
    exact (ih Q 2 le_rfl (generated g step.to_reflTransGen)).trans step

/-- Genuine path to the exact concrete row in `SeedTarget`. -/
theorem seed_path (D : Nat) : Path (A_D D) (Fn D) := by
  rw [A_D,cap_eq,seedRow,List.foldl_cons,LetterBridge.height_eq 1 (LetterHeight.atom D 0)]
  change Path (one.snoc (put 1 0 (row 1 (fin D)) (stars D))) (Fn D)
  cases D with
  | zero => exact .single ⟨by simp [Fn,wrap],1,LetterHeight.from_star 0⟩
  | succ d =>
    have start : Path (outer (row 1 (fin (d+1))) (fin (d+1))) (Fn (d+1)) :=
      first_split _ 2 (Nat.succ_pos _) (by decide)
    exact (stars_path _ d 1 (by decide)
      (generated (generatedFn _) start.to_reflTransGen)).trans start

theorem generated_A_D (D : Nat) : Generated (A_D D) :=
  generated_of_path (seed_path D).to_reflTransGen

def point (D : Nat) : Segment := seedTarget (generated_A_D D)

theorem covers_A_D (D : Nat) :
    Covers D (OmegaY.Expansion.Dynamics.diagram (OmegaY.PTO.root D).val) (point D) :=
  seed_covers (generated_A_D D)

theorem seed_interval {D : Nat} (pos : 0 < D) :
    prior (layer (D-1)) (point D) ∧ prior (point D) (layer D) ∧
    Label D (OmegaY.PTO.root D) (point D) :=
  ⟨Fn_pred_lt_A_D pos, seed_below (generated_A_D D)⟩

/-- Direct application of the word writer. Besides the clean seed it gives the
second endpoint with the same-parent bare control, useful for the next cut. -/
theorem write_seed (split : SplitAt one 0) (D : Nat) :
    Path (A_D D) (Fn D) ∧
    Path (one.snoc ((seedRow (code (cap D))).snoc 1 .nil)) (Fn D) := by
  have e : Fn D = source one 0 .nil (star D) := by
    rw [source,show one.columns.length = 1 from rfl,star_height]; rfl
  have h : Active one 0 .nil (star D) :=
    ⟨⟨layer D,e,layer_shape _⟩,⟨[],.nil⟩,by decide,fun _ => rfl,Or.inl rfl⟩
  have ok : ∀ z ∈ code (cap D), Valid 1 z := by
    obtain ⟨s,_,eq,r⟩ := LetterBridge.decompose (A_D_reads D)
    rw [eq]
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    exact r.good t ht
  have small : ∀ z ∈ code (cap D), z < star D := by
    have hd := code_desc (cap D)
    have lt := cap_lt_star D
    rw [cap_eq] at hd lt ⊢
    have first := (List.cons_lt_cons_iff.mp lt).resolve_right (fun t => List.not_lt_nil _ t.2)
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact first
    exact ((List.pairwise_cons.mp hd).1 _ hz).trans_lt first
  rw [e]
  exact write split h (by rw [cap_eq]; simp) (code_desc _) ok small

#print axioms cap_eq
#print axioms write_seed
#print axioms stars_split
#print axioms stars_path
#print axioms seed_path
#print axioms generated_A_D
#print axioms covers_A_D
#print axioms seed_interval
end WeakE.Cover.Write.Seed
