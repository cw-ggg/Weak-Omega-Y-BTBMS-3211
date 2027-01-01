import R5ZFeeBundle
/-! §7.1 低片的顺序直接控制私价，反拆后逐片相同。 -/
set_option autoImplicit false
set_option maxHeartbeats 2250000
namespace R5Z.Fee.Pieces
open OY Failure.FeeStar
noncomputable section
variable {γ β ν : Type} [LinearOrder γ] [LinearOrder β] [OrderBot β] [LinearOrder ν] [OrderBot ν]
    {V W : List (Bundle γ β ν)}

structure Bundles (V : List (Bundle γ β ν)) : Prop where
  between : Desc V
  within : ∀ x ∈ V, Desc (ofLex x).1

def issueBill (V : List (Bundle γ β ν)) := bill (gather V)

def unbillAll (K : Packet γ β ν) := (cells (contractPrice K)).map unpackCell

omit [OrderBot β] [OrderBot ν] in
theorem Bundles.cells_sort (p : Bundles V) : Desc (cells (gather V)) := by
  rw [gather_cells p.between]
  exact p.between.map _ fun _ _ h => asCell_strict.monotone h

omit [OrderBot β] [OrderBot ν] in
theorem cells_sorted {s : Material γ β ν} (p : Desc (cells s)) : Desc (ofLex s).1 ∧ Desc (ofLex s).2 := by
  rw [cells,Desc,List.pairwise_append,List.pairwise_map,List.pairwise_map] at p
  have u : StrictMono (plain (γ:=γ) (β:=β) (ν:=ν)) := fun _ _ l => Sum.Lex.inl_lt_inl_iff.mpr l
  have v : StrictMono (tree (γ:=γ) (β:=β) (ν:=ν)) := fun _ _ l => Sum.Lex.inr_lt_inr_iff.mpr l
  exact ⟨p.1.imp (fun h => v.le_iff_le.mp h),p.2.1.imp (fun h => u.le_iff_le.mp h)⟩

omit [OrderBot β] [OrderBot ν] in
theorem Bundles.ordered (p : Bundles V) : OrderedPrice (gather V) :=
  ⟨gather_legal p.within,(cells_sorted p.cells_sort).1,(cells_sorted p.cells_sort).2⟩

theorem Bundles.sound (p : Bundles V) : SoundPrice (issueBill V) := p.ordered.sound

theorem Bundles.restore (p : Bundles V) : unbillAll (issueBill V) = V := by
  rw [unbillAll,issueBill,p.ordered.legal.recover,gather_cells p.between,List.map_map]
  exact map_self fun x _ => unpack_asCell x

theorem Bundles.compare (p : Bundles V) (u : Bundles W) : issueBill V < issueBill W ↔ V < W := by
  rw [← p.sound.compare u.sound,issueBill,issueBill,p.ordered.legal.recover,u.ordered.legal.recover,
    ← cells_strict.lt_iff_lt,gather_cells p.between,gather_cells u.between]
  exact (list_strict asCell_strict).lt_iff_lt

omit [LinearOrder γ] in
theorem first_quoted (V : List (Bundle γ β ν)) :
    quoted (issueBill V) = (V.head?.bind fun x => (ofLex x).1.head?).map tagNumber := by
  rw [issueBill,quote_bill,gather_first]
end
end R5Z.Fee.Pieces
