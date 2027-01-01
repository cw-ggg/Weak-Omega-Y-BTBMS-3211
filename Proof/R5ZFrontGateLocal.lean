import R5ZFrontGateBook

/-! Local syntax of the proposed Y head. Its native returns are left open. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZFrontGate
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZRaiseJointY
open R5Z.Cantor.Codec (words words_ok)
open R5Z.Letter (Word Blocks)
open R5ZRaiseGridY (Paid Trace OnlyLow)
open R5Z.Outer.Y (initial)
variable {x f H : Word} {n : ℕ} {g : Zones}

/-- All ordinary zones must be literal standard values with their true endpoints. -/
def Shape (H : Word) := ∃ g, H = 4 :: render g ∧ Legal true anchor g ∧
  render g ≠ [] ∧ High initial (render g) ∧ bit H = false

theorem of_real (a : RealHead H) (s : R5ZStableY.stable H = true) : Shape H := by
  obtain ⟨g,_,l,rfl⟩ := actual a.1 true
  exact ⟨g,rfl,l,R5ZStableY.stable_iff.mp s⟩

theorem plain_price (p : Point x) (nz : x ≠ []) (h : leaves (words.read x).term ⊆ old n) :
    Paid (table n f) ([],x) x := by
  obtain ⟨z,rfl⟩ := p
  obtain ⟨a,k⟩ := Table.accepts_iff.mpr h
  have v := R5ZRaiseImageY.validity n
  have g := ChargeLabel.Valid.common v (words_ok.read z).1 k
  have r : words.Encoded (Y.raw z) a := by
    apply (Across.change k).reverse.sub
    intro i y u
    obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp ((Table.lookup v.order).mp u)
    rw [←e];simp [R5ZRaiseImageY.common]
  have y : words.Encoded (Y.raw z) (ChargeLabel.write (old n).length (.low (Cantor.parts a.term))) := by
    rw [Codec.Encoded,g.written];change Across _ (number (Cantor.parts a.term)) _
    rw [(Table.compressed v (words_ok.read z).1 k).1.rebuild];exact r
  obtain ⟨u,w,b,_⟩ := words_ok.place g le_rfl
  rw [Codec.writeLayer,ChargeLabel.write_exact le_rfl,words_ok.build_tag y] at w
  obtain rfl := Y.inject (Option.some.inj w)
  refine ⟨.tail ⟨_,rfl⟩,nz,_,_,⟨.tail k,?_⟩,g,rfl,b⟩
  exact List.forall_mem_singleton.mpr ⟨_,rfl⟩

theorem plain_packets {pre : Word} (l : Legal true pre g) (a : OnlyLow g)
    (u : words.directory (values g) ⊆ old n) :
    List.Forall₂ (Paid (table n f)) (packets g) (values g) := by
  induction l with
  | nil => exact .nil
  | keep _ _ _ ih => exact ih (fun _ _ _ m => a _ _ _ (.tail _ m)) u
  | @hole pre g m ds x p _ _ _ ih =>
    obtain rfl := a _ _ _ List.mem_cons_self
    rw [values_hole] at u
    have z := mt (empty_iff p.point m).mpr (p.live rfl)
    refine .cons (plain_price p.point z (fun _ j => u (member_directory.mpr ⟨_,List.mem_cons_self,j⟩)))
      (ih (fun _ _ _ j => a _ _ _ (.tail _ j)) ?_)
    intro _ j
    obtain ⟨_,q,k⟩ := member_directory.mp j
    exact u (member_directory.mpr ⟨_,.tail _ q,k⟩)

theorem local_trace (l : Legal true anchor g) (h : High initial (render g))
    (u : supportLeaves (4 :: render g) ⊆ old n) : Trace (table n f) anchor (render g) (render g) := by
  have y : Above 6 (render g) := fun _ i => (by decide : 6 < 7).trans (h.1 _ i)
  have a := R5ZStableY.no_kids l y (j:=0) (by simp [Outer.Y.hidden]) h.2
  have p := R5ZStableY.legal_low l a
  unfold anchor at p
  rw [supportLeaves,names,at_four,p.scan le_rfl] at u
  have z := Trace.legal l (plain_packets (f:=f) l a u) y (by simp [anchor])
  rwa [R5ZRaiseImageY.clear_plain a,refill_same] at z

end R5ZFrontGate
