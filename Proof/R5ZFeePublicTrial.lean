import R5ZFeeShadow
/-! 同一对试写词的公开列与原生付款父字。入口只需移号前的相对头给出最初三列。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Z.Fee
open OY OY.Projection OmegaY.Normalization.Scale Table Failure Failure.FeeStar
variable {A B : Table} {q d j n : ℕ} {h : Addr}

theorem Anchors.same (t : Anchors A) (v : A.Same B n) (z : 2 < n) : Anchors B := by
  have l := Nat.lt_trans (by decide : 1 < 2) z
  exact ⟨⟨(v l).mp t.first.bit,fun ⦃_⦄ y => t.first.high ((v l).mpr y)⟩,
    ⟨(v z).mp t.second.bit,fun ⦃_⦄ y => t.second.high ((v z).mpr y)⟩⟩

variable {α β : Type} [LinearOrder α] [OrderBot α] [LinearOrder β] [OrderBot β]
  {f : α → β} {R : Receipts α} {T : Receipts β} {stop stop' : ℕ → ℕ}

theorem Publication.public (p : Publication A B q d f R T stop stop') (u : 2 ≤ q) :
    displayed T B (q+d) stop' secondRow = (displayed R A q stop secondRow).map (List.map (shift q d f)) := by
  have t := p.sequence secondRow
  rw [second_fixed u] at t;exact t
end R5Z.Fee

namespace R5Z.Failure.FeeStar
open OY Fee Fee.Pieces OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section
variable {A B : Table} {q d i j t : ℕ} {g h H P G : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus plus' : ℕ → Prop} {s s' : ℕ → Material γ β ν}
  {stop stop' : ℕ → ℕ} {C D : Cash (Packet γ β ν)}

theorem PiecesAt.publish (u : PiecesAt A B q d g plus plus' s s' stop stop')
    (w : Window A B q d g) (r : Still A B q d) (a : A.n = q+d+1) (b : B.n = q+d+d+1)
    (c : Admissible A (sheet plus s) C) (e : Admissible B (sheet plus' s') D) (p0 : 0 < q) :
    Publication A B q d (PacketMap.packet q d) (book A (sheet plus s) C) (book B (sheet plus' s') D)
      stop stop' := by
  obtain ⟨read,p⟩ := u.pricing w r a b .sky
  have v : Pricing A B q d g (book A (sheet plus s) C) (book B (sheet plus' s') D)
      (PacketMap.packet q d) read := ⟨w,a,b,p.localFee,p.accept,p.order,p.current⟩
  exact publication v c e u.cuts p0

theorem public_trial {word : Expr} (first : First (code word) q d j) (top : SlotMax (code word) (q+d) q g)
    (q0 : 2 ≤ q) (start : Anchors (code word)) :
    let z := q+d
    ∃ (u v : Expr) (n : ℕ), word.val.take (z+1) = word.val.take z ++ [n+1] ∧
      u.val = word.val.take z ++ [n+2] ∧ Local (code u) q ∧ Local (code v) z ∧
      (code u).n = z+1 ∧ (code v).n = z+d+1 ∧ Window (code u) (code v) q d g ∧
      Still (code u) (code v) q d ∧ Anchors (code u) ∧ Anchors (code v) ∧
      body (code word) q < body (code u) q ∧ body (code v) z ≤ body (code word) z ∧
      (j < z → body (code v) z < body (code word) z) ∧
      ∀ (plus plus' : ℕ → Prop) (s s' : ℕ → Material γ β ν) (stop stop' : ℕ → ℕ)
          (C D : Cash (Packet γ β ν)),
        PiecesAt (code u) (code v) q d g plus plus' s s' stop stop' →
        Admissible (code u) (sheet plus s) C → Admissible (code v) (sheet plus' s') D →
        let R := book (code u) (sheet plus s) C
        let T := book (code v) (sheet plus' s') D
        Publication (code u) (code v) q d (PacketMap.packet q d) R T stop stop' ∧
          displayed T (code v) z stop' secondRow =
            (displayed R (code u) q stop secondRow).map (List.map (shift q d (PacketMap.packet q d))) := by
  obtain ⟨u,n,a,e,l,H,p,t⟩ := raise_word first
  obtain ⟨V,k,m⟩ := p.virtual_exists
  obtain ⟨v,rfl⟩ := (m (code_order u)).represent
  have w := window_of_first first (code_order word) top k t (code_order v)
  have b : (code v).n = q+d+d+1 := by simpa only [Nat.add_sub_cancel_left] using k.width
  have c : (code u).n = q+d+1 := by
    have o := Table.bound top.bit
    rw [code_n] at o ⊢
    change q+d < word.val.length at o
    change u.val.length = _
    rw [e,List.length_append,List.length_singleton,List.length_take];omega
  obtain ⟨y,z⟩ := target_payment first (code_order _) k t top.bit
  have l2 := q0.trans_lt w.last.earlier
  have su := start.same ((t.restrict (Nat.le_succ _)).trans p.down_same) l2
  refine ⟨u,v,n,a,e,l,l.copy w.slide (by omega),c,b,w,still_of_virtual k,su,su.same w.same l2,
    source_payment p t top.bit,y,z,?_⟩
  intro plus plus' s s' stop stop' C D pieces ad ad'
  have pay := pieces.publish w (still_of_virtual k) c b ad ad' (by omega)
  exact ⟨pay,pay.public q0⟩
end
end R5Z.Failure.FeeStar
