import R5ZFeeStarVisible
/-! 同一试写对的普通末高模型。实料只查主发出者，不逐列假定移价。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY Fee Fee.Pieces OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open OneY.Normalization (push)
variable {A B : Table} {x q d i j t : ℕ} {g h H P G : Addr}
  {γ β ν : Type} [LinearOrder γ] [OrderBot γ] [LinearOrder β] [OrderBot β]
  [LinearOrder ν] [OrderBot ν] {plus plus' : ℕ → Prop} {s s' : ℕ → Material γ β ν}
  {stop stop' : ℕ → ℕ}
local notation "μ" => push q d

structure PiecesAt (A B : Table) (q d : ℕ) (g : Addr) (plus plus' : ℕ → Prop)
    (s s' : ℕ → Material γ β ν) (stop stop' : ℕ → ℕ) : Prop where
  accept : (sheet plus' s').Accepted B
  siblings : (sheet plus' s').Siblings B
  cuts : Cuts q d plus plus' stop stop'
  early : ∀ ⦃i⦄ ⦃l H : Addr⦄, Direct A l.q i → main A i l = some H → ¬ Continued A i H →
    Inside A i q → (plus' i ↔ plus i) ∧ (¬ plus i → s' i = s i ∧
      ∀ a ∈ (ofLex (s i)).1, ∀ b ∈ head a::rest a, (ofLex (ofLex b).1).1 < 2*q)
  late : ∀ ⦃i⦄ ⦃l H : Addr⦄, Direct A l.q i → main A i l = some H → ¬ Continued A i H →
    q < i → ¬ plus i → s' (i+d) = PacketMap.material q d (s i)
  active : LastPiece B q d g plus' s'

namespace PiecesAt
variable (u : PiecesAt A B q d g plus plus' s s' stop stop')
include u

theorem sources (a : A.n = q+d+1) :
    Sources (sheet plus s) (sheet plus' s') (PacketMap.packet q d) A q d := by
  refine ⟨PacketMap.relabel _ _,PacketMap.name _ _,?_⟩
  intro i l H k y b r
  change (plus' _ ↔ plus i) ∧ (¬ plus i → bill (s' _) = PacketMap.packet q d (bill (s i)))
  rw [← PacketMap.bill_eq]
  rcases r with r|r
  · have t : i ≤ q := r.elim Eq.le (fun h => h.left.le)
    obtain ⟨v,f⟩ := u.early k y b r
    rw [origin,if_neg t.not_gt]
    refine ⟨v,fun z => ?_⟩
    rw [(f z).1,PacketMap.early q d _ (f z).2]
  have t := Table.bound (main_some.mp y).1.1.1
  rw [origin,if_pos r]
  exact ⟨u.cuts.sat i r (by omega),fun z => congrArg bill (u.late k y b r z)⟩

theorem pricing (w : Window A B q d g) (r : Still A B q d) (a : A.n = q+d+1)
    (b : B.n = q+d+d+1) (gate : Addr) :
    ∃ read, Pricing A B q d g (prepare (sheet plus s) A (fun _ => gate))
      (prepare (sheet plus' s') B (fun _ => gate.map (μ))) (PacketMap.packet q d) read := by
  obtain ⟨i,⟨e,y,_⟩,_⟩ := issuer w.top.bit
  refine ⟨_,w,a,b,u.sources a,u.accept,test_mono ((sheet plus' s').packet i),?_⟩
  rintro x c f P G t m l z eq
  subst g
  exact w.activate r l m z b ⟨e,y⟩ u.accept u.siblings u.active

theorem apply_trial (w : Window A B q d g) (r : Still A B q d) (a : A.n = q+d+1)
    (b : B.n = q+d+d+1) (gate : Addr) :
    let R := prepare (sheet plus s) A (fun _ => gate)
    let T := prepare (sheet plus' s') B (fun _ => gate.map (μ))
    let moveFee := List.map (shift q d (PacketMap.packet (γ:=γ) (β:=β) (ν:=ν) q d))
    charged T B (q+d) = (charged R A q).map moveFee ∧
    visible T B (q+d) stop' = (visible R A q stop).map moveFee := by
  obtain ⟨_,p⟩ := u.pricing w r a b gate
  exact ⟨p.charges (prepared _ _ _ _) (prepared _ _ _ _) (fun _ _ _ => rfl),
    p.visible_eq (prepared _ _ _ _) (prepared _ _ _ _) (fun _ _ _ => rfl) u.cuts⟩
end PiecesAt

/-- 两个首差在真实付款父串。中间的移号在普通投影收费与两种隐项过滤上成立。 -/
theorem trial {word : Expr} (first : First (code word) q d j) (top : SlotMax (code word) (q+d) q g) :
    let z := q+d
    ∃ (u v : Expr) (n : ℕ), word.val.take (z+1) = word.val.take z ++ [n+1] ∧
      u.val = word.val.take z ++ [n+2] ∧ Local (code u) q ∧ Local (code v) z ∧
      (code u).n = z+1 ∧ (code v).n = z+d+1 ∧ Window (code u) (code v) q d g ∧
      body (code word) q < body (code u) q ∧ body (code v) z ≤ body (code word) z ∧
      (j < z → body (code v) z < body (code word) z) ∧
      ∀ (plus plus' : ℕ → Prop) (s s' : ℕ → Material γ β ν) (stop stop' : ℕ → ℕ) (gate : Addr),
        PiecesAt (code u) (code v) q d g plus plus' s s' stop stop' →
        let R := prepare (sheet plus s) (code u) (fun _ => gate)
        let T := prepare (sheet plus' s') (code v) (fun _ => gate.map (μ))
        let moveFee := List.map (shift q d (PacketMap.packet (γ:=γ) (β:=β) (ν:=ν) q d))
        charged T (code v) z = (charged R (code u) q).map moveFee ∧
        visible T (code v) z stop' = (visible R (code u) q stop).map moveFee := by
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
  exact ⟨u,v,n,a,e,l,l.copy w.slide (by omega),c,b,w,source_payment p t top.bit,y,z,
    fun _ _ _ _ _ _ gate h => h.apply_trial w (still_of_virtual k) c b gate⟩
end R5Z.Failure.FeeStar
