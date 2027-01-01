import R5ZStableInflatePacket
import R5ZStableInflateBack

/-! 真实保护分支和单高链读写的唯一性。 -/
set_option maxHeartbeats 1700000
namespace R5ZStableInflate
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistGrowth R5Z.HistStart.Bare R5ZStableBT
variable {s : List Key} {M : Menu} {D F G H : Forest} {R T : Stack} {x k : ℕ}

theorem ports {g j : Protect.Port} (a : g.x = j.x) (b : g.s = j.s) : g = j := by
  cases g;cases j
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp b
  cases a;rfl

theorem incompatible {g j : Protect.Port} (a : g.x = j.x) (b : g.s = j.s)
    (fixed : Protect.Protected g [[]] (forest (top 0 s D.cols)) (forest (top 0 s D.cols)))
    (all : top 0 s D.cols = D.cols) (ne : D ≠ Tree.empty)
    (zero : Protect.Protected j [[]] D Tree.empty) : False := by
  rw [ports a b,all,unpack] at fixed
  exact ne (Protect.close_same fixed zero)

theorem introduced_once (a : Introduce [] [] s D F) (b : Introduce [] [] s D G) : F = G := by
  obtain ⟨P,Q,p,q,t⟩ := a
  obtain ⟨U,V,u,v,w⟩ := b
  obtain rfl := p.unique u
  obtain rfl := (drop_unique _ _ _ _).unique q v
  exact Protect.close_same t w

theorem forward_once (a : Forward s D F) (b : Forward s D G) : F = G := by
  cases a with
  | keep _ x y p =>
    cases b with
    | keep => rfl
    | add _ j k u v w => exact (incompatible (x.trans j.symm) (y.trans k.symm) p u v w).elim
  | add _ x y u v w t =>
    cases b with
    | keep _ j k p => exact (incompatible (j.trans x.symm) (k.trans y.symm) p u v w).elim
    | add _ _ _ _ _ _ q => rw [introduced_once t q]

theorem descent_once (a : Descend D M F) (b : Descend D M G) : F = G := by
  induction a generalizing G with
  | nil => cases b;rfl
  | step _ p ih =>
    cases b with
    | step v q => obtain rfl := ih v;exact forward_once p q

theorem inflate_once (a : Inflate D F) (b : Inflate D G) : F = G := by
  obtain ⟨R,T,rfl,rfl,_,_,_,d,_⟩ := a
  obtain ⟨U,V,e,rfl,_,_,_,v,_⟩ := b
  obtain rfl := (List.cons.inj (Tree.node.inj e)).2
  rw [Tree.node.inj (descent_once d v)]

theorem deflate_once {L K : List Patch} (a : Deflate D F L) (b : Deflate D G K) : F = G ∧ L = K := by
  obtain ⟨R,T,rfl,rfl,_,_,g,t,_⟩ := a
  obtain ⟨U,V,e,rfl,_,_,f,u,_⟩ := b
  obtain rfl := (List.cons.inj (Tree.node.inj e)).2
  obtain rfl := Option.some.inj (g.symm.trans f)
  rw [Tree.node.inj (t.symm.trans u)];exact ⟨rfl,rfl⟩

theorem writes_once {ts : List BTree} (a : Writes x ts R) (b : Writes x ts T) : R = T := by
  induction a generalizing T with
  | nil => cases b;rfl
  | @child x j Y R r ts _ _ a _ ih =>
    cases b with
    | @child _ _ Z T _ _ _ _ b v =>
      rw [ih v]
      suffices y : Y = Z by rw [y]
      have eq : ∀ (q : Charges) (A B : Column),
          List.Forall₂ (fun u e => ((List.range (x+1)).take (j+1))[u.1]? = some e.1 ∧
            u.2 = R5ZTipStruct.Packet.mk [] Tree.empty ∧ e.2 = Tree.empty) q A →
          List.Forall₂ (fun u e => ((List.range (x+1)).take (j+1))[u.1]? = some e.1 ∧
            u.2 = R5ZTipStruct.Packet.mk [] Tree.empty ∧ e.2 = Tree.empty) q B → A = B := by
        intro q A B f g
        induction f generalizing B with
        | nil => cases g;rfl
        | cons e _ h =>
          cases g with
          | cons u t =>
            exact congrArg₂ List.cons (Prod.ext (Option.some.inj (e.1.symm.trans u.1)) (e.2.2.trans u.2.2.symm)) (h _ t)
      exact eq _ _ _ a b

theorem read_write {ts : List BTree} (a : ReadBT F ts) : ∀ G, WriteBT ts G ↔ G = F := by
  obtain ⟨hd,t,_⟩ := a
  obtain ⟨R,r⟩ := List.head?_eq_some_iff.mp hd
  have e : F = forest ([]::R) := cols_inj r
  rw [e] at t ⊢
  intro G;constructor
  · rintro ⟨T,rfl,b⟩
    rw [writes_once b t.write];rfl
  rintro rfl;exact ⟨R,rfl,t.write⟩

end R5ZStableInflate
