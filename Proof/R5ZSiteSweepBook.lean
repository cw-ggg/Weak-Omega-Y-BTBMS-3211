import R5ZSiteRun
import R5ZCantorLiftClimb
import R5ZRaiseImageBTLow
import R5ZRaiseImageY
import R5ZRaiseTagsBTExact

/-! 空册上定价成功的片，在任意增补册上保持其价格。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZSiteSweep
open R5Z.Cantor R5Z.Cantor.Queries R5Z.ChargeLabel
variable {α : Type} [LinearOrder α] {C : Codec α} {N : Names α}
  {b : Named.Books α α} {a : Layer} {t : Named α α}

theorem enlarge (p : Named.Matched C N ⟨[],[]⟩ t a) (v : Valid 0 a) (b : Named.Books α α) :
    Named.Matched C N b t a ∧ Valid b.old.length a ∧ (table b.old.length).val a = (table 0).val a := by
  obtain ⟨r,n⟩ := p
  cases r with
  | node k => simp [Table.number] at k
  | @tail x l k =>
    have f : Table.compress b.old (C.read x) = some l := by
      have g := (Across.change k).refineGraph (F:=fun x i => Table.number b.old x = some i)
        (fun _ m => (List.not_mem_nil (Table.accepts_iff.mp ⟨_,k⟩ _ m)).elim)
      unfold Table.compress changeNames at k ⊢
      split at k
      · contradiction
      next h =>
        obtain rfl := Option.some.inj k
        have j := g.execute (fun _ _ e => e) (C.read x).bound
        split
        · next e => rw [e] at j;contradiction
        next e => cases Option.some.inj (e.symm.trans j);rfl
    cases v with
    | low o u => exact ⟨⟨.tail f,n⟩,.low o (fun i m => (Nat.not_lt_zero i (u _ m)).elim),rfl⟩

abbrev OrderedWord (S : α → Prop) (w : List α) :=
  (∀ d ∈ w, S d) ∧ w.Pairwise (fun d e => e ≤ d)

def Bare (A : LiftRun α) (S : α → Prop) (w : List α) :=
  OrderedWord S w ∧ ∀ d ∈ w, A.site.q.support d = []

structure Image (A : LiftRun α) (H S : α → Prop) : Prop where
  read : ∀ h, H h → ∃ b w, A.raise h = some (b,w) ∧ OrderedWord S w
  invert : ∀ w, Bare A S w → ∃ h, H h ∧ A.raise h = some (⟨[],[]⟩,w)
  blank : ∀ h, H h → ∀ b w, A.raise h = some (b,w) → (∀ d ∈ w, A.site.q.support d = []) →
    b = ⟨[],[]⟩ ∧ A.site.q.support h = []
  compare : ∀ h k, H h → H k → ∀ b u v, A.raise h = some (b,u) → A.raise k = some (⟨[],[]⟩,v) →
    (h < k ↔ u < v)
  self : ∀ h, H h → A.site.q.support h = [] → A.stable h = true →
    ∀ w, A.raise h = some (⟨[],[]⟩,w) → w = [h]
  down : ∀ h, H h → ∀ b w, A.raise h = some (b,w) → A.lower b w = some h
  declines : A.Declines H
end R5ZSiteSweep
