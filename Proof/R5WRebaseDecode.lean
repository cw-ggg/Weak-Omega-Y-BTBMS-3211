import R5WRebaseForms
import R5WRebaseLaws

/-! The same bounded pair of histories also certifies the closed/open decomposition. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace R5WRebase
open R5WCode R5WInternal R5WBlocks R5WPool R5WBranches R5WHistory OneY.PairPTO.ACA Second
open R5WMixedRows (entry entry_pr)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m) {f g a b c : Raw.Func}

def Every (x f y g B : N) := ∀ i < width R x, scan.sees R x i → ∀ j < width R y, scan.sees R y j →
  (BlockLT R D (entry R x i) f (entry R y j) g (R.S B) ↔
    Mixed R D (entry R x i) f (entry R y j) g (R.S B))

theorem every_pr (u : Raw.PR a) (l : Raw.PR f) (v : Raw.PR c) (r : Raw.PR g) (w : Raw.PR b) :
    Raw.PRPred (fun A z => Every A D (a A z) (f A z) (c A z) (g A z) (b A z)) := by
  have p := Raw.PR.id.left
  have q := Raw.PR.id.right
  have x := entry_pr (u.comp p.left) p.right
  have y := entry_pr (v.comp p.left) q
  have s := l.comp p.left
  have t := r.comp p.left
  have h := (w.comp p.left).succ
  have d := (block_pr D x s y t h).iff (mixed_pr D x s y t h)
  have e := ((scan.test.pre ((v.comp p.left).pair q)).imp d).allBound (width_pr.comp (v.comp p))
  refine (((scan.test.pre ((u.comp p).pair q)).imp e).allBound (width_pr.comp u)).of_iff ?_
  intro M _ _ Y A z
  simp only [Every,Scan.sees,A.left_pair,A.right_pair]

def Decode (u : N) := ∀ B < R.S u, ∀ x < R.S u, Ready R m u B x →
  ∀ y < R.S u, Ready R m u B y → Every R D (R.left x) (R.right x) (R.left y) (R.right y) B

theorem decode_pr : Raw.PRPred (fun A u => Decode A D u) := by
  have p := Raw.PR.id.left
  have q := Raw.PR.id.right
  have a := ((ready_pr m p.left.left p.left.right q).imp
    (every_pr D p.right.left p.right.right q.left q.right p.left.right)).allBound p.left.succ
  have b := ((ready_pr m p.left p.right q).imp a).allBound p.succ
  refine (b.allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ Y A z
  simp only [Decode,A.left_pair,A.right_pair]

theorem decode_std (u : Nat) : Decode StdM D u := by
  intro B _ x _ h y _ g
  obtain ⟨X,e⟩ := realized_std h.1
  obtain ⟨Y,d⟩ := realized_std g.1
  have a := X.capacity (e.symm ▸ h.2)
  have b := Y.capacity (d.symm ▸ g.2)
  rw [← e,← d]
  intro i _ p j _ q
  obtain ⟨k,hk,rfl⟩ := X.enumerated (X.seen.mp p)
  obtain ⟨l,hl,rfl⟩ := Y.enumerated (Y.seen.mp q)
  exact X.mixed_std D Y a b hk hl

def decodeAudit : Extra m where
  check A u := Decode A D u
  pr := decode_pr D
  std _ _ := decode_std D _

abbrev childSite (x i : N) := entry R x (pos R x i)

def Decodes (d : N → N) := ∀ x f y g B, Covered R d x → Covered R d y → Cap R x f B → Cap R y g B →
  ∀ i j, i < count R x → j < count R y → (Less R D x f i y g j B ↔
    Mixed R D (childSite R x i) f (childSite R y j) g (R.S B))
end
noncomputable section
open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  {d h : Num V → Num V} {m : Nat} {D : Decoder m} {Q : Extra m}

theorem decode (names : BareRun.Named H) (b : Book R H D Q d h)
    (ad : Admissible H (OldInduction.old H ∘ d)) (fall : ∀ i j, i < j → Earlier R (d j) (d i))
    (ok : ∀ n, (decodeAudit D).check R (d n)) : Decodes R D d := by
  intro x f y g B p q a c i j hi hj
  obtain ⟨l,t⟩ := available R b p a
  obtain ⟨k,s⟩ := available R b q c
  obtain ⟨n,r⟩ := R5WMixedRows.unbounded R names ad fall (max l k)
  obtain ⟨u,v,w⟩ := t _ (max_le_iff.mp r).1
  obtain ⟨_,l',e⟩ := s _ (max_le_iff.mp r).2
  have test := ok n _ u _ v w _ l' e
  simp only [R.left_pair,R.right_pair] at test
  obtain ⟨i',m,_⟩ := scan.pos_spec R width hi
  obtain ⟨j',l,_⟩ := scan.pos_spec R width hj
  exact (less_iff R D f g B hi hj).trans (test _ i' m _ j' l)
end
end R5WRebase
