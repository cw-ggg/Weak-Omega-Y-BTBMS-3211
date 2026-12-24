import R5WCrossClosedPath
import R5WMixedRowsCheck

/-! 检查有界历史、两份实际地址与同源包含关系。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WCrossClosed
open OneY.PairPTO.ACA R5WInternal R5WCode R5WPool R5WBranches R5WCrossStep
open R5WBlocks (Closed closed_pr lt_next)
open R5WHistory (Extra time time_pr atTime frame_pr frame_std)
open R5WMixedRows (terminal)
open BTBMS BTBMS.Closure Encodable
open scoped R5WCode
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} (D : Decoder m)

def Check (u : N) := ∀ h < R.S u, terminal R m h ≠ R.zero →
  ∀ z < R.S u, R.left z = terminal R m h → Closed R (word R z) (col R z) →
  ∀ w < R.S u, Below R z w → Closed R (word R w) (col R w) →
    CleanLT R D (loc R w) (loc R z)

theorem check_pr : Raw.PRPred (fun A u => Check A D u) := by
  have a := Raw.PR.id.left
  have b := Raw.PR.id.right
  have t := ((frame_pr m).comp (b.pair (time_pr.comp b))).right
  have x := loc_pr.comp b
  have y := loc_pr.comp a.right
  have w := ((below_pr.pre (a.right.pair b)).imp ((closed_pr x.left.left x.right).imp (clean_pr D x y))).allBound a.left.succ
  have z := ((b.left.eq (t.comp a)).imp ((closed_pr x.left.left x.right).imp w)).allBound a.succ
  refine (((t.eq Raw.PR.zero).neg.imp z).allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ V A i
  simp only [Check,terminal,atTime,A.left_pair,A.right_pair]

theorem closed_std {z w : Nat} {E : Forest} (std : IsStd E) (e : StdM.left z = code E)
    (a : Closed StdM (word StdM z) (col StdM z)) (b : Below StdM z w)
    (c : Closed StdM (word StdM w) (col StdM w)) :
    CleanLT StdM D (loc StdM w) (loc StdM z) := by
  have src := std_inL std
  obtain ⟨π,p,F,ρ,q,G,x,y,d,ne⟩ := below_std src e b
  rw [x.2.1] at a
  rw [y.2.1] at c
  have l := a.1
  rw [length] at l
  rw [y.site_eq,x.site_eq,clean_paid D src y.1 c src x.1 a]
  exact (R5WBodies.closed_descendant std (mem x.1 l) (closed_out x.1 a) (closed_out y.1 c) d ne).1

theorem terminal_std {i : Nat} (ne : terminal StdM m i ≠ StdM.zero) :
    ∃ E : Forest, terminal StdM m i = code E ∧ IsStd E := by
  have tr : ∃ t, terminal StdM m i = encode t ∧ Relation.TransGen TBMSY.BTBMS.NER.Raw.Step t (WeakE.Fn m) := by
    rw [terminal,frame_std,StdM.right_pair,time,compute_std,List.take_length] at ne ⊢
    cases a : TBMSY.BTBMS.NER.Raw.walk (WeakE.Fn m) (R5WHistory.script i) with
    | none => rw [a] at ne;exact (ne rfl).elim
    | some t =>
      refine ⟨t,rfl,?_⟩
      rw [R5WHistory.script,TBMSY.BTBMS.NER.Raw.walk] at a
      split at a
      · contradiction
      next ne =>
        obtain ⟨z,hz,hx⟩ := Option.bind_eq_some_iff.mp a
        exact .tail' (TBMSY.BTBMS.NER.Raw.walk_path hx) ⟨ne,_,hz⟩
  obtain ⟨_,eq,path⟩ := tr
  obtain ⟨E,rfl,std,_⟩ := R5WColors.descendants path
  exact ⟨E,eq,std⟩

theorem check_std (u : Nat) : Check StdM D u := by
  intro i _ ne z _ e a w _ b c
  obtain ⟨E,t,std⟩ := terminal_std ne
  exact closed_std D std (e.trans t) a b c

def extra : Extra m where
  check A := Check A D
  pr := check_pr D
  std _ _ := check_std D _

theorem extra_congr {A : Decoder m} (e : A.compare = D.compare) (x : N) :
    (extra A).check R x ↔ (extra D).check R x := by
  have f : EntryLT R A = EntryLT R D := by funext a b;rw [EntryLT,EntryLT,e]
  simp only [extra,Check,CleanLT,R5WBlocks.EarlierCol,f]
end
end R5WCrossClosed
