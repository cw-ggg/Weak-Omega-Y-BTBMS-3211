import R5ZCantorQueryMinimum
/-! Exact acceptance for the converter restricted to the least supplied letter. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Cantor.Queries
open R5Z.Cantor.Small (limit)
open R5ZRenameBT (least)
open R5Translator (Translation EqualRank)
open Weak (Word)
open BTBMS (Forest)
open R5ZFan (finite)
open Roots (raw)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)

variable {g : WeakMap} {j : OrdinaryMap} {x : Word} {y : Forest}

theorem firstY (p : g [4] [] = some least) {s : GeneratedExpr} (v : OmegaY.PTO.rho s < limit) :
    ∃ t : Cut, checkY g (raw s) = some t.val.val ∧ OmegaY.PTO.rho s = R5TriProbe.R t := by
  rw [checkY,if_pos ((Weak.valid_iff _).mpr ⟨s,rfl⟩)]
  exact on_small (a:=s) Codec.words_ok Codec.forests_ok (tagY p) v

theorem firstB (p : g [4] [] = some least) (e : j least [] = some [4])
    {t : Cut} (v : R5TriProbe.R t < limit) :
    ∃ s : GeneratedExpr, checkBT g j t.val.val = some (raw s) ∧ OmegaY.PTO.rho s = R5TriProbe.R t := by
  obtain ⟨s,k,l⟩ := on_small (a:=t) Codec.forests_ok Codec.words_ok (tagB e) v
  obtain ⟨u,o,i⟩ := firstY p (s:=s) (l.symm.trans_lt v)
  obtain rfl := B.unique (i.symm.trans l.symm)
  exact ⟨s,checked.mpr ⟨k,o⟩,l.symm⟩

def leastY : WeakMap := fun d _ => if d = [4] then some least else none
def leastB : OrdinaryMap := fun d _ => if d = least then some [4] else none

theorem repeated {α : Type} {d : α} {ds : List α} (k : ∀ x ∈ ds, x = d) :
    ds = List.replicate ds.length d := by
  induction ds with
  | nil => rfl
  | cons e l ih =>
    rw [List.length_cons,List.replicate_succ,← ih (fun _ m => k _ (.tail _ m)),k e List.mem_cons_self]

theorem onlyY (h : Fixed Y x) (v : weak.convert leastY R5ZSupportBT.joinLetters x = some y) :
    Y.score x < limit := by
  rw [weak_step.equation _ _ h] at v
  obtain ⟨l,t,_⟩ := Option.map_eq_some_iff.mp v
  have k : ∀ d ∈ weak.blocks x, d = [4] := by
    intro d m
    obtain ⟨b,_,u⟩ := Table.memberLeft (Table.map_iff.mp t) m
    obtain ⟨_,_,e⟩ := apply_iff.mp u
    unfold leastY at e
    split at e
    · assumption
    contradiction
  have n := List.length_pos_iff.mpr (words.valid h).1
  let i := (weak.blocks x).length - 1
  have eq : weak.blocks x = weak.blocks (Small.weak i) := by
    have u : weak.blocks (Small.weak i) = List.replicate (i+1) [4] := R5ZRenameY.tag_entry i
    rw [u,show i+1 = (weak.blocks x).length by unfold i;omega]
    exact repeated k
  have hx : x = Small.weak i := (words.back _ h).symm.trans
    ((congrArg YRestore.restoreY eq).trans (words.back _ (fixedY i)))
  rw [hx];exact Codec.words_ok.tag_lt _

theorem first_graph (x : Word) (y : Forest) :
    checkY leastY x = some y ↔ EqualRank x y ∧ Y.score x < limit := by
  constructor
  · intro k
    have e := k
    unfold checkY at k
    split at k
    · next t =>
      obtain ⟨s,rfl⟩ := (Weak.valid_iff _).mp t
      have l : Y.score (raw s) < limit := by
        rw [y_score,← (Direct.read s).2,← Small.bounded (Direct.read s).1]
        obtain ⟨_,m,_⟩ := Option.map_eq_some_iff.mp k
        intro w i
        obtain ⟨_,p⟩ := accepts.mp ⟨_,m⟩ w i
        exact onlyY (supported (Direct.read s).1 w i).1 p
      obtain ⟨u,o,j⟩ := firstY (g:=leastY) rfl (s:=s) (by rw [y_score] at l;exact l)
      exact ⟨⟨s,u,rfl,Option.some.inj (o.symm.trans e),j⟩,l⟩
    contradiction
  rintro ⟨⟨s,t,rfl,rfl,k⟩,v⟩
  rw [y_score] at v
  obtain ⟨u,o,j⟩ := firstY (g:=leastY) rfl (s:=s) v
  obtain rfl := B.unique (j.symm.trans k)
  exact o

theorem first_inverse (x : Word) (y : Forest) :
    checkY leastY x = some y ↔ checkBT leastY leastB y = some x := by
  refine ⟨fun k => ?_,fun k => (checked.mp k).2⟩
  obtain ⟨⟨s,t,rfl,rfl,r⟩,v⟩ := (first_graph _ _).mp k
  rw [y_score,r] at v
  obtain ⟨u,o,j⟩ := firstB (g:=leastY) (j:=leastB) rfl rfl (t:=t) v
  obtain rfl := Y.unique (j.trans r.symm)
  exact o

def first : Translation where
  toOrdinary := checkY leastY
  toWeak := checkBT leastY leastB
  inverse := first_inverse
  sound h := ((first_graph _ _).mp h).1

theorem first_same : first = Small.program := by
  have l : first.toOrdinary = Small.program.toOrdinary := by
    funext w;apply Option.ext;intro z
    exact (first_graph w z).trans (Small.graph w z).symm
  have r : first.toWeak = Small.program.toWeak := by
    funext z;apply Option.ext;intro w
    rw [← first.inverse,← Small.program.inverse,l]
  generalize first = a at l r ⊢
  generalize Small.program = b at l r ⊢
  cases a;cases b;simp_all
end R5Z.Cantor.Queries
