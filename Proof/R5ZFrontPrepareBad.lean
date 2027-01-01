import R5ZFrontPrepareSeed
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontPrepare
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry
open R5ZStableCrownBT R5ZStableManyBT R5ZStableProtectBT
open R5ZFrontProtect (AtVisits Remaining)
open R5ZFrontBTReturn (Prepared Layout FlatFee TreeB)
open R5ZStableBT (decodeHead)
variable {A B P R S T U V : Stack} {b c : Column} {x z n : ℕ} {D E F G H J K W : Forest}
  {L : List Patch} {v : Bool} {ts : List TreeB}

namespace Bad
open R5Z.HistStart.Bare (bar)
open R5ZStableBT (encodeHead)
open R5ZFrontBTReturn (ChargedRows)
open R5ZSelfPacketBT (readBT writeBT)
set_option maxRecDepth 12000

def leaf (i : ℕ) : TreeB := .mk (.odd 0 (List.replicate i (0,.mk [] .empty)) []) (.mk [] .empty)
def packet := [leaf 1,leaf 2]
def rows := [bar 0 3,bar 0 4]
def table := forest ([]::rows)
def head := encodeHead table

theorem write : writeBT 2 packet = some table := by rfl
theorem read : readBT table = some packet := by rfl
theorem charges : ChargedRows packet :=
  .cons (by simp) .nil .nil (.cons (by simp) .nil .nil .nil)
theorem pre : LowPre [] table.cols table.cols := by
  have free : ∀ b ∈ table.cols, ∀ e ∈ b, e.2 = Tree.empty := by
    simp [table,forest,Tree.cols,rows,bar,List.replicate_succ]
  suffices ∀ (R A : Stack), (∀ b ∈ R, ∀ e ∈ b, e.2 = Tree.empty) → LowPre A R R from this _ _ free
  intro R A h
  induction R generalizing A with
  | nil => exact .nil
  | cons b R ih =>
    have f := h b List.mem_cons_self
    refine .cons (.inl ⟨?_,rfl⟩) rfl ?_ (ih _ (fun c m => h _ (List.mem_cons_of_mem _ m)))
    · rintro ⟨v,flag⟩
      have t := flag.pos
      cases b with
      | nil => exact List.not_lt_nil _ t
      | cons a b =>
        obtain ⟨p,H⟩ := a
        obtain rfl : H = Tree.empty := f _ List.mem_cons_self
        exact lt_irrefl [Tree.empty] t
    intro i p H K u v
    obtain rfl := (Prod.mk.inj (Option.some.inj (u.symm.trans v))).2
    obtain rfl : K = Tree.empty := f _ (List.mem_of_getElem? u)
    exact .nil

theorem root : execute [] [] (forest rows) = some [] := by
  apply skips_run
  intro s _
  by_cases m : Matched 0 [] s (forest rows)
  · obtain ⟨P,T,f,b,e⟩ := match_layout m
    refine Tick.flat (P:=P) (V:=Tree.empty) (G:=Tree.empty) ⟨m.1,f,b,?_⟩ .empty (empty_le_D3 _)
    change [bar 0 3,bar 0 4] = _ at e
    cases P with
    | nil =>
      rw [List.nil_append] at e
      have eq := (List.cons.inj e).2
      rw [←eq]
      have no : test 1 s 2 (bar 0 4) = false := by
        rw [← Bool.not_eq_true,test_spec,TestHigh,charge_over]
        rintro (⟨p,t,l⟩|⟨i,y,_⟩)
        · have : 0=p := Option.some.inj t;omega
        have : 0=1 := Option.some.inj (y 0 (Nat.zero_le i));omega
      change [] = top 1 s [bar 0 4]
      simp [top,spanHigh,no]
    | cons a P =>
      have e' := (List.cons.inj e).2
      have l := congrArg List.length e'
      simp at l
      rw [List.length_eq_zero_iff.mp (show T.length = 0 by omega)];rfl
  exact .skip m

theorem guard {A : Stack} {b : Column} {R : Stack} (e : PhysBT.body A.length R = Tree.empty) :
    ReadGuard A b R R := by
  by_cases p : Public (A ++ [b]) A.length
  · refine .inr ⟨p,Tree.empty,forest R,⟨[],by rw [e];rfl,by rw [e];rfl⟩,?_,?_⟩
    · rw [e];simp [Tree.empty,Tree.cols,shift_zero,forest]
    simp [Tree.empty,Tree.cols,shift_zero,forest]
  exact .inl ⟨p,rfl⟩

theorem deflate : R5ZStableProtectBT.Deflate table (decodeHead head) := by
  refine ⟨forest rows,forest rows,[],pre,root,?_,?_,?_⟩
  · refine .cons (guard rfl) ?_ (.cons (guard rfl) ?_ .nil) <;>
      intro e m <;> rw [(List.mem_replicate.mp m).2] <;> exact .nil
  · refine .cons (fun _ => ⟨rfl,rfl⟩) ?_ (.cons (fun _ => ⟨rfl,rfl⟩) ?_ .nil) <;>
      intro e m <;> rw [(List.mem_replicate.mp m).2] <;> exact .nil
  exact ⟨rfl,rfl,rfl⟩

theorem impossible : ¬ Prepared head table := by
  rintro ⟨D,_,_,s,_,can,post,_⟩
  have low := staged (root_low can) post (.refl _) rfl (Nat.zero_le _)
  have eq : D = forest rows := cols_inj (List.cons.inj (low_pre_unique low pre)).2
  subst D
  have h := s.rank [] (bar 0 3) [bar 0 4] rfl 0 rfl [] (bar 0 4) [] rfl rfl
  exact h.not_gt (by decide +kernel)

end Bad
end R5ZFrontPrepare
