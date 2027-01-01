import R5ZTipDepthTrace
import R5ZTipTailsLift
import R5ZCantorLiftClimb

namespace R5ZTipDepth
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZHeadWF
open LiftRun (yRun bRun)
set_option maxHeartbeats 2200000
variable {X Y : Type} {A : LiftRun X} {D : LiftRun Y} {H : X → Prop}
  {b : Named.Books X X} {w : List X} {x : X}

/-- 先查高名表，继而遍历每棵字母树。 -/
def upper (A : LiftRun X) (b : Named.Books X X) (w : List X) :=
  b.high ++ w.flatMap (fun d => (Named.scanAt (A.site.size d) (A.site.tree d)).1)

theorem upper_eq (h : ∀ d ∈ w, (A.site.tree d).height ≤ A.site.size d) :
    upper A b w = b.high ++ w.flatMap (fun d => (A.site.tree d).heads) := by
  unfold upper
  congr 1
  exact Named.flat_same (fun d m => congrArg Prod.fst (Named.scan (h d m)))

structure Lift (A : LiftRun X) (D : LiftRun Y) (H : X → Prop) : Prop where
  drop : A.Declines H
  data : ∀ {x}, H x → A.stable x = false → ∀ {b w}, A.raise x = some (b,w) →
    (∀ d ∈ w, (A.site.tree d).height ≤ A.site.size d) ∧
    ∀ f : X → Option Y, (∃ y, A.transfer D f b w = some y) ↔
      ∀ h, A.Calls b w h → ∃ z, f h = some z

theorem Lift.mem (q : Lift A D H) (v : H x) (t : A.stable x = false)
    (r : A.raise x = some (b,w)) (h : X) : h ∈ upper A b w ↔ A.Calls b w h := by
  rw [upper_eq (q.data v t r).1,List.mem_append,List.mem_flatMap];rfl

theorem liftY : Lift yRun bRun yFace.Fin where
  drop := LiftRun.weak_finite
  data := by
    intro x v t b w r
    obtain ⟨ds,_,p,i⟩ := R5ZStableY.readable LiftRun.charged _ v.1 t
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (r.symm.trans p))
    exact ⟨fun d m => Site.weak_source.height_le (R5ZYFirst.native_iff.mpr (i d m)),
      (R5ZTipTails.liftY_read v p i).2.2⟩

theorem liftB : Lift bRun yRun bFace.Fin where
  drop := LiftRun.ordinary_finite
  data := by
    intro x v _ b w r
    obtain ⟨ds,k,_,_,_,o⟩ := R5ZTipTails.liftB v
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (r.symm.trans k))
    refine ⟨?_,o⟩
    obtain ⟨y,e,g⟩ := R5ZRaisedBT.raise v.1.1
    change LiftRun.upB x = _ at r
    rw [LiftRun.upB,R5ZRaisedBT.word,e,Option.map_some] at r
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj r)
    exact fun _ m => R5ZTreeSB.height_mu (R5ZRaiseTagsBT.supplied g v.1 m)

/-- 非稳定分支仅在递归结果全部可用以后才另查末次反升层。 -/
theorem Lift.domain (q : Lift A D H) (v : H x) (t : A.stable x = false)
    (r : A.raise x = some (b,w)) (f : X → Option Y) :
    (∃ y, A.transfer D f b w = some y) ↔ ∀ h ∈ upper A b w, ∃ z, f h = some z := by
  simp only [(q.data v t r).2,q.mem v t r]

variable {f g : X → Option Y}

theorem mapped {n : ℕ} {s : Named X X} {t : Named Y Y}
    (e : Named.mapAt f g n s = some t) : s.height ≤ n := by
  induction n generalizing s t with
  | zero => contradiction
  | succ n ih =>
    cases s with
    | tail => exact Nat.succ_le_succ (Nat.zero_le _)
    | node h l r =>
      change Named.mapStep f g (Named.mapAt f g n) (.node h l r) = some t at e
      simp only [Named.mapStep,Option.bind_eq_bind,Option.bind_eq_some_iff] at e
      obtain ⟨_,_,_,u,_,v,_⟩ := e
      exact Nat.succ_le_succ (max_le (ih u) (ih v))

/-- 反读执行本身，不需要来源的实性、稳定性或有限下标前提。 -/
theorem act_data {y : Y} (r : A.act D f b w = some y) :
    (∀ h, h ∈ upper A b w ↔ A.Calls b w h) ∧
    ∀ h ∈ upper A b w, ∃ z, f h = some z := by
  simp only [LiftRun.act,LiftRun.transfer,Option.bind_eq_bind,Option.bind_eq_some_iff] at r
  obtain ⟨_,⟨_,_,_,a,_,o,_⟩,_⟩ := r
  have existsMap (d) (m : d ∈ w) : ∃ t, Named.mapAt f (A.site.c.changeSmall D.site.c)
      (A.site.size d) (A.site.tree d) = some t := by
    obtain ⟨_,j⟩ := Table.map_all.mp ⟨_,o⟩ d m
    obtain ⟨t,k,_⟩ := Option.map_eq_some_iff.mp j
    exact Exists.intro t k
  have bound (d) (m : d ∈ w) : (A.site.tree d).height ≤ A.site.size d :=
    mapped (existsMap d m).choose_spec
  rw [upper_eq bound]
  refine ⟨by simp only [List.mem_append,List.mem_flatMap,LiftRun.Calls,implies_true],?_⟩
  intro h m
  rcases List.mem_append.mp m with k|k
  · exact Table.map_all.mp ⟨_,a⟩ _ k
  obtain ⟨d,i,j⟩ := List.mem_flatMap.mp k
  exact ((Named.map_domain (bound _ i)).mp (existsMap _ i)).1 _ j

theorem act_same (e : Agree f g (upper A b w)) : A.act D f b w = A.act D g b w := by
  apply Option.ext
  intro y
  constructor
  · intro a
    exact (LiftRun.act_eq (f:=g) (fun h m => (e _ ((act_data a).1 h |>.mpr m)).symm)).trans a
  intro a
  exact (LiftRun.act_eq (f:=f) (fun h m => e _ ((act_data a).1 h |>.mpr m))).trans a
end R5ZTipDepth
