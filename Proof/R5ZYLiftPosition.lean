import R5ZYLiftPositionFamily
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
namespace R5ZYLiftPosition
open R5Z R5Z.Letter R5Z.LetterRun R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZRaisedY
open R5Z.Cantor.Queries
open R5Z.Outer.Y (State star advance delta owner_cons initial)

variable {d t : Word} {x : ℕ}

theorem spaced_scan (m : 4 ≤ x) (l : Spaced (x :: t)) (ys : Word) :
    High ⟨x::ys,0⟩ t ∧ star ⟨x::ys,0⟩ t = false := by
  induction t generalizing x ys with
  | nil => exact ⟨⟨by simp [Above],by trivial⟩,rfl⟩
  | cons y t ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp l
    have k := a _ List.mem_cons_self
    have f : delta ⟨x::ys,0⟩ y = y-x := by
      simp [delta,Outer.Y.hidden,owner_cons,show x < y by omega]
    have w : advance ⟨x::ys,0⟩ y = ⟨y::x::ys,0⟩ := by
      rw [advance,f];simp [Outer.Y.hidden,show y-x ≠ 1 by omega]
    obtain ⟨u,v⟩ := ih (by omega) b (x::ys)
    refine ⟨high_cons.mpr ⟨by omega,by omega,by rw [w];exact u⟩,?_⟩
    cases t with
    | nil => simp [f,show y-x ≠ 3 by omega]
    | cons => rw [Outer.Y.star_cons,w];exact v

theorem no_names (a : RealHead d) (l : Spaced d) : supportLeaves d = [] := by
  have e : SupportY.scan d = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨m,v⟩ u
    obtain ⟨r,s,t,h,_⟩ := SupportY.scan_zone u
    unfold Spaced at l
    rw [h,List.pairwise_append] at l
    have z := l.2.2 m (by simp) (m+1) List.mem_cons_self
    omega
  rw [supportLeaves,names_eq a.1,e];rfl

theorem stable_head (a : RealHead (treeHead d)) (l : Spaced d) (p : block 1 <+: d) :
    treeHead d = d ∧ supportLeaves d = [] ∧ yFace.Fin d ∧ R5ZStableY.stable d = true := by
  obtain ⟨t,rfl⟩ := p
  change Spaced (4::9::24::t) at l
  obtain ⟨u,v⟩ := spaced_scan (by decide) l [2,1]
  have e : treeHead (4::9::24::t) = 4::9::24::t := by
    have all (v : Word) (k : Above 7 v) : v.takeWhile (· > 6) = v := by
      induction v with
      | nil => rfl
      | cons i v ih =>
        rw [List.takeWhile_cons,if_pos (decide_eq_true (show 6 < i from Nat.lt_trans (by decide) (k _ List.mem_cons_self))),ih (fun _ m => k _ (.tail _ m))]
    exact congrArg (List.cons 4) (all _ u.1)
  rw [show block 1 ++ t = 4::9::24::t from rfl,e] at a
  have q := no_names a l
  refine ⟨e,q,⟨a,?_⟩,stable_iff.mpr ⟨by simp,u,v⟩⟩
  change ∀ w ∈ supportLeaves (4::9::24::t), _
  rw [q];simp

/-- 自第二项起，整族都到达稳定分支，首个未处理处是原生表上的满价。 -/
theorem all_calls {n : ℕ} (hn : 2 ≤ n) : ∃ d,
    entry (b n) = [d] ∧ d.length = n+1 ∧ block 1 <+: d ∧ Spaced d ∧
    treeHead d = d ∧ supportLeaves d = [] ∧ yFace.Fin d ∧ R5ZStableY.stable d = true ∧
    promote d = some (book d,[d]) ∧
    (∀ r f : Heads.Forward, yFace.q.applyBlock (yFace.alphabet bFace (LiftRun.toB r)) f d =
      ((r d).filter R5ZStableBT.stable).bind (bFace.rename (bFace.c.high []))) ∧
    R5ZStableScanY.amount (fullHead d) 3 = none ∧ R5ZStableScanY.read d = none := by
  obtain ⟨w,j,m,_,a,p,k⟩ := family hn
  obtain ⟨e,q,t,h⟩ := stable_head a k p
  have y : yFace.q.support w = [] := q
  have c : yFace.dense w = some w := Heads.weak_model.law.identity _ t.1 _ (by rw [y];simp)
  refine ⟨w,j,m,p,k,e,q,t,h,(literalSelf t.1).mpr ⟨h,c⟩,?_,(full_case (p:=true) p t h).2⟩
  intro r f
  rw [applyBlock,y,List.mapM_nil,Option.pure_def,Option.bind_some,Face.alphabet,c,
    Option.bind_some,LiftRun.terminalY r h]

open R5Z.Cantor
open R5ZStableScanY (yCodec bCodec go)

def viaScan (r : Heads.Forward) (fuel : Word → ℕ)
    (write : List (R5ZTipStruct.Tree BTBMS.Forest) → Option BTBMS.Forest) : Heads.Forward :=
  fun x => do
    let l ← R5ZStableScanY.read x
    let v ← R5ZTipStruct.resolveTrees yCodec bCodec (go r) x (fuel x) l
    write v.2

/-- 即使给任意递归、预算和写出器，接入这个局部 reader 后也过不了真实的字母准备。 -/
theorem blocked {x : Word} (e : entry x = [d]) (a : yFace.Fin d) (h : R5ZStableY.stable d = true)
    (k : supportLeaves d = []) (u : treeHead d = d) (stop : R5ZStableScanY.read d = none)
    (r f : Heads.Forward) (fuel : Word → ℕ)
    (write : List (R5ZTipStruct.Tree BTBMS.Forest) → Option BTBMS.Forest) :
    Queries.weak.prepare (Heads.letterY (LiftRun.toB (viaScan r fuel write))) f x = none := by
  let g := viaScan r fuel write
  have y : yFace.q.support d = [] := k
  have c : yFace.dense d = some d := Heads.weak_model.law.identity _ a.1 _ (by rw [y];simp)
  have v : LiftRun.toB g d = none := by
    rw [LiftRun.terminalY g h];unfold g viaScan;rw [stop];rfl
  have b : ∀ f : Heads.Forward, yFace.q.applyBlock (yFace.alphabet bFace (LiftRun.toB g)) f d = none := by
    intro j
    rw [applyBlock,y,List.mapM_nil,Option.pure_def,Option.bind_some,Face.alphabet,c,Option.bind_some,v];rfl
  have l : Queries.weak.blocks x = [d] := e
  have q : Queries.weak.support d = [] := k
  have z : Site.ySite.tree d = _ := R5ZTreeY.tree_eq a.1.1
  rw [u] at z
  rw [prepare,l,List.mapM_cons,applyBlock,q,List.mapM_nil,Option.pure_def,Option.bind_some,
    Heads.letterY,Site.transportY,Site.letter,Site.direct,z]
  have fail (j z : Heads.Forward) (m : ℕ) (l v : Named Word Word) :
      Named.mapAt (Site.ySite.q.applyBlock (yFace.alphabet bFace (LiftRun.toB g)) j)
        z m (.node d l v) = none := by
    cases m with
    | zero => rfl
    | succ m =>
      change Named.mapStep (yFace.q.applyBlock (yFace.alphabet bFace (LiftRun.toB g)) j)
        z (Named.mapAt _ z m) (.node d l v) = none
      rw [Named.mapStep,b];rfl
  rw [fail];rfl

theorem actual_blocked (r f : Heads.Forward) (fuel : Word → ℕ)
    (write : List (R5ZTipStruct.Tree BTBMS.Forest) → Option BTBMS.Forest) :
    let prepareAt := Queries.weak.prepare (Heads.letterY (LiftRun.toB (viaScan r fuel write))) f
    prepareAt (a 2) = none ∧ ∀ n ≥ 2, prepareAt (b n) = none := by
  constructor
  · obtain ⟨u,v,h⟩ := actual_head false
    have e : a 2 = (point false).val.val := second.1.trans R5ZChain.HZY.nine_word.symm
    rw [e];exact blocked (actual_entry false).2.1 v h rfl u
      (full_case (p:=false) (List.prefix_refl _) v h).2.2 r f fuel write
  intro n hn
  obtain ⟨d,j,_,_,_,k,s,t,h,_,_,_,o⟩ := all_calls hn
  exact blocked j t h s k o r f fuel write
end R5ZYLiftPosition
