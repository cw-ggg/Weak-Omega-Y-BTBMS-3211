import R5ZSiteSweepExtend

/-! 单实头对应的原生 ε 端点。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZSiteSweep
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.Site
open LiftRun (ClosedHead yRun bRun toB toY cap_cut)
open Weak (Word)
open BTBMS (Forest)
open Heads (fromY fromBT)
open R5Translator (EqualRank)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {A : LiftRun α} {D : LiftRun β} {N : Names α} {S : α → Prop}
  {read : List α → α} {q : Queries α} {d : α}

abbrev EY (h : Word) := R5Z.YRestore.restoreY [h]
abbrev EB (k : Forest) := R5ZSupportBT.joinLetters [k]

omit [LinearOrder β] in
theorem point (a : q.Alphabet N S read) (v : S d) (e : q.support d = []) :
    Fixed N (read [d]) ∧ q.blocks (read [d]) = [d] := by
  obtain ⟨x,k,t⟩ := (a.image [d]).mp ⟨by simp,List.forall_mem_singleton.mpr v,
    List.pairwise_singleton _ _,by simp [e]⟩
  rw [←t,a.back x k];exact ⟨k,rfl⟩

variable {r : Heads.Forward} {s : Heads.Backward} {h x : Word} {k y : Forest}

theorem Seed.pointY (a : Seed r s h k) : Fixed Y (EY h) ∧ Queries.weak.blocks (EY h) = [h] :=
  point words (R5ZYFirst.native_iff.mpr a.left.real.1) (a.left.clear _ ⟨a.left.real,le_rfl⟩).1

theorem Seed.pointB (a : Seed r s h k) : Fixed B (EB k) ∧ Queries.ordinary.blocks (EB k) = [k] :=
  point forests a.right.real.1 (a.right.clear _ ⟨a.right.real,le_rfl⟩).1

theorem root_letters (a : Seed r s h k) (z : Word → Option Forest) :
    weak.applyBlock (Heads.letterY (toB r)) z h = some k := by
  have u : TY h h := ⟨R5ZYFirst.native_iff.mpr a.left.real.1,by
    rw [rootY a.left.real];exact List.forall_mem_singleton.mpr le_rfl⟩
  have j := (a.left.clear _ ⟨a.left.real,le_rfl⟩).1
  have w := (LiftRun.cap_source (x:=h) weak_source).apply (B:=bSite)
    (g:=R5ZHeadWF.yFace.alphabet R5ZHeadWF.bFace (toB r)) (f:=z) (fun _ p => weak_support _ p.1) u
    (by change weak.support h = [] at j;change ∀ x ∈ weak.support h, _;rw [j];simp)
  refine w.trans ?_
  have e := a.maps.1 _ ⟨a.left.real,le_rfl⟩ z
  rw [direct,rootY a.left.real]
  have size : 2 ≤ ySite.size h := by
    have t := weak_source.height_le u.1;rw [rootY a.left.real] at t;exact t
  have t := ordinary_source.recover _ a.right.real.1 _ (show Named.height (bSite.tree k) ≤ ySite.size h by
    rw [rootB a.right.real];exact size)
  rw [rootB a.right.real] at t
  refine Eq.trans ?_ (congrArg some t)
  obtain ⟨n,i⟩ := Nat.exists_eq_add_of_le size
  rw [i,Nat.add_comm]
  change ySite.q.applyBlock _ z h = _ at e
  simp only [Named.mapAt,Named.mapStep,e,a.out.top a.back a.left.real a.right.real,show ySite.c.move bSite.c z [] = some .empty from weak_empty z,Option.bind_eq_bind,Option.bind_some,
    Option.map_some,Option.pure_def]

theorem Seed.equal (a : Seed r s h k) : EqualRank (EY h) (EB k) := by
  obtain ⟨p,g⟩ := a.pointY
  have u : ∀ d ∈ Queries.weak.blocks (EY h), TY h d := by
    rw [g,List.forall_mem_singleton]
    exact ⟨R5ZYFirst.native_iff.mpr a.left.real.1,by rw [rootY a.left.real];exact List.forall_mem_singleton.mpr le_rfl⟩
  obtain ⟨y,e,_,_,l,_⟩ := a.letters.cut_forward words forests (cap_cut weak_source h)
    (cap_cut ordinary_source k) p u
  rw [words.step.equation _ _ p,prepare,g,List.mapM_cons,root_letters a,List.mapM_nil] at e
  obtain rfl : EB k = y := Option.some.inj e
  obtain ⟨v,i,_⟩ := Y.fixed p
  obtain ⟨w,j,_⟩ := B.fixed a.pointB.1
  rw [←i,←j,Y.read,B.read] at l
  exact ⟨v,w,i,j,l⟩

theorem Seed.orderY (a : Seed r s h k) (b : Seed r s x y) : EY h < EY x ↔ h < x := by
  obtain ⟨u,e,_⟩ := Y.fixed a.pointY.1
  obtain ⟨v,j,_⟩ := Y.fixed b.pointY.1
  have l := words.lt _ _ a.pointY.1 b.pointY.1
  rw [a.pointY.2,b.pointY.2,←e,←j,Y.read,Y.read,Named.words_order] at l
  rw [←e,←j,l];simp [List.cons_lt_cons_iff]

theorem Seed.orderB (a : Seed r s h k) (b : Seed r s x y) : EB k < EB y ↔ k < y := by
  obtain ⟨u,e,_⟩ := B.fixed a.pointB.1
  obtain ⟨v,j,_⟩ := B.fixed b.pointB.1
  have l := forests.lt _ _ a.pointB.1 b.pointB.1
  rw [a.pointB.2,b.pointB.2,←e,←j,B.read,B.read,Named.forests_order] at l
  rw [←e,←j,l];simp [List.cons_lt_cons_iff]

theorem Step.left_cut (i : Step h k x y) (b : Seed r s x y) (u : Y.point) :
    Restricted weak Codec.words (TY h) (Y.raw u) ↔ Y.raw u < EY x := by
  have w {d} (v : SY d) : TY h d ↔ d < x :=
    R5ZSiteTwo.tree_cut (P:=fun j => j ≤ h) weak_source v (R5ZYFirst.native_iff.mpr b.left.real.1)
      (rootY b.left.real) (fun _ => List.not_lt_nil _) (fun t => (i.left _ t).symm)
  obtain ⟨z,e,_⟩ := Y.fixed b.pointY.1
  rw [R5ZSiteRun.limit words (cap_cut weak_source h) Codec.words_ok b.pointY.1 b.pointY.2 w,
    ←e,Y.read,Named.words_order]

theorem Step.right_cut (i : Step h k x y) (b : Seed r s x y) (u : B.point) :
    Restricted ordinary Codec.forests (TB k) (B.raw u) ↔ B.raw u < EB y := by
  have w {d} (v : SB d) : TB k d ↔ d < y :=
    R5ZSiteTwo.tree_cut (P:=fun j => j ≤ k) ordinary_source v b.right.real.1
      (rootB b.right.real) (fun _ => BTBMS.Closure.not_lt_empty_E5 _) (fun t => (i.right _ t).symm)
  obtain ⟨z,e,_⟩ := B.fixed b.pointB.1
  rw [R5ZSiteRun.limit forests (cap_cut ordinary_source k) Codec.forests_ok b.pointB.1 b.pointB.2 w,
    ←e,B.read,Named.forests_order]

theorem Step.exactY (i : Step h k x y) (a : Seed r s h k) (b : Seed r s x y) (u : Y.point)
    (z : Forest) : (Y.raw u < EY x ∧ fromY (toB r) (Y.raw u) = some z) ↔
      Restricted weak Codec.words (TY h) (Y.raw u) ∧ EqualRank (Y.raw u) z := by
  rw [← i.left_cut b u]
  exact and_congr_right fun p => a.letters.cut_graphY (cap_cut weak_source h) (cap_cut ordinary_source k) u p z

theorem Step.exactB (i : Step h k x y) (a : Seed r s h k) (b : Seed r s x y) (u : B.point)
    (z : Word) : (B.raw u < EB y ∧ fromBT (toB r) (toY s) (B.raw u) = some z) ↔
      Restricted ordinary Codec.forests (TB k) (B.raw u) ∧ EqualRank z (B.raw u) := by
  rw [← i.right_cut b u]
  exact and_congr_right fun p => a.letters.cut_graphBT (cap_cut weak_source h) (cap_cut ordinary_source k) u p z

theorem Step.full (i : Step h k x y) (a : Seed r s h k) (b : Seed r s x y) :
    (∀ u : Y.point, Y.raw u < EY x → ∃ v : B.point, B.raw v < EB y ∧
      fromY (toB r) (Y.raw u) = some (B.raw v) ∧ fromBT (toB r) (toY s) (B.raw v) = some (Y.raw u) ∧
      Y.rank u = B.rank v) ∧
    (∀ v : B.point, B.raw v < EB y → ∃ u : Y.point, Y.raw u < EY x ∧
      fromY (toB r) (Y.raw u) = some (B.raw v) ∧ fromBT (toB r) (toY s) (B.raw v) = some (Y.raw u) ∧
      Y.rank u = B.rank v) := by
  constructor
  · intro u l
    obtain ⟨v,t,p,q,j⟩ := a.letters.cut_checkY (cap_cut weak_source h) (cap_cut ordinary_source k)
      u ((i.left_cut b u).mpr l)
    exact ⟨v,(i.right_cut b v).mp p,t,j,q⟩
  intro v l
  obtain ⟨u,t,p,q,j⟩ := a.letters.cut_checkBT (cap_cut weak_source h) (cap_cut ordinary_source k)
    v ((i.right_cut b v).mpr l)
  exact ⟨u,(i.left_cut b u).mp p,j,t,q⟩

theorem Ready.accept (a : Ready r s h k) :
    fromY (toB r) (EY h) = some (EB k) ∧ fromBT (toB r) (toY s) (EB k) = some (EY h) := by
  obtain ⟨x,y,b,i,_⟩ := a.next
  obtain ⟨u,v,e,j,f⟩ := a.seed.equal
  obtain ⟨w,_,t,p,q⟩ := (i.full a.seed b.seed).1 u (e.trans_lt ((a.seed.orderY b.seed).mpr i.strictY))
  obtain rfl := B.unique (a₁:=w) (a₂:=v) (q.symm.trans f)
  change Y.raw u = _ at e
  change B.raw w = _ at j
  rw [←e,←j];exact ⟨t,p⟩
end R5ZSiteSweep
