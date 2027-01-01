import R5ZTipExtendTarget

namespace R5ZTipExtend
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipStruct (Tip Packet Grade Pass batch stage)
open R5ZTipOrder (Book EntryAt Shift Preserves)
open R5ZTipCompress (demand)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {F : Face X} {D : Face Z} {P : X → Prop} {Q : Z → Prop}
  {f : X → Option Z} {m n : ℕ} {k : Grade} {x h : X} {y z : Z}
  {w : List (Packet X)} {v : List (Packet Z)} {as : List (Tip X)} {bs : List (Tip Z)}
  {log : List (X × Z)} {r : Pass X Z}

def Below (P : X → Prop) (f : X → Option Z) (u : X) (b : Z) := P u ∧ f u = some b

omit [SizeOf X] [SizeOf Z] in
theorem preserves (e : Segment F D P Q f) : Preserves (· < ·) (· < ·) (Below P f) :=
  R5ZTipOrder.smaller (fun _ _ _ a b => Option.some.inj (a.2.symm.trans b.2))
    (fun _ _ _ _ a b l => e.lt _ a.1 _ b.1 l _ _ a.2 b.2)

/-- 仅固定这一次原号调用的换名律，直接由 `NaturalOn.rename` 给出。 -/
def RenameAt (F : Face X) (N : Names X) (D : Face Z) (J : Names Z)
    (P : X → Prop) (f : X → Option Z) (h : X) (z : Z) :=
  ∀ k l, On N N k (F.q.support h) → On J J l (D.q.support z) →
    (∀ a ∈ F.q.support h, (k a).bind (F.c.moveSmall D.c) = (F.c.moveSmall D.c a).bind l) →
    ∀ u, F.rename k h = some u → P u → f u = D.rename l z

/-- 只检查合法共表诱导的源头重标。这里没有目标重装、换侧函数或图。 -/
def Room (A : Book X) (B : Book Z) (F : Face X) (P : X → Prop) (m : ℕ) (h : X)
    (as : List (Tip X)) (bs : List (Tip Z)) :=
  B.Ordered bs → ∀ l t, A.Ordered l → B.Ordered t → l.length = t.length →
    ∀ M ≥ m, ∀ π, Shift m M as bs l t π →
    ∀ u, F.rename (relabel F.c π) h = some u → F.Fin u → P u

theorem room (a : Frames A F) (inv : Invariant F A.N P) (i : P h) (j : F.Fin h) :
    Room A B F P m h as bs := by
  intro _ _ _ _ _ _ _ _ _ s
  exact inv _ i _ (on_tags a.model.ready.toCorrect j.2 s.strict)

/-- 量词顺序与 `EntryAt.natural` 一致。只用一次给定的共同扩表。 -/
theorem natural (a : Frames A F) (b : Frames B D) (i : F.Fin h) (j : D.Fin z)
    (g : RenameAt F A.N D B.N P f h z) (c : Room A B F P m h as bs)
    (d : as.length = bs.length) (src : A.Image m as x w h)
    (dst : B.Ordered bs → B.Image m bs y v z) :
    A.Ordered as → B.Ordered bs →
    ∀ l t, A.Ordered l → B.Ordered t → l.length = t.length → ∀ M ≥ m, ∀ π,
      Shift m M as bs l t π → ∀ h' z', A.Image M l x w h' → B.Image M t y v z' → Below P f h' z' := by
  intro o p l t u q lt M hm π s h' z' e r
  obtain ⟨α,β⟩ := slots s d A.cost B.cost
  have left := a.repaint s.old s.strict o u α src e
  have right := b.repaint s.old s.strict p q β (dst p) r
  have ok := c p l t u q lt M hm π s h' left (fin_rename a.model i s.strict left)
  exact ⟨ok,(g _ _ (on_tags a.model.ready.toCorrect i.2 s.strict)
    (on_tags b.model.ready.toCorrect j.2 s.strict)
    (square a.model.ready.toCorrect b.model.ready.toCorrect i.2 π) h' left ok).trans right⟩

set_option maxHeartbeats 1500000

theorem entry (a : Frames A F) (b : Frames B D) (src : A.Admits m x w)
    (read : A.code.compressTip m k x w = some (h,as))
    (go : batch (stage A.code B.code r m n).convertTip as = some (log,bs))
    (run : r.head h = some z) (write : B.code.expandTip m k z bs = some (y,v))
    (real : F.real h) (target : D.real z)
    (sup : (F.q.support h).mapM (F.c.moveSmall D.c) = some (D.q.support z))
    (i : P h) (same : f h = r.head h)
    (nat : ∀ u, P u → ∀ b, f u = some b → RenameAt F A.N D B.N P f u b)
    (c : Room A B F P m h as bs)
    (pool : bs ⊆ B.pool) (budget : demand B.C (B.side.F.values z) ≤ B.fuel)
    (size : B.Ordered bs → sizeOf v < B.fuel) :
    EntryAt A B (Below P f) m x w y v h as z bs := by
  obtain ⟨h₀,as₀,p,_,image,v₀,v₁,_⟩ := Book.packed src k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans p.read))
  have first : F.Fin h := by
    refine ⟨real,?_⟩
    rw [← a.support,← a.codec]
    apply (R5ZTipTails.batch_domain A.native.ready v₀).mp
    intro x j
    obtain ⟨u,rfl⟩ := v₀ _ j
    exact ⟨u,rfl,by have l := v₁ _ j;rwa [A.N.read] at l⟩
  have last : D.Fin z := ⟨target,(R5ZTipTails.move_indices a.model.ready.toCorrect
    b.model.ready.toCorrect first.2 sup).1⟩
  have names := (R5ZTipTails.head_iff a.model b.model first last a.leaves b.leaves).mp sup
  have len := (R5ZTipOrder.batch_rel (a:=fun _ => True) (E:=fun _ _ => True)
    (fun _ _ => trivial) go (fun _ _ => trivial)).length_eq
  have values := b.values last budget
  have out : B.Ordered bs → B.Image m bs y v z := by
    intro o
    apply b.output target values o _ write
    intro j q
    rw [← names,p.high (m+j) (by omega),len] at q
    omega
  exact ⟨src,pool,names,values,b.back _ target,
    fun o => admitted o (out o) (size o) (b.live _ target),
    natural a b first last (nat h i z (same.trans run)) c len image out⟩

/-- `LiftRun.Align` 中较小域的五项即可接入。实际内头程序只须在当前 h 与 f 一致。 -/
theorem segment_entry (a : Frames A F) (b : Frames B D)
    (fin : ∀ x, P x → F.Fin x) (target : ∀ y, Q y → D.Fin y)
    (inv : Invariant F A.N P) (seg : Segment F D P Q f) (nat : NaturalOn F A.N D B.N P f)
    (src : A.Admits m x w) (read : A.code.compressTip m k x w = some (h,as))
    (go : batch (stage A.code B.code r m n).convertTip as = some (log,bs))
    (run : r.head h = some z) (write : B.code.expandTip m k z bs = some (y,v))
    (i : P h) (same : f h = r.head h) (pool : bs ⊆ B.pool)
    (budget : demand B.C (B.side.F.values z) ≤ B.fuel) (size : B.Ordered bs → sizeOf v < B.fuel) :
    EntryAt A B (Below P f) m x w y v h as z bs := by
  obtain ⟨u,e,j,sup⟩ := seg.out _ i
  obtain rfl : z = u := Option.some.inj ((same.trans run).symm.trans e)
  exact entry a b src read go run write (fin _ i).1 (target _ j).1 sup i same nat.rename
    (room a inv i (fin _ i)) pool budget size

/-- 空高名表没有留域义务。原支撑全在固定区。 -/
theorem empty_room (a : Frames A F) (i : P h) (j : F.Fin h)
    (p : R5ZTipStruct.Packed A.code m k x w h []) : Room A B F P m h [] bs := by
  intro _ _ _ _ _ _ _ _ π s u e _
  have iden : F.rename (relabel F.c π) h = some h := by
    apply a.model.law.identity _ j.1
    intro z g
    obtain ⟨l,rfl⟩ := j.2 _ g
    have l₀ := (R5ZTipTails.head_width a.model j a.leaves).2.1 l |>.mpr g
    have b : l < m := by
      by_contra! q
      have r := (p.high _ q).mp l₀
      simp only [List.length_nil,Nat.add_zero] at r
      exact q.not_gt r
    rw [tag a.model.ready.toCorrect,s.old _ b]
  exact Option.some.inj (iden.symm.trans e) ▸ i

/-- 固定真实调用与其余局部条件后，扩表所需的留域条件也是必要的。 -/
theorem entry_iff (a : Frames A F) (b : Frames B D) (src : A.Admits m x w)
    (read : A.code.compressTip m k x w = some (h,as))
    (go : batch (stage A.code B.code r m n).convertTip as = some (log,bs))
    (run : r.head h = some z) (write : B.code.expandTip m k z bs = some (y,v))
    (real : F.real h) (target : D.real z)
    (sup : (F.q.support h).mapM (F.c.moveSmall D.c) = some (D.q.support z))
    (i : P h) (same : f h = r.head h)
    (nat : ∀ u, P u → ∀ b, f u = some b → RenameAt F A.N D B.N P f u b)
    (pool : bs ⊆ B.pool) (budget : demand B.C (B.side.F.values z) ≤ B.fuel)
    (size : B.Ordered bs → sizeOf v < B.fuel) :
    EntryAt A B (Below P f) m x w y v h as z bs ↔ Room A B F P m h as bs := by
  refine ⟨?_,fun c => entry a b src read go run write real target sup i same nat c pool budget size⟩
  intro e o l t u q lt M hm π s h' left _
  obtain ⟨_,_,p,r₀,image,_⟩ := Book.packed src k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans p.read))
  have d := (R5ZTipOrder.batch_rel (a:=fun _ => True) (E:=fun _ _ => True)
    (fun _ _ => trivial) go (fun _ _ => trivial)).length_eq
  obtain ⟨_,back⟩ := R5ZTipCompress.unpack (F:=B.side.F) (key:=B.cost) B.native.ready k
    e.values e.back (List.pairwise_map.mp (Book.sorted o)) (m:=m)
    (fun j r => by change j ∈ B.code.headLeaves z ↔ _;rw [← e.names,p.high j r,d])
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (write.symm.trans back.write))
  have cover : R5ZTipStruct.collect w ⊆ l := by
    intro x g
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ((p.cover x).mpr g)
    obtain ⟨_,_,k,_⟩ := s.high j _ _ (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem (by omega))
    exact List.mem_of_getElem? k
  obtain ⟨h₁,left₁⟩ := Book.image u (Book.raise src hm) cover
  obtain ⟨z₁,right₁⟩ := Book.image q (Book.raise (e.dst o) hm) (by
    intro y g
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ((back.cover y).mpr g)
    obtain ⟨_,_,_,k⟩ := s.high j _ _ (List.getElem?_eq_getElem (by omega)) (List.getElem?_eq_getElem hj)
    exact List.mem_of_getElem? k)
  have eq := a.repaint s.old s.strict r₀ u (slots s d A.cost B.cost).1 image left₁
  obtain rfl := Option.some.inj (left.symm.trans eq)
  exact (e.natural r₀ o l t u q lt M hm π s _ _ left₁ right₁).1
end R5ZTipExtend
