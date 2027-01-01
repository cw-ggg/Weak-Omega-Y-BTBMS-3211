import R5ZFrontBoundInduct
import R5ZFrontNamesNative

/-! §11.5 (11.8) 的目标严格界。只对本次确实调用过的两种实现使用换名律。 -/
namespace R5ZFrontLand
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound
open R5ZTipDescent (change_on change_tag)
open Named (Books)
set_option maxHeartbeats 2200000
variable {X Z : Type} [LinearOrder X] [LinearOrder Z]
  {F : Face X} {G : Face Z} {N : Names X} {M : Names Z}
  {A : LiftRun X} {D : LiftRun Z} {S P : X → Prop} {T Q : Z → Prop}
  {h : Option X} {k : Option Z} {x : X} {y : Z}
  {b : Books X X} {c : Books Z Z} {w : List X} {v : List Z}
  {f : X → Option Z} {r : ℕ → ℕ}

/-- 取一列共同高号。两侧旧名之后和相邻高号之间都可留出空位。 -/
theorem shared (a : F.Model N) (d : G.Model M) (l : List X) (m : List Z) :
    ∃ r, Fresh F l r ∧ Fresh G m r ∧ ∀ i, r i + 1 < r (i+1) := by
  obtain ⟨s,hs⟩ := fresh a l
  obtain ⟨t,ht⟩ := fresh d m
  let g := fun i : ℕ => s 0 + t 0 + 2 + 2*i
  have mono : StrictMono g := by intro i j ij; unfold g; omega
  refine ⟨g,⟨mono,?_⟩,⟨mono,?_⟩,?_⟩
  · intro i u; have := hs.above i u; unfold g; omega
  · intro i u; have := ht.above i u; unfold g; omega
  · intro i; unfold g; omega

/-- 旧槽按原始下标读出，高槽扣去旧表长度。旧表本身无需连续。 -/
theorem spread_tags (a : F.Model N) (l : List ℕ) (r : ℕ → ℕ) (i : ℕ) :
    spread F (l.map F.c.tag) r i =
      if i < l.length then l[i]?.getD 0 else r (i-l.length) := by
  simp only [spread,List.length_map,List.getElem?_map]
  split
  · cases l[i]? <;> simp [a.ready.index]
  · rfl

theorem same_spread (a : F.Model N) (d : G.Model M) (t : Tagged F.c b.old)
    (o : b.old.mapM (F.c.moveSmall G.c) = some c.old) (r : ℕ → ℕ) :
    spread F b.old r = spread G c.old r := by
  have u := R5ZTipTails.move_indices a.ready.toCorrect d.ready.toCorrect t o
  funext i
  rw [(R5ZTipTails.indexed a.ready.toCorrect t).2,
    (R5ZTipTails.indexed d.ready.toCorrect u.1).2,spread_tags a,spread_tags d,u.2.2.1]

theorem commute (a : F.Model N) (d : G.Model M) (t : Tagged F.c b.old)
    (o : b.old.mapM (F.c.moveSmall G.c) = some c.old) (r : ℕ → ℕ) (i : ℕ) :
    (restore F b r (F.c.tag i)).bind (F.c.moveSmall G.c) =
      (F.c.moveSmall G.c (F.c.tag i)).bind (restore G c r) := by
  rw [restore,restore,change_tag a,Option.bind_some,a.ready.toCorrect.move_tag,
    a.ready.toCorrect.move_tag,Option.bind_some,change_tag d,same_spread a d t o]

variable (a : Rules A F N S) (d : Rules D G M T) (empty : A.site.Empty D.site)
  (p : PriorCalls A F h P b w) (seg : Segment F G P Q f) (into : ∀ z, Q z → J G k z)
  (nat : NaturalOn F N G M P f)
include a d empty p seg into

/-- 沿实际字母的转写取回树内调用。这里不需要 `Align.inv`。 -/
theorem origin (u : A.Cover N S F.real b w) (e : A.transfer D f b w = some (c,v))
    {z : Z} (m : Occurs D v z) : ∃ i, Occurs A w i ∧ f i = some z := by
  obtain ⟨j,l,g⟩ := m
  obtain ⟨i,n,t⟩ := Table.memberRight (Table.map_iff.mp (transfer_iff.mp e).2.2) l
  have check : A.Checks D G.real f b w := by
    refine ⟨?_,fun _ s _ q => seg.lt _ (p.raw _ s).2 _ (p.raw _ q).2⟩
    intro q s z' r'
    obtain ⟨o,track⟩ := seg.result (p.raw _ s).2 r'
    refine ⟨(into _ o).1.1,?_⟩
    rw [Linked,a.query,d.query,a.codec,d.codec]
    exact track
  have row := (rows a.src d.src a.sup d.graft empty u check i n j t).2
  obtain ⟨q,s,r'⟩ := (StableTransfer.row_heads a.src d.src (u.supply _ n) row z).mp g
  exact ⟨_,⟨_,n,s⟩,r'⟩

include nat

/-- 目标的每个恢复头都是早一层某个真实恢复头的像。 -/
theorem restored (u : A.Cover N S F.real b w) (t : Tagged F.c b.old)
    (e : A.transfer D f b w = some (c,v)) (fr : Fresh F (names F h b) r)
    {z : Z} (m : Occurs D v z) :
    ∃ i j, J F h i ∧ P i ∧ f i = some j ∧ G.rename (restore G c r) z = some j ∧ J G k j := by
  obtain ⟨i,n,g⟩ := origin a d empty p seg into u e m
  obtain ⟨qi,pi⟩ := p.raw i (.inr n)
  obtain ⟨j,q,jh,pj⟩ := p.actual r fr i n
  obtain ⟨y',fy,out,_⟩ := seg.out j pj
  have o := (transfer_iff.mp e).1
  rw [a.codec,d.codec] at o
  have mono := spread_mono a.model u.old.order t
    (fr.sub (t:=b.old) (by intro _ s; exact List.mem_append_left _ s))
  have mono' : StrictMono (spread G c.old r) := by
    rw [← same_spread a.model d.model t o]; exact mono
  have zf := (into _ (seg.result pi g).1).1
  have sq := nat.rename _ pi _ g (restore F b r) (restore G c r)
    (change_on a.model mono qi.1.2) (change_on d.model mono' zf.2) (by
      intro l s
      obtain ⟨index,rfl⟩ := qi.1.2 _ s
      exact commute a.model d.model t o r index) _ q pj
  exact ⟨j,y',jh,pj,fy,sq.symm.trans fy,into _ out⟩

/-- 目标实头只需给 `real` 及其升层等式，有限资格与支撑表由高叶和旧表推出。 -/
theorem land (cut : ∀ z ∈ k, D.Level G 0 z) (j : J F h x) (u : A.raise x = some (b,w))
    (e : A.transfer D f b w = some (c,v)) (real : G.real y) (l : D.raise y = some (c,v))
    (test : ∀ {y z c v r}, G.Fin y → G.Fin z → D.stable z = true → D.raise y = some (c,v) →
      Fresh G (c.old ++ G.q.support z) r → (y < z ↔ Root D G c v r z)) :
    J G k y ∧ Tracks F G x y := by
  obtain ⟨o,highMap,_⟩ := transfer_iff.mp e
  rw [a.codec,d.codec] at o
  have src := a.uses _ j.1.1 _ _ u
  have dst := d.uses _ real _ _ l
  obtain ⟨fin,tracks⟩ := src.tracks a.model d.model j.1 real dst o highMap
    (fun _ m _ g => (seg.result (p.raw _ (.inl m)).2 g).2)
  refine ⟨⟨fin,?_⟩,tracks⟩
  intro z mem
  obtain ⟨valid,stable⟩ := level_zero.mp (cut z mem)
  obtain ⟨r,fr,gr,_⟩ := shared a.model d.model (names F h b ++ F.q.support x)
    ((c.old ++ G.q.support z) ++ G.q.support y)
  apply (test (r:=r) fin valid stable l (gr.sub (by intro _ i; exact List.mem_append_left _ i))).mpr
  intro t top
  have low : Tagged F.c b.old := fun _ i => j.1.2 _ ((src _).mpr (.inl i))
  obtain ⟨_,q,_,_,_,eq,before⟩ := restored a d empty p seg into nat (a.cover _ j.1.1 _ _ u)
    low e (fr.sub (by intro _ i; exact List.mem_append_left _ i)) (occurs top)
  exact ⟨q,eq,before.2 _ mem⟩
end R5ZFrontLand
