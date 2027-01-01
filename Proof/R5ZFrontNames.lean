import R5ZCantorLiftFrontierUnion
import R5ZTipDescentDense

/-! §11.5 (11.7). 在原号初段中，只回填严格早于本次压紧头的同支撑头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFrontNames
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5Z.Cantor.Queries.LiftRun.Frontier (Initial)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {F : Face α} {G : Face β} {N : Names α} {M : Names β}
  {S U : α → Prop} {T V : β → Prop} {f : α → Option β} {g : β → Option α}
  {x u e : α}

/-- 只要求母序的成员资格在压紧前后等价。压紧不增使结果留在初段。 -/
theorem lower (a : F.Model N)
    (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop))
    (p : ∀ {x}, S x → F.Fin x)
    (i : ∀ {x u}, F.Fin x → F.dense x = some u → (S x ↔ S u))
    (l : Initial S U) (h : U x) : ∃ u, F.dense x = some u ∧ U u := by
  have hx := p (l.mem h)
  obtain ⟨u,r,_,le⟩ := R5ZTipDescent.dense a wf hx
  refine ⟨u,r,?_⟩
  rcases le.eq_or_lt with rfl | lt
  · exact h
  exact l.lower h ((i hx r).mp (l.mem h)) lt

/-- 先在全部有限名实头中回填，再由同支撑严格保序反射严格小于。 -/
theorem refill (a : F.Model N) (p : ∀ {x}, S x → F.Fin x)
    (i : ∀ {x u}, F.Fin x → F.dense x = some u → (S x ↔ S u))
    (l : Initial S U) (h : U x) (r : F.dense x = some u) (he : S e)
    (s : F.q.support e = F.q.support u) (lt : e < u) :
    ∃ w, U w ∧ w < x ∧ F.q.support w = F.q.support x ∧ F.dense w = some e := by
  have hx := p (l.mem h)
  obtain ⟨w,hw,sw,rw⟩ := R5ZHeadNatural.refill a hx r (p he) s
  have less : w < x := by
    rcases lt_trichotomy w x with k | rfl | k
    · exact k
    · exact (lt.ne (Option.some.inj (rw.symm.trans r))).elim
    exact (lt.asymm (R5ZHeadNatural.strict a hx hw sw.symm k r rw)).elim
  exact ⟨w,l.lower h ((i hw rw).mpr he) less,less,sw,rw⟩

section
variable (a : F.Model N) (b : G.Model M)
    (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop))
    (wg : WellFounded ((· < ·) : Subtype G.Fin → Subtype G.Fin → Prop))
    (p : ∀ {x}, S x → F.Fin x) (q : ∀ {y}, T y → G.Fin y)
    (i : ∀ {x u}, F.Fin x → F.dense x = some u → (S x ↔ S u))
    (j : ∀ {y v}, G.Fin y → G.dense y = some v → (T y ↔ T v))
    (c : Frontier.Pair F G S T f g U V)
include a b wf wg p q i j c

/-- 若压紧再跨侧得到较大头，则较小头的逆像可以回填到原号初段内，产生更小反例。 -/
theorem bound (x : Subtype F.Fin) : U x.val → ∀ y u z v, f x.val = some y →
    F.dense x.val = some u → f u = some z → G.dense y = some v → z ≤ v := by
  induction x using wf.induction with
  | h x ih =>
    intro h y u z v r ru rz rv
    apply le_of_not_gt
    intro bad
    obtain ⟨hy,m⟩ := c.send.result h r
    obtain ⟨_,ru',hu⟩ := lower a wf p i c.left h
    obtain rfl := Option.some.inj (ru'.symm.trans ru)
    obtain ⟨_,rv',hv⟩ := lower b wg q j c.right hy
    obtain rfl := Option.some.inj (rv'.symm.trans rv)
    obtain ⟨e,re,he,_⟩ := c.back.out _ hv
    have eu := c.back.lt _ hv _ (c.send.result hu rz).1 bad _ _ re (c.undo _ hu _ rz)
    have inv := c.undo _ h _ r
    have vx := a.law.valid _ x.property.1
    have fy := q (c.right.mem hy)
    have se := R5ZLiftNatural.directory c.back hy inv hv re
      (b.law.forward fy.1 (Reletter.indexed b.ready.toCorrect (b.law.valid _ fy.1)) rv).2
      (a.law.forward x.property.1 (Reletter.indexed a.ready.toCorrect vx) ru).2
      (fun _ n => (Reletter.move_low b.ready.toCorrect F.c n).trans
        (Reletter.same_index vx (c.back.result hy inv).2 n F.c).symm)
    obtain ⟨w,hw,less,sw,pw⟩ := refill a p i c.left h ru (c.left.mem he) se eu
    obtain ⟨y',r',hy',m'⟩ := c.send.out _ hw
    rw [sw,m] at m'
    obtain ⟨_,s',_⟩ := lower b wg q j c.right hy'
    have lt := c.send.lt _ hw _ h less _ _ r' r
    have small := R5ZHeadNatural.strict b (q (c.right.mem hy')) fy (Option.some.inj m'.symm) lt s' rv
    exact small.not_ge (ih ⟨w,p (c.left.mem hw)⟩ less hw _ _ _ _ r' pw (c.redo _ hv _ re) s')

/-- 任意原号初段上的压紧交换和条件换名交换。换名后的输入仍在初段是显式前提。 -/
theorem natural : NaturalOn F N G M U f := by
  have dense : ∀ x, U x → ∀ y, f x = some y → (F.dense x).bind f = G.dense y := by
    intro x h y r
    have hy := (c.send.result h r).1
    obtain ⟨u,ru,hu⟩ := lower a wf p i c.left h
    obtain ⟨v,rv,hv⟩ := lower b wg q j c.right hy
    obtain ⟨z,rz,hz,_⟩ := c.send.out _ hu
    obtain ⟨e,re,_⟩ := c.back.out _ hv
    have le := bound a b wf wg p q i j c ⟨x,p (c.left.mem h)⟩ h _ _ _ _ r ru rz rv
    have back := bound b a wg wf q p j i c.flip ⟨y,q (c.right.mem hy)⟩ hy _ _ _ _
      (c.undo _ h _ r) rv re ru
    have eq := le_antisymm le (le_of_not_gt fun lt =>
      back.not_gt (c.back.lt _ hz _ hv lt _ _ (c.undo _ hu _ rz) re))
    rw [ru,Option.bind_some,rz,rv,eq]
  refine ⟨dense,?_⟩
  intro x h y r k l hk hl comm u ru hu
  have hx := (p (c.left.mem h)).1
  have hy := (q (c.right.mem (c.send.result h r).1)).1
  obtain ⟨z,rz,hz,_⟩ := c.send.out _ hu
  obtain ⟨v,rv,hv,n⟩ := b.law.run _ hy _ hl
  have same := R5ZLiftNatural.directory c.send h r hu rz (a.law.forward hx hk ru).2 n comm
  have dz : G.dense z = G.dense v := by
    rw [← dense _ hu _ rz,show F.dense u = F.dense x from a.law.normal a.ready.toCorrect hx hk ru,
      dense _ h _ r,show G.dense v = G.dense y from b.law.normal b.ready.toCorrect hy hl rv]
  have back : (G.dense z).bind (G.rename (G.c.high (G.q.support z))) = some z :=
    b.law.expand b.ready.toCorrect (q (c.right.mem hz)).1
  rw [dz,same] at back
  exact rz.trans (back.symm.trans ((b.law.expand b.ready.toCorrect hv).trans rv.symm))

theorem both : NaturalOn F N G M U f ∧ NaturalOn G M F N V g :=
  ⟨natural a b wf wg p q i j c,natural b a wg wf q p j i c.flip⟩
end
end R5ZFrontNames
