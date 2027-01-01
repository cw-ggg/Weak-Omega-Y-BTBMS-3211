import R5ZCantorLiftLayer
import R5ZHeadNatural

/-! 在有限名实头的重命名不变子域上，由严格保序和单侧撤销推出双向自然性。 -/
set_option autoImplicit false
namespace R5ZLiftNatural
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {F : Face α} {G : Face β} {N : Names α} {M : Names β}
variable {P : α → Prop} {Q : β → Prop} {f : α → Option β} {g : β → Option α}
variable {x u e : α} {y v z : β}

theorem across (c : Segment F G P Q f) (h : P x) (r : f x = some y) :
    Q y ∧ (F.q.support x).mapM (F.c.moveSmall G.c) = some (G.q.support y) := by
  obtain ⟨_,s,k⟩ := c.out x h
  obtain rfl := Option.some.inj (s.symm.trans r)
  exact k

theorem reverse (c : Segment F G P Q f) (d : Segment G F Q P g) (t : Returns P f g) :
    Returns Q g f := by
  intro y hy x r
  have hx := (across d hy r).1
  obtain ⟨z,s,hz,_⟩ := c.out x hx
  have w := t x hx z s
  rcases lt_trichotomy z y with l | l | l
  · exact (lt_irrefl _ (d.lt _ hz _ hy l _ _ w r)).elim
  · exact l ▸ s
  exact (lt_irrefl _ (d.lt _ hy _ hz l _ _ r w)).elim

/-- 压名必然只用有限下标，故可在原子域调用跨侧映射。 -/
theorem lower (a : F.Model N) (p : ∀ x, P x → F.Fin x) (i : Invariant F N P) (h : P x) :
    ∃ u, F.dense x = some u ∧ P u := by
  have hx := p x h
  obtain ⟨u,r,hu,_⟩ := R5ZHeadNatural.lower a hx
  exact ⟨u,r,i x h _ (Reletter.indexed a.ready.toCorrect (a.law.valid _ hx.1)) u r hu⟩

/-- 回填恢复原支撑表，结果的有限性由原头给出。 -/
theorem refill (a : F.Model N) (p : ∀ x, P x → F.Fin x) (i : Invariant F N P)
    (h : P x) (r : F.dense x = some u) (he : P e) (s : F.q.support e = F.q.support u) :
    ∃ w, P w ∧ F.q.support w = F.q.support x ∧ F.dense w = some e := by
  have hx := p x h
  obtain ⟨w,hw,sw,pw⟩ := R5ZHeadNatural.refill a hx r (p e he) s
  have low : On N N (F.c.low (F.q.support x)) (F.q.support x) :=
    Reletter.indexed a.ready.toCorrect (a.law.valid _ hx.1)
  have m := (a.law.forward hx.1 low r).2
  rw [← s] at m
  have high : On N N (F.c.high (F.q.support x)) (F.q.support e) :=
    low.after m (.identical (a.law.valid _ hx.1).fixed) (fun _ n => Reletter.restore a.ready.toCorrect n)
  have back : (F.dense w).bind (F.rename (F.c.high (F.q.support w))) = some w :=
    a.law.expand a.ready.toCorrect hw.1
  rw [pw,Option.bind_some,sw] at back
  exact ⟨w,i e he _ high w back hw,sw,pw⟩

/-- 逐项交换推出两个输出支撑表相同。 -/
theorem directory (c : Segment F G P Q f) (h : P x) (r : f x = some y)
    (hu : P u) (t : f u = some z) {k : α → Option α} {l : β → Option β}
    (m : (F.q.support x).mapM k = some (F.q.support u))
    (n : (G.q.support y).mapM l = some (G.q.support v))
    (comm : ∀ a ∈ F.q.support x, (k a).bind (F.c.moveSmall G.c) = (F.c.moveSmall G.c a).bind l) :
    G.q.support z = G.q.support v := by
  have eq : ((F.q.support x).mapM k).bind (List.mapM (F.c.moveSmall G.c)) =
      ((F.q.support x).mapM (F.c.moveSmall G.c)).bind (List.mapM l) := by
    rw [Table.map_bind,Table.map_bind]
    exact Table.map_same comm
  rw [m,(across c h r).2,Option.bind_some,Option.bind_some,(across c hu t).2,n] at eq
  exact Option.some.inj eq

/-- 在原侧的有限名良序上归纳，每次回填都留在同一张支撑表的纤维内。 -/
theorem bound (a : F.Model N) (b : G.Model M)
    (p : ∀ x, P x → F.Fin x) (q : ∀ y, Q y → G.Fin y)
    (i : Invariant F N P) (j : Invariant G M Q)
    (c : Segment F G P Q f) (d : Segment G F Q P g) (t : Returns P f g)
    (wf : WellFounded ((· < ·) : {x // F.Fin x} → {x // F.Fin x} → Prop))
    (x : {x // F.Fin x}) : P x.val → ∀ y u z v, f x.val = some y → F.dense x.val = some u →
      f u = some z → G.dense y = some v → z ≤ v := by
  induction x using wf.induction with
  | h x ih =>
    intro h y u z v r ru rz rv
    apply le_of_not_gt
    intro bad
    obtain ⟨hy,m⟩ := across c h r
    obtain ⟨_,ru',hu⟩ := lower a p i h
    obtain rfl := Option.some.inj (ru'.symm.trans ru)
    obtain ⟨_,rv',hv⟩ := lower b q j hy
    obtain rfl := Option.some.inj (rv'.symm.trans rv)
    obtain ⟨e,re,he,_⟩ := d.out _ hv
    have fe := reverse c d t _ hv _ re
    have inv := t _ h _ r
    have mx := (across d hy inv).2
    have vx := a.law.valid _ x.property.1
    have vy := b.law.valid _ (q _ hy).1
    have se := directory d hy inv hv re
      (b.law.forward (q _ hy).1 (Reletter.indexed b.ready.toCorrect vy) rv).2
      (a.law.forward x.property.1 (Reletter.indexed a.ready.toCorrect vx) ru).2
      (fun _ n => (Reletter.move_low b.ready.toCorrect F.c n).trans
        (Reletter.same_index vx mx n F.c).symm)
    obtain ⟨w,hw,sw,pw⟩ := refill a p i h ru he se
    have eu := d.lt _ hv _ (across c hu rz).1 bad _ _ re (t _ hu _ rz)
    have less : w < x.val := by
      rcases lt_trichotomy w x.val with lt | eq | gt
      · exact lt
      · rw [eq,ru] at pw
        exact (eu.ne (Option.some.inj pw).symm).elim
      exact (eu.asymm (R5ZHeadNatural.strict a x.property (p _ hw) sw.symm gt ru pw)).elim
    obtain ⟨y',r',hy',m'⟩ := c.out _ hw
    rw [sw,m] at m'
    obtain ⟨_,s',_⟩ := lower b q j hy'
    have lt := c.lt _ hw _ h less _ _ r' r
    have small := R5ZHeadNatural.strict b (q _ hy') (q _ hy) (Option.some.inj m'.symm) lt s' rv
    exact small.not_ge (ih ⟨w,p _ hw⟩ less hw _ _ _ _ r' pw fe s')

/-- 同时比较两侧的压名，随后由支撑表和压名唯一恢复一般重命名的结果。 -/
theorem natural (a : F.Model N) (b : G.Model M)
    (p : ∀ x, P x → F.Fin x) (q : ∀ y, Q y → G.Fin y)
    (i : Invariant F N P) (j : Invariant G M Q)
    (c : Segment F G P Q f) (d : Segment G F Q P g) (t : Returns P f g)
    (wf : WellFounded ((· < ·) : {x // F.Fin x} → {x // F.Fin x} → Prop))
    (wg : WellFounded ((· < ·) : {y // G.Fin y} → {y // G.Fin y} → Prop)) :
    NaturalOn F N G M P f := by
  have dense : ∀ x, P x → ∀ y, f x = some y → (F.dense x).bind f = G.dense y := by
    intro x h y r
    have hy := (across c h r).1
    obtain ⟨u,ru,hu⟩ := lower a p i h
    obtain ⟨v,rv,hv⟩ := lower b q j hy
    obtain ⟨z,rz,hz,_⟩ := c.out _ hu
    obtain ⟨e,re,_⟩ := d.out _ hv
    have le := bound a b p q i j c d t wf ⟨x,p _ h⟩ h _ _ _ _ r ru rz rv
    have back := bound b a q p j i d c (reverse c d t) wg ⟨y,q _ hy⟩ hy _ _ _ _ (t _ h _ r) rv re ru
    have eq := le_antisymm le (le_of_not_gt fun lt =>
      back.not_gt (d.lt _ hz _ hv lt _ _ (t _ hu _ rz) re))
    rw [ru,Option.bind_some,rz,rv,eq]
  refine ⟨dense,?_⟩
  intro x h y r k l hk hl comm u ru hu
  have hx := (p _ h).1
  have hy := (q _ (across c h r).1).1
  obtain ⟨z,rz,hz,_⟩ := c.out _ hu
  obtain ⟨v,rv,hv,n⟩ := b.law.run _ hy _ hl
  have same := directory c h r hu rz (a.law.forward hx hk ru).2 n comm
  have dx : F.dense u = F.dense x := a.law.normal a.ready.toCorrect hx hk ru
  have dy : G.dense v = G.dense y := b.law.normal b.ready.toCorrect hy hl rv
  have dz : G.dense z = G.dense v := by
    rw [← dense _ hu _ rz,dx,dense _ h _ r,dy]
  have back : (G.dense z).bind (G.rename (G.c.high (G.q.support z))) = some z :=
    b.law.expand b.ready.toCorrect (q _ hz).1
  rw [dz,same] at back
  exact rz.trans (back.symm.trans ((b.law.expand b.ready.toCorrect hv).trans rv.symm))

/-- 允许任意不变子域，包含稳定头与非稳定头混合的情形。 -/
theorem main (a : F.Model N) (b : G.Model M)
    (p : ∀ x, P x → F.Fin x) (q : ∀ y, Q y → G.Fin y)
    (i : Invariant F N P) (j : Invariant G M Q)
    (c : Segment F G P Q f) (d : Segment G F Q P g) (t : Returns P f g)
    (wf : WellFounded ((· < ·) : {x // F.Fin x} → {x // F.Fin x} → Prop))
    (wg : WellFounded ((· < ·) : {y // G.Fin y} → {y // G.Fin y} → Prop)) :
    NaturalOn F N G M P f ∧ NaturalOn G M F N Q g ∧ Returns Q g f := by
  have t' := reverse c d t
  exact ⟨natural a b p q i j c d t wf wg,natural b a q p j i d c t' wg wf,t'⟩

end R5ZLiftNatural
