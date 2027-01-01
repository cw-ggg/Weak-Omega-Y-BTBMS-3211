import R5ZCantorHeadCore

/-! 有限名实头的压名自然性。固定一张实际名表，在该纤维上比较两种严格保序的压名。 -/
set_option autoImplicit false
namespace R5ZHeadNatural
open R5Z.Cantor R5Z.Cantor.Queries
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : Face α} {B : Face β} {N : Names α} {M : Names β}
variable {g : α → Option β} {j : β → Option α}
variable {d e u : α} {y v : β}

theorem across (c : A.Core B g) (h : A.Fin d) (r : g d = some y) :
    B.Fin y ∧ (A.q.support d).mapM (A.c.moveSmall B.c) = some (B.q.support y) := by
  obtain ⟨z,t,k,l⟩ := c.out d h
  obtain rfl := Option.some.inj (t.symm.trans r)
  refine ⟨⟨k,?_⟩,l⟩
  intro b m
  obtain ⟨a,_,p⟩ := Table.memberRight (Table.map_iff.mp l) m
  obtain ⟨i,_,w⟩ := Option.map_eq_some_iff.mp p
  exact ⟨i,w.symm⟩

theorem reverse (c : A.Core B g) (k : B.Core A j) (t : A.Undo g j) : B.Undo j g := by
  intro y h d r
  have a := (across k h r).1
  obtain ⟨z,s,_⟩ := c.out d a
  have b := (across c a s).1
  have w := t d a z s
  rcases lt_trichotomy z y with l | l | l
  · exact (lt_irrefl _ (k.strict _ _ b h l _ _ w r)).elim
  · exact l ▸ s
  exact (lt_irrefl _ (k.strict _ _ h b l _ _ r w)).elim

theorem lower (a : A.Model N) (h : A.Fin d) :
    ∃ u, A.dense d = some u ∧ A.Fin u ∧
      (A.q.support d).mapM (A.c.low (A.q.support d)) = some (A.q.support u) := by
  obtain ⟨u,r,w,t,s⟩ := a.law.numbered a.ready.toCorrect h.1 (a.law.valid _ h.1) (List.Subset.refl _)
  exact ⟨u,r,⟨w,t⟩,s⟩

theorem strict (a : A.Model N) (h : A.Fin d) (i : A.Fin e)
    (s : A.q.support d = A.q.support e) (l : d < e) {w : α}
    (p : A.dense d = some u) (r : A.dense e = some w) : u < w := by
  have f : On N N (A.c.low (A.q.support d)) (A.q.support d) :=
    Reletter.indexed a.ready.toCorrect (a.law.valid _ h.1)
  unfold Face.dense shrink at r
  rw [← s] at r
  apply a.law.strict _ _ h.1 i.1 l _ (f.sub ?_) _ _ p r
  rw [← s]
  exact fun _ m => (List.mem_append.mp m).elim id id

/-- 跨侧后再压名与先压名再跨侧产生同一张名表，此处尚不比较头本身。 -/
theorem directory (a : A.Model N) (b : B.Model M) (c : A.Core B g)
    (h : A.Fin d) (r : g d = some y) (p : A.dense d = some u)
    {z : β} (s : g u = some z) (t : B.dense y = some v) : B.q.support z = B.q.support v := by
  obtain ⟨i,m⟩ := across c h r
  obtain ⟨u',p',hu,lu⟩ := lower a h
  obtain rfl := Option.some.inj (p'.symm.trans p)
  obtain ⟨v',t',_,lv⟩ := lower b i
  obtain rfl := Option.some.inj (t'.symm.trans t)
  have eq : ((A.q.support d).mapM (A.c.low (A.q.support d))).bind
      (List.mapM (A.c.moveSmall B.c)) =
      ((A.q.support d).mapM (A.c.moveSmall B.c)).bind (List.mapM (B.c.low (B.q.support y))) := by
    rw [Table.map_bind,Table.map_bind]
    exact Table.map_same fun _ n => (Reletter.move_low a.ready.toCorrect B.c n).trans
      (Reletter.same_index (b.law.valid _ i.1) m n B.c).symm
  rw [lu,m,Option.bind_some,Option.bind_some,(across c hu s).2,lv] at eq
  exact Option.some.inj eq

/-- 把任一使用相同稠密名表的实头回填到原纤维。 -/
theorem refill (a : A.Model N) (h : A.Fin d) (p : A.dense d = some u)
    (i : A.Fin e) (s : A.q.support e = A.q.support u) :
    ∃ w, A.Fin w ∧ A.q.support w = A.q.support d ∧ A.dense w = some e := by
  obtain ⟨u',p',_,m⟩ := lower a h
  obtain rfl := Option.some.inj (p'.symm.trans p)
  rw [← s] at m
  have f : On N N (A.c.low (A.q.support d)) (A.q.support d) :=
    Reletter.indexed a.ready.toCorrect (a.law.valid _ h.1)
  have k : On N N (A.c.high (A.q.support d)) (A.q.support e) :=
    f.after m (.identical (a.law.valid _ h.1).fixed) (fun _ n => Reletter.restore a.ready.toCorrect n)
  have undo : ∀ x ∈ A.q.support d, ∀ z, A.c.low (A.q.support d) x = some z →
      A.c.high (A.q.support d) z = some x := by
    intro x n z r
    simpa only [r,Option.bind_some] using Reletter.restore a.ready.toCorrect n
  obtain ⟨w,r,hw,mw⟩ := a.law.run _ i.1 _ k
  have eq := Option.some.inj (mw.symm.trans (Table.reverse_map m undo))
  refine ⟨w,⟨hw,eq.symm ▸ h.2⟩,eq,?_⟩
  unfold Face.dense shrink
  rw [eq]
  have fw : On N N (A.c.low (A.q.support d)) (A.q.support w) := by rw [eq]; exact f
  obtain ⟨z,q,_⟩ := a.law.run _ hw _ fw
  have rt := a.law.compose _ i.1 _ k _ r _ fw _ q some (by
    intro z n
    obtain ⟨x,l,t⟩ := Table.memberRight (Table.map_iff.mp m) n
    rw [undo _ l _ t,Option.bind_some,t])
  exact q.trans (rt.symm.trans (a.law.identity _ i.1 some (fun _ _ => rfl)))

/-- 若先压名再跨侧给出较大结果，回填另一结果就得到同纤维中更小的反例。 -/
theorem bound (a : A.Model N) (b : B.Model M) (c : A.Core B g) (k : B.Core A j)
    (t : A.Undo g j) (wf : WellFounded ((· < ·) : {x // A.Fin x} → {x // A.Fin x} → Prop))
    (x : {x // A.Fin x}) : ∀ y u z v, g x.val = some y → A.dense x.val = some u →
      g u = some z → B.dense y = some v → z ≤ v := by
  induction x using wf.induction with
  | h x ih =>
    intro y u z v r p q s
    apply le_of_not_gt
    intro bad
    obtain ⟨hy,m⟩ := across c x.property r
    obtain ⟨v',s',hv,_⟩ := lower b hy
    obtain rfl := Option.some.inj (s'.symm.trans s)
    obtain ⟨u',p',hu,_⟩ := lower a x.property
    obtain rfl := Option.some.inj (p'.symm.trans p)
    obtain ⟨e,l,_⟩ := k.out _ hv
    have he := (across k hv l).1
    have ge := reverse c k t _ hv _ l
    have se := directory b a k hy (t _ x.property _ r) s l p
    obtain ⟨w,hw,sw,pw⟩ := refill a x.property p he se
    have less : w < x.val := by
      rcases lt_trichotomy w x.val with lt | eq | gt
      · exact lt
      · rw [eq,p] at pw
        obtain rfl := Option.some.inj pw
        exact (bad.ne (Option.some.inj (ge.symm.trans q))).elim
      have lt := strict a x.property hw sw.symm gt p pw
      exact (bad.asymm (c.strict _ _ hu he lt _ _ q ge)).elim
    obtain ⟨y',r',_⟩ := c.out _ hw
    obtain ⟨hy',m'⟩ := across c hw r'
    rw [sw,m] at m'
    have sy := Option.some.inj m'.symm
    obtain ⟨v'',s'',_⟩ := lower b hy'
    have lt := c.strict _ _ hw x.property less _ _ r' r
    exact (strict b hy' hy sy lt s'' s).not_ge (ih ⟨w,hw⟩ less _ _ _ _ r' pw ge s'')

theorem natural (a : A.Model N) (b : B.Model M) (c : A.Core B g) (k : B.Core A j)
    (t : A.Undo g j) (wa : WellFounded ((· < ·) : {x // A.Fin x} → {x // A.Fin x} → Prop))
    (wb : WellFounded ((· < ·) : {x // B.Fin x} → {x // B.Fin x} → Prop)) : A.Natural B g := by
  intro d h y r
  have hy := (across c h r).1
  obtain ⟨u,p,hu,_⟩ := lower a h
  obtain ⟨v,s,hv,_⟩ := lower b hy
  obtain ⟨z,q,_⟩ := c.out _ hu
  obtain ⟨e,l,_⟩ := k.out _ hv
  have le := bound a b c k t wa ⟨d,h⟩ _ _ _ _ r p q s
  have back := bound b a k c (reverse c k t) wb ⟨y,hy⟩ _ _ _ _ (t _ h _ r) s l p
  have eq : z = v := le_antisymm le (le_of_not_gt (fun lt =>
    back.not_gt (k.strict _ _ (across c hu q).1 hv lt _ _ (t _ hu _ q) l)))
  rw [p,Option.bind_some,q,s,eq]

/-- 两侧实头只需各自的有限名良基性。反向撤销律从单侧撤销律推出。 -/
theorem main (a : A.Model N) (b : B.Model M) (c : A.Core B g) (k : B.Core A j)
    (t : A.Undo g j) (wa : WellFounded ((· < ·) : {x // A.Fin x} → {x // A.Fin x} → Prop))
    (wb : WellFounded ((· < ·) : {x // B.Fin x} → {x // B.Fin x} → Prop)) :
    A.Natural B g ∧ B.Natural A j ∧ B.Undo j g := by
  have t' := reverse c k t
  exact ⟨natural a b c k t wa wb,natural b a k c t' wb wa,t'⟩

end R5ZHeadNatural
