import R5ZCoverY

set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZCoverY
open R5Z R5Z.Cantor R5Z.Cantor.Queries.LiftRun R5ZTreeY R5ZZoneYRun R5ZRaisedY R5ZRaiseHighY
open R5Z.Letter (Word Blocks)
open R5ZStableY (stable stable_iff seen walk_seen)
open R5Z.Outer.Y (initial)
variable {b : Books} {w : Blocks} {x d t u : Word}

/-- 稳定字母没有帽修正，单字母的恢复体恰是去首位后的原尾。 -/
theorem restore_single (s : stable (4 :: t) = true) : raisedRestore [4 :: t] = base t := by
  obtain ⟨n,h,k⟩ := stable_iff.mp s
  have e : cap t = 4 :: t := congrArg (List.cons 4) ((changed_star h).1.mpr k)
  have p := restore_cap h n []
  rw [e] at p
  simpa only [List.map_nil,List.flatten_nil,List.append_nil] using p

/-- 无高名使计价轨迹成为普通换名轨迹，因而能反读全部稳定性观察量。 -/
theorem stable_trace (o : Tables b) (e : b.high = []) (a : Above 6 t)
    (p : R5ZRaiseGridY.Trace b anchor t u) : stable (4 :: t) = stable (4 :: u) := by
  have k := walk_seen (p.plain o.order e) (u:=anchor) (fun _ _ _ _ => rfl) a (j:=0) (by simp)
  change seen initial t = seen initial u at k
  simp only [seen,Prod.mk.injEq] at k
  obtain ⟨s,r,d,n⟩ := k
  apply Bool.eq_iff_iff.mpr
  simp only [stable_iff,High,bit,List.tail_cons,s,r,d,ne_eq,n]

theorem stable_candidate (p : Candidate b [d] x) (c : CoverY b [d]) (e : b.high = [])
    (s : yRun.stable d = true) : yRun.stable x = true := by
  obtain ⟨a,_,o,_⟩ := cover_iff.mp c
  obtain ⟨t,rfl,_⟩ := (a _ List.mem_cons_self).1
  obtain ⟨u,rfl,l⟩ := p.shape
  obtain ⟨v,_,k,_,q,_⟩ := p.trace
  obtain rfl := List.append_cancel_left (as:=anchor) ((restore_single s).symm.trans k)
  exact (stable_trace o e l q).trans s

theorem stable_inverse (c : CoverY b [d]) (e : b.high = []) (s : yRun.stable d = true) :
    ∃! x, RealHead x ∧ yRun.stable x = true ∧ book x = b ∧ yRun.raise x = some (b,[d]) ∧
      yRun.lower b [d] = some x := by
  obtain ⟨a,r,o,f⟩ := cover_iff.mp c
  obtain ⟨x,⟨p,_,_,k⟩,_⟩ := candidate_iff a r o f
  exact ⟨x,⟨k.mpr (strict_empty e),stable_candidate p c e s,p.actual,p.forward,p.inverse⟩,
    fun _ v => Option.some.inj (v.2.2.2.2.symm.trans p.inverse)⟩

/-- 输入与任意一次实际返回之间的精确判据，含空词及高册非空的情形。 -/
theorem stable_raise_iff (h : RealHead x) (p : yRun.raise x = some (b,w)) :
    yRun.stable x = true ↔ b.high = [] ∧ ∃ d, w = [d] ∧ yRun.stable d = true := by
  constructor
  · intro s
    obtain ⟨e,_,d,k,r⟩ := R5ZStableY.self_of_stable h s
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (p.symm.trans r))
    exact ⟨e,d,rfl,(R5ZStableY.renamed_rank h (lower_increasing h.1) k).2.2.2.2.trans s⟩
  rintro ⟨e,d,rfl,s⟩
  obtain ⟨_,⟨_,k,_,_,q⟩,_⟩ := stable_inverse (of_raise h p).1 e s
  obtain rfl := Option.some.inj (q.symm.trans (lowerY h p))
  exact k

/-- 仅对给定书册与词作检验，右侧不需要预先给出候选头或实头。 -/
theorem stable_image_iff : (∃ x, RealHead x ∧ yRun.stable x = true ∧ yRun.raise x = some (b,w)) ↔
    CoverY b w ∧ b.high = [] ∧ ∃ d, w = [d] ∧ yRun.stable d = true := by
  constructor
  · rintro ⟨_,h,s,p⟩
    exact ⟨(of_raise h p).1,(stable_raise_iff h p).mp s⟩
  rintro ⟨c,e,d,rfl,s⟩
  obtain ⟨x,⟨h,k,_,p,_⟩,_⟩ := stable_inverse c e s
  exact ⟨x,h,k,p⟩
end R5ZCoverY
