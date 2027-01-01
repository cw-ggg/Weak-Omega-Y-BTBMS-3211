import R5ZCantorLiftFrontierSupport
/-! A successful conversion with an empty callback log uses only the small-value
    map. The temporary indices and both even-tip codecs can change together. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
open R5ZTipStruct (stage Stage tipStep crossStep changeStep forest seq)
open R5ZTipTails (empty_batch)
variable {α β : Type}
  {a c : R5ZTipStruct.Codec α} {b d : R5ZTipStruct.Codec β}
  {f g : R5ZTipStruct.Pass α β} {m k n : ℕ}

theorem change (same : f.small = g.small) (n : ℕ) :
    (∀ t y, (stage a b f m n).convertTip t = some ([],y) →
      (stage c d g k n).convertTip t = some ([],y)) ∧
    (∀ t y, (stage a b f m n).cross t = some ([],y) → (stage c d g k n).cross t = some ([],y)) ∧
    (∀ t y, (stage a b f m n).change t = some ([],y) → (stage c d g k n).change t = some ([],y)) := by
  induction n with
  | zero => exact ⟨fun _ _ e => e,fun _ _ e => e,fun _ _ e => e⟩
  | succ n ih =>
    let s := stage a b f m n
    let z := stage c d g k n
    have price : ∀ x y, s.price x = some ([],y) → z.price x = some ([],y) := by
      intro x y e
      obtain ⟨⟨_,_⟩,p,u⟩ := Option.map_eq_some_iff.mp e
      cases u
      simp only [Stage.price,z,ih.2.2 _ _ p,Option.map_some]
    refine ⟨?_,?_,?_⟩
    · rintro (_|⟨j,u,h⟩|⟨i,x,w⟩) y e
      · exact e
      · obtain ⟨_,_,_,_,p,q,t⟩ := R5ZTipStruct.read_odd (a := a) (b := b) (f := f)
          (m := m) (s := s) e
        obtain ⟨u',rfl⟩ := Prod.mk.inj t
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp u'.symm
        change tipStep c d g k z (.odd j u h) = _
        simp [tipStep,seq,empty_batch price _ _ p,z,empty_batch ih.2.1 _ _ q]
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,t⟩ := R5ZTipStruct.read_even (a := a) (b := b) (f := f)
        (m := m) (s := s) e
      simp at t
    · rintro ⟨t,l⟩ y e
      obtain ⟨_,_,_,_,p,q,w⟩ := R5ZTipStruct.read_cross (s := s) e
      obtain ⟨u,rfl⟩ := Prod.mk.inj w
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp u.symm
      change crossStep z (.mk t l) = _
      simp [crossStep,seq,z,ih.1 _ _ p,ih.2.2 _ _ q]
    · rintro ⟨kids,x⟩ y e
      obtain ⟨_,_,_,p,q,w⟩ := R5ZTipStruct.read_change (f := f) (s := s) e
      cases w
      change changeStep g z (.mk kids x) = _
      simp [changeStep,seq,z,empty_batch ih.2.1 _ _ p,← same,q]

theorem rebook {l : Trees α} {r : Trees β} (same : f.small = g.small)
    (h : forest a b f m n l = some ([],r)) : forest c d g k n l = some ([],r) :=
  empty_batch (change (a:=a) (b:=b) (c:=c) (d:=d) (m:=m) (k:=k) same n).2.1 _ _ h
end R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
