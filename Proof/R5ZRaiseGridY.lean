import R5ZRaiseGridYTerminal
import R5ZRaiseGridYRead
import R5ZRaiseGridYDomain
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZRaiseGridY
open R5Z R5Z.Letter R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
variable {u v w x y z d : Word} {ys xs ds bs : Blocks}

theorem charged_result (a : Stage w u v ys xs) (i : Internal (4 :: u)) :
    ∃ ds, Frame u v xs ds ∧ promote w = some (book w,topped v ds) ∧
      (topped v ds = [] ∨ Admissible (topped v ds)) ∧ demote (book w) (topped v ds) = some w ∧
      (∀ h ∈ (book w).high, RealHead h ∧ h < w ∧ h.length < w.length) ∧
      ∀ d ∈ topped v ds, R5ZYFirst.Native d ∧ R5ZTreeY.pack (d.length+1) (tree d) = d := by
  obtain ⟨ds,f⟩ := charged_frame a i
  exact ⟨ds,f,a.result f.paired f.bound (siblings a) (fun _ => (charged_cap a i).1) (finite a f.paired)⟩

theorem plain (a : RealHead w) (e : (book w).high = []) :
    ∃ bs, promote w = some (book w,bs) ∧ (bs = [] ∨ Admissible bs) ∧
      demote (book w) bs = some w ∧ Sorted bs ∧
      ∀ d ∈ bs, R5ZYFirst.Native d ∧ R5ZTreeY.pack (d.length+1) (tree d) = d := by
  obtain ⟨ys,u,v,xs,q⟩ := stage a
  obtain ⟨_,f,p,h,k,_,l⟩ := charged_result q (plain_internal q e)
  exact ⟨_,p,h,k,f.sorted (siblings q),l⟩

theorem plain_order (a : RealHead w) (c : RealHead x) (e : book w = book x)
    (h : (book w).high = []) (p : promote w = some (book w,ds)) (k : promote x = some (book x,bs)) :
    w < x ↔ ds < bs := by
  obtain ⟨_,_,_,_,_,r,f,m,_⟩ := plain_letters a h
  obtain ⟨_,_,_,_,_,s,g,n,_⟩ := plain_letters c (e ▸ h)
  rw [(Prod.mk.inj (Option.some.inj (p.symm.trans m))).2,(Prod.mk.inj (Option.some.inj (k.symm.trans n))).2,
    f.order g,same_book r s e]

theorem terminal (a : RealHead w) (e : LastPacket w) :
    ∃ bs, promote w = some (book w,bs) ∧ (bs = [] ∨ Admissible bs) ∧
      demote (book w) bs = some w ∧ Sorted bs ∧
      (∀ h ∈ (book w).high, RealHead h ∧ h < w ∧ h.length < w.length) ∧
      ∀ d ∈ bs, R5ZYFirst.Native d ∧ R5ZTreeY.pack (d.length+1) (tree d) = d := by
  obtain ⟨_,_,_,_,q⟩ := stage a
  obtain ⟨_,f,p,h,k,m,l⟩ := charged_result q (terminal_internal q e)
  exact ⟨_,p,h,k,f.sorted (siblings q),m,l⟩

theorem terminal_order (a : RealHead w) (c : RealHead x) (e : book w = book x)
    (h : LastPacket w) (j : LastPacket x) (p : promote w = some (book w,ds))
    (k : promote x = some (book x,bs)) : w < x ↔ ds < bs := by
  obtain ⟨_,_,_,_,r⟩ := stage a
  obtain ⟨_,_,_,_,s⟩ := stage c
  obtain ⟨_,f,m,_⟩ := charged_result r (terminal_internal r h)
  obtain ⟨_,g,n,_⟩ := charged_result s (terminal_internal s j)
  rw [(Prod.mk.inj (Option.some.inj (p.symm.trans m))).2,(Prod.mk.inj (Option.some.inj (k.symm.trans n))).2,
    f.order g,same_book r s e]

theorem sample_packet : LastPacket [4,8,7,12,9] := by
  exact ⟨[.keep 8,.keep 7,.keep 12],7,[[4]],[],rfl,by simp [OnlyLow],by simp⟩

theorem sample : [4] ∈ (book [4,8,7,12,9]).high ∧
    ∃ ys u v xs ds, Stage [4,8,7,12,9] u v ys xs ∧ Frame u v xs ds ∧ 7 ∈ u ∧
      promote [4,8,7,12,9] = some (book [4,8,7,12,9],topped v ds) ∧
      topped v ds ≠ [4 :: u] ∧ Admissible (topped v ds) ∧
      demote (book [4,8,7,12,9]) (topped v ds) = some [4,8,7,12,9] := by
  constructor
  · apply ((R5ZTreeY.directory sample_head.1).1.high _).mpr
    exact List.mem_cons_self
  obtain ⟨ys,u,v,xs,a⟩ := stage sample_head
  obtain ⟨ds,f,p,k,r,_⟩ := charged_result a (terminal_internal a sample_packet)
  have e : 7 ∈ u := by
    let g : Zones := [.keep 8,.keep 7,.keep 12,.hole 7 [[4]] []]
    have h : atHead true [4,8,7,12,9] = R5ZZoneYRun.front g := rfl
    have b := a.body;rw [lifted,h] at b
    have z : u = 8 :: 7 :: 12 :: render (clear [.hole 7 [[4]] []] ys) :=
      List.append_cancel_left (as:=anchor) b.symm
    rw [z];simp
  refine ⟨_,_,_,_,_,a,f,e,p,fun h => (lt_irrefl 7 ((f.self.mp h).2.1 _ e)),?_,r⟩
  exact k.resolve_left fun g => (List.ne_nil_of_mem e) (f.empty.mp g)
end R5ZRaiseGridY
