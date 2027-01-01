import R5ZFrontGateLocal
import R5ZStableEntryYDomain

/-! Read the literal assumptions directly from the ordinary weak-zone scan. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZFrontGate
open R5Z R5ZZoneYRun R5ZRaisedY
open R5Z.Letter (Word Double)
open R5Z.Letter.SupportY (Sweep scan scan_iff unbias)
open R5Z.Outer.Y (initial hidden advance delta Candidate)
open R5ZRenameY (ValidZones Prepared Visible)
variable {pre u H : Word} {n : ℕ} {zs : List (ℕ × Word)}

theorem parse (l : Sweep pre u zs) (p : 4 ∈ pre) (a : Above 7 u)
    (v : ValidZones H) (m : zs ⊆ scan H) (s : Scan ⟨(fullHead pre).reverse,n⟩ u)
    (k : ∀ i ∈ u.head?, ¬ hidden ⟨(fullHead pre).reverse,n⟩ i) :
    ∃ g, Legal true (fullHead pre) g ∧ u = render g := by
  induction l generalizing n with
  | done => exact ⟨[],.nil _,rfl⟩
  | @skip pre t x b zs o y _ ih =>
    obtain ⟨i₀,r,h,d,_⟩ := owner_data p (by have := a _ List.mem_cons_self;omega : 4 < x)
    have id₀ := Option.some.inj (r.symm.trans o)
    subst i₀
    have e : delta ⟨(fullHead pre).reverse,n⟩ x = x-b := by
      rw [delta,if_neg (k _ rfl)];exact congrArg (x-·) (owner_eq h)
    have q : advance ⟨(fullHead pre).reverse,n⟩ x = ⟨(fullHead (pre ++ [x])).reverse,0⟩ := by
      rw [advance,if_neg (k _ rfl),e,if_neg (by omega)];simp [fullHead]
    rw [scan_cons,e,q] at s
    obtain ⟨g,j,rfl⟩ := ih (List.mem_append_left _ p) (fun _ i => a _ (.tail _ i)) m s.2
      (by simp [Outer.Y.hidden])
    exact ⟨_,.keep h (by change b+2 < x;omega) j,rfl⟩
  | @weak pre t x b zs o y _ ih =>
    subst x
    let z := t.takeWhile (· > b)
    let r := t.dropWhile (· > b)
    have f : z ++ r = t := List.takeWhile_append_dropWhile
    have l := a _ List.mem_cons_self
    obtain ⟨i₀,j,h,_⟩ := owner_data p (by omega : 4 < b+1)
    have id₀ := Option.some.inj (j.symm.trans o)
    subst i₀
    have e : delta ⟨(fullHead pre).reverse,n⟩ (b+1) = 1 := by
      rw [delta,if_neg (k _ rfl)]
      rw [owner_eq h];omega
    have q : advance ⟨(fullHead pre).reverse,n⟩ (b+1) = ⟨(fullHead pre ++ [b+1]).reverse,b⟩ := by
      rw [advance,if_neg (k _ rfl),e];simp
    rw [scan_cons,q,←f] at s
    have sr := R5ZRaiseImageY.tail_scan (above_take b t) (by omega) s.2
    rw [List.append_assoc,List.singleton_append] at sr
    have st := stop_drop b t
    obtain ⟨g,w,d⟩ := ih (List.mem_append_left _ p) (fun _ i => a _ (.tail _ (List.dropWhile_subset _ i)))
      (fun _ i => m (.tail _ i)) sr (fun _ i y => (st _ i).not_gt y.2)
    have mem : (b,z) ∈ scan H := m List.mem_cons_self
    obtain ⟨t',eq,rel⟩ := v b z mem
    obtain ⟨pt,ev,_⟩ := pack_spec (R5ZYZone.shape mem eq) rel
    have out : lowOut b (pack t'.val) = (b+1)::z := by
      rw [lowOut,ev,eq,List.tail_cons,List.map_cons,unbias,List.map_map,
        List.map_congr_left (g:=id) (by intro i g;have := above_take b t i g;dsimp;omega),List.map_id]
      rw [show 2+b-1=b+1 by omega]
    refine ⟨.hole b [] (pack t'.val) :: g,.hole ⟨by simp [Letter.Pieces],fun _ => rfl,pt,
      fun _ => by rw [out];simp⟩ h (d ▸ st) ?_,?_⟩
    · change Legal true (fullHead pre ++ lowOut b (pack t'.val)) g
      rw [out];exact w
    change (b+1)::t = lowOut b (pack t'.val) ++ render g
    rw [out,List.cons_append,←d,f]

theorem prepared (s : Shape H) : Prepared H := by
  obtain ⟨g,rfl,l,_,h,_⟩ := s
  have a := R5ZStableY.no_kids l (fun _ i => (by decide : 6 < 7).trans (h.1 _ i))
    (j:=0) (by simp [Outer.Y.hidden]) h.2
  exact R5ZRaiseGridY.prepared_legal (R5ZStableY.legal_low l a)
    (fun _ i => (by decide : 4 < 7).trans (h.1 _ i))

theorem syntax_iff : Shape (4 :: u) ↔ Candidate u ∧ ValidZones (4 :: u) := by
  rw [Candidate,R5ZStableEntryY.good_iff]
  constructor
  · intro s
    refine ⟨?_,(prepared s).zones⟩
    obtain ⟨_,e,_,m,h,b⟩ := s
    obtain rfl := (List.cons.inj e).2
    exact ⟨m,h,b⟩
  rintro ⟨⟨m,h,b⟩,z⟩
  have d : Double (4::u) := ⟨_,rfl,fun _ i => (by decide : 4 < 7).trans (h.1 _ i)⟩
  have a : Sweep [4] u (scan (4::u)) := (scan_iff d).mpr rfl
  obtain ⟨g,l,rfl⟩ := parse (n:=0) a List.mem_cons_self h.1 z (List.Subset.refl _) h.2
    (by simp [Outer.Y.hidden])
  exact ⟨_,rfl,l,m,h,b⟩

theorem real_iff (s : Shape H) : RealHead H ↔ Visible H := by
  rw [←R5ZRenameY.permitted_iff (prepared s),R5ZYZone.domain]
  obtain ⟨_,e,_,_,h,_⟩ := s
  exact ⟨And.left,fun i => ⟨i,_,e,fun _ k => (by decide : 6 < 7).trans (h.1 _ k)⟩⟩
end R5ZFrontGate
