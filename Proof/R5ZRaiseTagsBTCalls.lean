import R5ZRaiseTagsBTUpper
set_option maxHeartbeats 2200000
namespace R5ZRaiseTagsBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (packet tree book packets raiseHead)
open R5Z.Cantor (Named B Codec)
open R5Z.Cantor.Codec (forests forest_ready)
open R5Z.Cantor.Queries (Tagged)
open R5ZHeadWF (bFace)
variable {b : Book} {d e h x y : Forest} {w : Layer}
open R5ZRaiseDescBT (rank children Edge Stable mem_children)
open R5Z.Cantor.Table (map_all)
variable {xs : List Forest}

theorem calls (a : Raised b d y) (u : bFace.Fin d) (m : Calls d (scanLetters y) h) :
    bFace.Fin h := by
  rcases m with k|⟨_,k,i⟩
  · exact high u k
  exact upper a u.1 k i

theorem encoded (u : bFace.Fin d) (g : encode d = some xs) (m : Calls d xs h) : bFace.Fin h := by
  obtain ⟨_,y,t,_,rfl⟩ := encode_iff.mp g
  obtain ⟨z,j,a⟩ := raise u.1.1
  obtain rfl := Option.some.inj (j.symm.trans t)
  exact calls a u m

theorem edge (u : bFace.Fin d) (m : Edge h d) : bFace.Fin h ∧ rank h < rank d := by
  refine ⟨?_,(R5ZRaiseDescBT.edge_lt m).2⟩
  obtain ⟨_,_,g,k⟩ := m
  exact encoded u g (mem_children.mp k)

theorem inputs (u : bFace.Fin d) (g : encode d = some xs) (f : Forest → Option (List ℕ)) :
    ((∃ ys, (book d).old.mapM (forests.moveSmall Codec.words) = some ys) ∧
     (∃ hs, (book d).high.mapM f = some hs) ∧
     (∃ ts, xs.mapM (fun e => Named.mapAt f (forests.changeSmall Codec.words) (mu e) (tree e)) = some ts)) ↔
      ∀ h, Calls d xs h → ∃ z, f h = some z := by
  obtain ⟨_,y,t,_,rfl⟩ := encode_iff.mp g
  obtain ⟨z,j,a⟩ := raise u.1.1
  obtain rfl := Option.some.inj (j.symm.trans t)
  rw [map_all,map_all,map_all]
  constructor
  · rintro ⟨_,v,r⟩ h (m|⟨e,k,i⟩)
    · exact v h m
    exact ((Named.map_domain (R5ZTreeSB.height_mu (supplied a u.1 k))).mp (r e k)).1 _ i
  intro b
  refine ⟨?_,fun _ m => b _ (.inl m),?_⟩
  · intro x m
    obtain ⟨_,_,_,l⟩ := indexed (old u) m
    exact ⟨_,l⟩
  intro e k
  apply (Named.map_domain (R5ZTreeSB.height_mu (supplied a u.1 k))).mpr
  refine ⟨fun _ i => b _ (.inr ⟨_,k,i⟩),?_⟩
  intro x m
  obtain ⟨_,l,_⟩ := change a u.1 k m
  exact ⟨_,l⟩

theorem inductionOn {P : ∀ d, bFace.Fin d → Prop}
    (base : ∀ d u, Stable d → P d u)
    (step : ∀ d u, ¬ Stable d → ∀ y, raiseHead d = some y → Raised (book d) d y →
      encode d = some (scanLetters y) → Named.SmallTails B ((scanLetters y).map tree) →
      (∀ h, Calls d (scanLetters y) h → rank h < rank d ∧ ∃ v, P h v) → P d u)
    (d : Forest) (u : bFace.Fin d) : P d u := by
  induction d using R5ZRaiseDescBT.wf.induction with
  | h d ih =>
    by_cases k : Stable d
    · exact base d u k
    obtain ⟨y,g,a⟩ := raise u.1.1
    have e := encode_iff.mpr ⟨u.1,y,g,R5ZRaiseNativeBT.interior a u.1,rfl⟩
    refine step d u k _ g a e (smallTails a u.1) ?_
    intro h m
    have w : Edge h d := ⟨k,_,e,mem_children.mpr m⟩
    exact ⟨(edge u w).2,_,ih h w (calls a u m)⟩
end R5ZRaiseTagsBT
