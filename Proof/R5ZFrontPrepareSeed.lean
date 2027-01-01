import R5ZFrontPrepareLow
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontPrepare
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry
open R5ZStableCrownBT R5ZStableManyBT R5ZStableProtectBT
open R5ZFrontProtect (AtVisits Remaining)
open R5ZFrontBTReturn (Prepared Layout FlatFee TreeB)
open R5ZStableBT (decodeHead)
variable {A B P R S T U V : Stack} {b c : Column} {x z n : ℕ} {D E F G H J K W : Forest}
  {L : List Patch} {v : Bool} {ts : List TreeB}

theorem low_shallow (h : LowPre A R T) (a : Shallow R) : Shallow T := by
  induction h with
  | nil => exact a
  | @cons A R T U b c act e slots _ _ ih =>
    have bare := a c List.mem_cons_self
    have eq := unlifted bare e slots
    subst b
    intro b m
    rcases List.mem_cons.mp m with rfl|m
    · exact bare
    apply ih _ b m
    have tail : Shallow U := fun _ m => a _ (List.mem_cons_of_mem _ m)
    rcases act with ⟨_,rfl⟩|⟨_,_,r⟩
    · exact tail
    exact shallow_unwrap r tail

theorem at_slot {o : ColAddr} (a : Shallow E.cols) (m : E.colAt o = some c) :
    ∀ e ∈ c, BareRows e.2.cols := by
  obtain ⟨π,j⟩ := o
  induction π generalizing E with
  | nil => exact a _ (List.mem_of_getElem? (i:=j) m)
  | cons h π ih =>
    obtain ⟨i,k⟩ := h
    rw [Tree.colAt,Tree.forestAt_cons] at m
    obtain ⟨G,g,u⟩ := Option.bind_eq_some_iff.mp m
    obtain ⟨e,b,d⟩ := Option.bind_eq_some_iff.mp g
    obtain ⟨C,r,y⟩ := Option.bind_eq_some_iff.mp b
    apply ih (E:=e.2) _ (by rw [Tree.colAt,d];exact u)
    have v := a C (List.mem_of_getElem? r) e (List.mem_of_getElem? y)
    intro l w f t
    rw [(v l w).2 f t]
    simp [BareRows,Tree.empty,Tree.cols]

theorem first_le (x : ℕ) (a : c.length ≤ 2 ∧ ∀ e ∈ c, e.2 = Tree.empty) : firstBill x c ≤ two := by
  have sub : firstBill x c <+: keys (priceRow (x+1) c) :=
    (List.takeWhile_prefix (l:=priceRow (x+1) c) (fun e => e.1 == x)).map Prod.snd
  have eq : keys (priceRow (x+1) c) = List.replicate c.length (Tree.empty : Key) := by
    rw [keys,priceRow,List.map_map]
    exact (List.map_congr_left (g:=fun _ => (Tree.empty : Key)) (fun e m => by
      change relKey (x+1) e.2 = _;rw [a.2 e m];rfl)).trans (by simp)
  rw [eq] at sub
  have short : List.replicate c.length (Tree.empty : Key) <+: two := by
    rcases (show c.length = 0 ∨ c.length = 1 ∨ c.length = 2 by omega) with h|h|h <;> rw [h]
    · exact List.nil_prefix
    · exact ⟨[Tree.empty],rfl⟩
    exact List.prefix_refl _
  obtain ⟨V,eq0⟩ := sub.trans short
  rw [←eq0]
  generalize firstBill x c = k
  induction k with
  | nil => exact nil_le_list _
  | cons e k ih => exact List.cons_le_cons _ ih

theorem top_two (a : Shallow E.cols) : TopTwo E := by
  intro r S l _ get p F m c head
  exact first_le _ (at_slot a get (p,F) m _ (List.mem_of_mem_head? (by rw [head];simp)))

def rooted (D : Forest) := forest ([]::D.cols)

theorem seed (form : Formed D) (sh : Shallow (rooted D).cols)
    (frame : R5ZStableProtectBT.Frame (rooted D)) (ends : Ends (rooted D)) : Seed [] [] D := by
  have st : StackAt (rooted D) (R5ZFan.outer 0) [] := ⟨rfl,by simp⟩
  have h := R5ZStableProtectBT.address frame (top_two sh) ends st (b:=[]) rfl .stop
  rw [rooted,root_all form] at h
  exact h

theorem surfaces (form : Formed D) (s : ∀ k ∈ menu 0 D, Surface (rooted D) (R5ZFan.outer 0) k) :
    SurfaceRows [] [] D := by
  intro k m B T S c eq e pub
  have st : StackAt (rooted D) (R5ZFan.outer 0) [] := ⟨rfl,by simp⟩
  have key : KeyOK S.length k := by
    have q := menu_ok m
    exact ⟨q.1,q.2.1,moreEarly q.2.2 (Nat.zero_le _)⟩
  rcases List.eq_nil_or_concat B with rfl|⟨P,b,rfl⟩
  · rw [List.append_nil] at e
    have len := congrArg List.length e
    simp only [List.length_append,List.length_singleton,List.length_nil] at len
    obtain ⟨rfl,ce⟩ := List.append_inj e (by simp;omega)
    obtain rfl := (List.cons.inj ce).1
    have a := s k m _ _ _ st rfl (.inl rfl) pub key
    rw [rooted,root_all form] at a
    rw [List.nil_append] at eq
    have y : PhysBT.body 0 T = D := by
      rw [←eq]
      have h := root_all form
      have q : stays 0 = PhysBT.below 0 := by
        funext b;cases b with
        | nil => rfl
        | cons b _ => cases b;rfl
      change forest (D.cols.takeWhile (stays 0)) = D at h
      rw [q] at h;exact h
    rw [List.length_nil,y];exact a
  rw [List.concat_eq_append,← List.append_assoc] at e
  have len := congrArg List.length e
  simp only [List.length_append,List.length_singleton] at len
  obtain ⟨rfl,ce⟩ := List.append_inj e (by simp only [List.length_append,List.length_singleton];omega)
  obtain rfl := (List.cons.inj ce).1
  rw [List.concat_eq_append,List.append_assoc,List.singleton_append] at eq
  obtain ⟨y,t,g,r,h⟩ := follow_place st (a:=[]) rfl (B:=P) eq
  have a := s _ m _ _ _ t g (.inr r) pub key
  rw [h,← List.length_append] at a
  exact a
end R5ZFrontPrepare
