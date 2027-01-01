import R5ZFrontProtectFee
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}

theorem row_hit (hit : (g.gate m).test (priceRow m.z a) (fee p (relKey m.z H)) = true) :
    g.s ∈ rowFees m.z (a ++ (p,H)::c) := by
  let r := priceRow m.z a
  let h := relKey m.z H
  let R := priceRow m.z (a ++ (p,H)::c)
  have eq : R = r ++ (p,h)::priceRow m.z c := by simp [R,r,h,priceRow]
  have pos : R[r.length]? = some (p,h) := by rw [eq];simp
  have bill_eq : due R r.length = amount (r ++ [(p,h)]) := by
    rw [due,cutQuery,keys,← List.map_take,eq,List.take_append]
    simp [amount,keys,List.take_of_length_le]
  refine List.mem_flatMap.mpr ⟨((p,h),r.length),List.mem_zipIdx_iff_getElem?.mpr pos,?_⟩
  change g.s ∈ slotFees R ((p,h),r.length)
  simp only [slotFees,bill_eq]
  rcases test_fee hit with u|⟨v,u⟩
  · rw [← u];split <;> exact List.mem_cons_self
  rw [if_pos v,← u];exact List.mem_cons_of_mem _ List.mem_cons_self

theorem clear_line (good : m.good g.x) (off : g.s ∉ rowFees m.z (a ++ c))
    (inner : ∀ v ∈ c, (protect g n m.inner).cut v.2 = none) :
    Pass.scan (payment g m (protect g n m.inner)) a (tokens c) = none := by
  induction c generalizing a with
  | nil => rfl
  | cons v c ih =>
    obtain ⟨p,H⟩ := v
    have y : (payment g m (protect g n m.inner) a).cut (fee p H) = none := by
      change ((Protect.inside g m _ a p).cut H).map _ = none
      rw [Protect.paid n good,if_neg (fun e => off (row_hit e)),inner (p,H) List.mem_cons_self];rfl
    change Pass.scan _ a (fee p H :: tokens c) = _
    rw [Pass.no y,Option.map_eq_none_iff]
    refine ih ?_ (fun v u => inner v (List.mem_cons_of_mem _ u))
    rw [List.append_assoc];exact off

def Absent (s : List Key) (z : ℕ) (D : Forest) :=
  ∀ B c F, Place z D B c F → s ∉ rowFees (z+B.length) c

theorem Absent.inner (off : Absent s z (forest (P ++ a::R))) (v : (p,H) ∈ a) :
    Absent s (z+P.length+1) H := by
  intro B c F k
  have y := off _ _ _ (History.inside R v k)
  rw [show z + (P ++ [a] ++ B).length = z+P.length+1+B.length by simp;omega] at y
  exact y

theorem Absent.tail (off : Absent s z (forest (a::R))) : Absent s (z+1) (forest R) := by
  intro B c F k
  rcases k.cases' with ⟨T,rfl,_⟩|⟨P,b,T,p,H,U,rfl,u,w,rfl⟩
  · have y := off _ _ _ (History.here z (a::B) c T)
    rwa [List.length_cons,show z+(B.length+1)=z+1+B.length by omega] at y
  have y := Absent.inner (P:=a::P) (R:=T) off u
  rw [List.length_cons,show z+(P.length+1)=z+1+P.length by omega] at y
  simpa only [List.length_append,List.length_singleton,← Nat.add_assoc] using y _ _ _ w

theorem clear_pass (good : m.good g.x) (off : Absent g.s m.z (forest R))
    (rec : ∀ v : Scope, v.good g.x → ∀ H, Absent g.s v.z H → (protect g n v).cut H = none) :
    (firstPass g n m).cut (board R) = none := by
  induction R generalizing m with
  | nil => rfl
  | cons a R ih =>
    have eq : (line g m (protect g n m.inner)).cut (tokens a) = none := by
      apply clear_line (a:=[]) good (off _ _ _ (History.here _ [] a R))
      rintro ⟨p,H⟩ u
      exact rec m.inner (Scope.deeper good) H (Absent.inner (P:=[]) (R:=R) off u)
    change Series.run (fun v => line g v (protect g n v.inner)) (advance g) m (tokens a :: board R) = none
    rw [Series.skipped (fun v => line g v (protect g n v.inner)) (advance g) (z:=m) eq,Option.map_eq_none_iff]
    exact ih (advance_good good _) off.tail

theorem clear_inside (n : ℕ) (m : Scope) (good : m.good g.x) (H : Forest) (off : Absent g.s m.z H) :
    (protect g n m).cut H = none := by
  induction n generalizing m H with
  | zero => rfl
  | succ n ih =>
    cases H with
    | node R =>
      rw [protect_succ]
      exact Option.map_eq_none_iff.mpr (clear_pass good off ih)
end R5ZFrontProtect
