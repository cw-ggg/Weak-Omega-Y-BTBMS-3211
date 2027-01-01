import R5ZFrontProtectScan
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZFrontProtect
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableProtectBT R5Z.Guard R5Z.Phys.Protect
variable {x z i p n : ℕ} {A B P R T U S : Stack} {a b c : Column} {D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {g : Port} {m : Scope}

theorem prefix_fee (pref : bill g.x g.s <+: priceRow z c) : g.s ∈ rowFees z c := by
  obtain ⟨T,u⟩ := pref
  let r := bill g.x g.s
  have pos : 0 < r.length := by simp [r,bill,Port.s]
  let i := r.length-1
  have eq : i+1=r.length := by omega
  have len : i < (priceRow z c).length := by rw [← u,List.length_append];change i < r.length + T.length;omega
  have val : due (priceRow z c) i = g.s := by
    rw [due,cutQuery,keys,← List.map_take,← u,eq,List.take_left]
    exact (congrArg nu (keys_bill _ _)).trans (nu_of_noninc g.sorted)
  refine List.mem_flatMap.mpr ⟨(_,i),List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem len),?_⟩
  simp only [slotFees,val];split <;> exact List.mem_cons_self

theorem clear_trim (good : m.good g.x) (off : Absent g.s m.z (forest R))
    (high : ∀ B c T, R = B ++ c::T → Above g.x g.s (m.z+B.length) c) :
    trim g m (board R) = board R := by
  induction R generalizing m with
  | nil => rfl
  | cons a R ih =>
    have go := (root_test good (high [] _ _ rfl)).mpr
      (fun k => off _ _ _ (History.here _ [] a R) (prefix_fee k))
    change trim g m (tokens a::board R) = _
    rw [trim_cons,if_pos go,ih (advance_good good _) off.tail]
    · rfl
    intro B c T e
    have k := high (a::B) _ _ (congrArg (List.cons a) e)
    rw [List.length_cons,show m.z+(B.length+1)=m.z+1+B.length by omega] at k
    exact k

theorem absent_beta (off : Absent g.s (g.x+1) D) (high : Band g.x g.s D.cols) : beta g D = D := by
  cases D with
  | node R =>
    have a := clear_trim g.first off high
    have b := clear_pass (n:=sizeOf (forest R)) g.first off (clear_inside _)
    change decodeRows (finish (firstPass g (sizeOf (forest R)) g.start).cut (trim g g.start (board R))) = _
    rw [a,finish,b,Option.getD_none,decodeBoard]

theorem Absent.prefix (off : Absent s z D) (sub : P <+: D.cols) : Absent s z (forest P) := by
  obtain ⟨R,e⟩ := sub
  rw [← HistRun.unpack D,← e] at off
  intro B c F v
  rcases v.cases' with ⟨T,rfl,_⟩|⟨U,a,T,p,H,Y,rfl,u,w,rfl⟩
  · rw [List.append_assoc,List.cons_append] at off
    exact off _ _ _ (History.here _ B c _)
  rw [List.append_assoc,List.cons_append] at off
  exact off _ _ _ (History.inside (T ++ R) u w)

theorem missing (fit : Fit (A.length+1) D) (closed : Sealed (A ++ [b]) D)
    (no : s ∉ menu A.length D) : FixedIfOpen A b D s := by
  intro _ ne g gx gs
  have sub : top A.length s D.cols <+: D.cols := (read_high _ _ _ _).1
  have high := HistRun.scanned A.length s D.cols
  have f : Fit (A.length+1) (forest (top A.length s D.cols)) := by
    obtain ⟨R,e⟩ := sub
    rw [← HistRun.unpack D,← e] at fit;exact (fit_append.mp fit).1
  have first := paid_first f high ne fit (forest_prefix sub)
  rw [menu,if_pos first] at no
  have off : Absent s (A.length+1) D := by
    intro B c F v k
    apply no
    refine candidate_iff.mpr ⟨⟨_,_,_,v,k⟩,?_,?_⟩
    · rw [← gs];exact g.high
    rw [← gx,← gs];exact g.early
  have e : beta g (forest (top A.length s D.cols)) = forest (top A.length s D.cols) := by
    apply absent_beta
    · rw [gx,gs];exact off.prefix sub
    rw [gx,gs];exact rows_band f.2 high
  rw [Protected,e]
  rw [← HistRun.unpack D] at closed
  exact sealed_close (high_closed closed (by simp) _) f.1
end R5ZFrontProtect
