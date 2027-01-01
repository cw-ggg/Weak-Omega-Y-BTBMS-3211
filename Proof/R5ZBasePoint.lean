import R5LowRun
import R5LowSeed
/-! Compare the two native Y systems below the low test word (1,3,5). -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Base
open OmegaY OmegaY.Expansion OmegaY.Expansion.Dynamics
open OmegaY.Canonical OmegaY.Geometry OmegaY.Geometry.Frame OmegaY.PTO
open OmegaY.Normalization.Bridge

theorem gap {F : Frame} (s : Public.Supply F 1) (x y : Fin F.width)
    (a : x.val = 1) (b : y.val = 2) (c : F.value (bottom s.normal x) = 3)
    (e : F.value (bottom s.normal y) = 4) : False := by
  obtain ⟨u,v,cu,cv,hp,_,t⟩ := s.adjacent 1 (by omega)
  have l : x < y := Fin.lt_def.mpr (by omega)
  have p := ((s.paths l (s.bottom_at x) (Nat.zero_le 1)).bottom_segment s.normal).hit
  have parent : F.P (bottom s.normal y) = some (bottom s.normal x) := by
    apply (P_iff s.normal.toOrdered).mpr
    rw [e]; rw [c] at p; exact p
  obtain ⟨z,g⟩ := s.normal.upper_exists (bottom s.normal y) Nat.zero_lt_one (by omega)
  obtain ⟨r,h,_,val,_⟩ := s.normal.upper_step (bottom s.normal y) z Nat.zero_lt_one g
  rw [parent] at h
  obtain rfl := Option.some.inj h
  rw [c,e] at val
  have endz : F.upper z = none := by
    cases h : F.upper z with
    | none => rfl
    | some w =>
      have : Real z := by change 0 < z.2.val; rw [(upper_spec g).2]; exact Nat.zero_lt_succ _
      have := s.normal.upper_nontrivial _ _ this h
      omega
  have same : u.1 = y := Fin.ext (cu.trans b.symm)
  have low : 1 < u.2.val := by
    obtain ⟨r0,r1⟩ := P_value s.normal.toOrdered hp
    have h : Real u := real_of_value_pos s.normal.toOrdered (r0.trans r1)
    by_contra! m
    have h0 : u = bottom s.normal y := Sigma.ext same (by
      subst y; exact heq_of_eq (Fin.ext (Nat.le_antisymm m h)))
    rw [h0,parent] at hp
    obtain rfl := Option.some.inj hp
    obtain ⟨w,hx⟩ := s.normal.upper_exists (bottom s.normal x) Nat.zero_lt_one (by omega)
    rw [t] at hx; contradiction
  obtain ⟨r0,r1⟩ := P_value s.normal.toOrdered hp
  obtain ⟨w,eu⟩ := s.normal.upper_exists u (real_of_value_pos s.normal.toOrdered (r0.trans r1)) (by omega)
  obtain ⟨cw,iw⟩ := upper_spec eu
  obtain ⟨cz,iz⟩ := upper_spec g
  change z.1 = y at cz
  change z.2.val = 1+1 at iz
  have hi := w.2.isLt
  rw [iw,cw] at hi
  have up : z.2.val+1 < F.length z.1 := by rw [iz,cz,← same];omega
  rw [upper,dif_pos up] at endz; contradiction

theorem base : ∃ x : Expr, Generated x ∧ x.val = [1,3,5] := by
  obtain ⟨m,h,e⟩ := R5PointWeak.seed_two 1
  let s := (child (root 2) 2).val
  have r : expandDiagram [1,1+3] 2 = .ok (diagram s) := next_diagram_run (seed 2) 2
  obtain ⟨w,u⟩ := Public.supply r
  let x : Fin (ofMountain (diagram s)).width := ⟨1,by omega⟩
  let y : Fin (ofMountain (diagram s)).width := ⟨2,by omega⟩
  change s.val = [1,3,m] at e
  have bound : 5 ≤ m := by
    by_contra! bad
    have eq : m = 4 := by omega
    exact gap u x y rfl rfl
      (R5PointWeak.bottom_val (diagram_build s) u.normal x (by rw [e];rfl))
      (R5PointWeak.bottom_val (diagram_build s) u.normal y (by rw [e,eq];rfl))
  obtain ⟨t,a,b⟩ := R5PointWeak.decrease (s:=s) (u:=[3]) (m:=m) e (by decide) bound
  exact ⟨t,⟨2,(Dynamics.Path.single _ 2).trans a⟩,b⟩

end R5Z.Base
