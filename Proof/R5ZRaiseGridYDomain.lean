import R5ZRaiseGridYBound
import R5ZRenameY
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace R5ZRaiseGridY
open R5Z R5Z.Letter R5ZZoneYRun R5ZYZone R5ZRaisedY

theorem no_support_iff {w : Word} (h : supportLeaves w = []) :
    Internal w ↔ YRestore.check [w] = true := by
  rw [YRestore.check_iff,R5ZYFirst.admissible_iff]
  refine ⟨fun a => ⟨by simpa,List.pairwise_singleton _ _,?_⟩,fun a => a.1 _ List.mem_cons_self⟩
  intro c m z k
  obtain rfl := List.mem_singleton.mp m
  have l := (support_exact a).mpr k
  rw [h] at l;contradiction

open OmegaY.Normalization Scale Table Machine
open OmegaY.Expansion Dynamics

private theorem direct_cost (P : Weights) (C : Col) (h : C.Nodup) :
    mass P C = 1 + (C.map P).sum := by
  rw [mass_eq,List.sum_toFinset _ h]

private theorem direct_menu (C : Col) (i : ℕ) (h : (slots C i 0).reverse.Pairwise (· < ·)) :
    menu C i = (slots C i 0).reverse :=
  (menu_sorted _ _).eq_of_mem_iff h (fun _ => by rw [List.mem_reverse,mem_menu])

private theorem direct_push (M : Mat) (P : Weights) (n v : ℕ) (C : Col)
    (h : C.Nodup) (eq : byWeight M P n v = C) :
    Feed.put ⟨⟨n,M⟩,P⟩ v = ⟨⟨n+1,setAt M n C⟩,
    storeCost (fun k => 1 + (C.map fun p => if k < p.1 then P p else 0).sum) n P⟩ := by
  have r := (List.perm_ext_iff_of_nodup (distinct_nodup C) h).mpr (fun _ => in_distinct)
  simp only [Feed.put,Feed.push,eq,List.map_map,Function.comp_def]
  congr 2;funext k;rw [(r.map (fun p => if k < p.1 then P p else 0)).sum_eq]

local notation "a₀" => Addr.sky.tip 0 0
local notation "a₁" => Addr.sky.tip 1 0
local notation "a₂" => Addr.sky.tip 2 0
local notation "c₀" => ([] : Col)
local notation "c₁" => ([(a₀,0)] : Col)
local notation "c₂" => ([(a₀,1),(a₁,1),(a₀,0)] : Col)
local notation "c₃" => ([(a₀,2),(a₁,2),(a₂,2)] ++ c₂)
local notation "c₄" => ([(a₀,2),(a₁,2)] ++ c₂)
local notation "c₅" => ([(a₀,4),(a₁,4),(Addr.sky.tip 4 0,4),(Addr.sky.tip 4 1,4),
  (Addr.sky.tip 4 2,4),(Addr.sky.tip 4 3,4)] ++ c₄)

local notation "b₅" => ([(a₀,4),(a₁,4),(Addr.sky.tip 4 0,4)] ++ c₄)
local notation "b₆" => ([(a₀,4),(a₀,2)] ++ c₂)
local notation "baseM" => setAt (setAt (setAt (setAt (setAt (fun _ => []) 0 c₀) 1 c₁) 2 c₂) 3 c₃) 4 c₄

private theorem columns : (feed [1,2,4,8,7,15]).raw.cols =
    setAt baseM 5 c₅ ∧ (feed [1,2,4,8,7,12,9]).raw.cols = setAt (setAt baseM 5 b₅) 6 b₆ := by
  have m5 := direct_menu b₅ 5 (by decide +kernel)
  have v5 := fun P => direct_cost P b₅ (by decide +kernel)
  have m0 := direct_menu c₀ 0 (by decide +kernel)
  have m1 := direct_menu c₁ 1 (by decide +kernel)
  have m2 := direct_menu c₂ 2 (by decide +kernel)
  have m3 := direct_menu c₃ 3 (by decide +kernel)
  have m4 := direct_menu c₄ 4 (by decide +kernel)
  have v0 := fun P => direct_cost P c₀ (by decide +kernel)
  have v1 := fun P => direct_cost P c₁ (by decide +kernel)
  have v2 := fun P => direct_cost P c₂ (by decide +kernel)
  have v3 := fun P => direct_cost P c₃ (by decide +kernel)
  have v4 := fun P => direct_cost P c₄ (by decide +kernel)
  simp only [feed,List.foldl_cons,List.foldl_nil]
  rw [direct_push _ _ 0 1 c₀ (by decide +kernel) rfl,
    direct_push _ _ 1 2 c₁ (by decide +kernel) ?_,direct_push _ _ 2 4 c₂ (by decide +kernel) ?_,
    direct_push _ _ 3 8 c₃ (by decide +kernel) ?_,direct_push _ _ 4 7 c₄ (by decide +kernel) ?_,
    direct_push _ _ 5 15 c₅ (by decide +kernel) ?_,direct_push _ _ 5 12 b₅ (by decide +kernel) ?_,
    direct_push _ _ 6 9 b₆ (by decide +kernel) ?_]
  · exact ⟨rfl,rfl⟩
  all_goals
    simp only [byWeight,pick,setAt,if_true,if_false,reduceCtorEq,m0,m1,m2,m3,m4,m5,v5,v0,v1,v2,v3,v4,
      show ¬(0:ℕ)=1 by decide,show ¬(0:ℕ)=2 by decide,show ¬(0:ℕ)=3 by decide,show ¬(0:ℕ)=4 by decide,
      show ¬(1:ℕ)=2 by decide,show ¬(1:ℕ)=3 by decide,show ¬(1:ℕ)=4 by decide,
      show ¬(2:ℕ)=3 by decide,show ¬(2:ℕ)=4 by decide,show ¬(3:ℕ)=4 by decide,
      show ¬(0:ℕ)=5 by decide,show ¬(1:ℕ)=5 by decide,show ¬(2:ℕ)=5 by decide,
      show ¬(3:ℕ)=5 by decide,show ¬(4:ℕ)=5 by decide]
    rfl

theorem bad_over {s : Expr} (e : s.val = [1,2,4,8,7,15]) : (code s).Over 2 2 3 := by
  have u := (feed_ok s).1.shows
  have l : (code s).n = 6 := by rw [code_n,len,e];rfl
  rw [e,columns.1,l] at u
  have r : (code s).Return 2 (2+2) := by
    intro g i h;unfold col
    rw [←(u (by decide : 2 < 6)).mem,←(u (by decide : 2+2 < 6)).mem]
    change (g,i) ∈ c₂ ↔ (g,i) ∈ c₄
    simp [show i ≠ 2 by omega]
  obtain ⟨x,k⟩ := R5Z.Thin.prediction (code_order _) (by decide : 0 < 2) (by omega) r
  refine fails_over u (by decide) (by decide) (by decide) ?_ ⟨by intro i p h;omega,?_⟩
  · apply (k.slide.restrict (show 2+1 ≤ (code s).n by omega)).target k.pre
    intro i h;unfold OneY.Normalization.push;split <;> omega
  intro bad
  obtain ⟨t,_,m,n,_⟩ := bad (Addr.sky.tip 4 1,4) (by decide +kernel) (by decide) (by decide +kernel)
  change 4 < t.2 at m;omega

theorem bad_input : ¬ Internal [4,8,7,15] := by
  rintro ⟨_,_,e,k⟩;exact k le_rfl (bad_over e)

theorem bad_head : ¬ RealHead [4,8,7,15] := fun a => bad_input a.1

theorem bad_check : YRestore.check [[4,8,7,15]] = false := by
  exact Bool.eq_false_iff.mpr (mt (no_support_iff (by rfl)).mpr bad_input)

theorem sample_head : RealHead [4,8,7,12,9] := by
  have sh : Double [4,8,7,12,9] := ⟨_,rfl,by simp⟩
  obtain ⟨s,e,_⟩ := R5ZRenameY.expr sh
  change s.val = [1,2,4,8,7,12,9] at e
  have u := (feed_ok s).1.shows
  have l : (code s).n = 7 := by rw [code_n,len,e];rfl
  rw [e,columns.2,l] at u
  refine ⟨⟨sh,s,e,?_⟩,_,rfl,by simp [Above]⟩
  intro a d j b y
  have k := y.bound_end;rw [l] at k
  have m := y.start;have n := y.width
  have bad := fails_of_over u y k
  by_cases r : a = 3
  · subst a
    have v := (R5Z.Thin.over_return y (by decide : 2 < 3)).mp
      ((u (by decide : 3 < 7)).mp (show (a₂,2) ∈ _ from by decide +kernel))
    have z := (u (by omega : 3+d < 7)).mpr v
    have : d=1 ∨ d=2 := by omega
    rcases this with rfl|rfl <;> exact (by decide +kernel : (a₂,2) ∉ _) z
  by_cases w : a = 2 ∧ d = 1 ∧ 3 < j
  · obtain ⟨rfl,rfl,h⟩ := w
    obtain ⟨t,_,m,n,_⟩ := (bad.1 4 (by omega) (by decide)).1
      (Addr.sky.tip 3 0,3) (by decide +kernel) (by decide) (by decide +kernel)
    change 3 < t.2 at m;omega
  have c : (a=2 ∧ d=1 ∧ j=3) ∨ (a=2 ∧ d=2 ∧ j=3) ∨ (a=2 ∧ d=2 ∧ j=4) ∨
      (a=2 ∧ d=3 ∧ j=3) ∨ (a=4 ∧ d=1 ∧ j=5) := by omega
  rcases c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    apply bad.2 <;> unfold dom <;> decide +kernel
end R5ZRaiseGridY
